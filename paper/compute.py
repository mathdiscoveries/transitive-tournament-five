"""Hermetic recomputation for `transitive-tournament-five`.

Recomputes from scratch, with no dependencies beyond the standard library:

1. the fixed point b5 = f^omega(0), its iterate lengths, the closed bigram
   set B5, and the strict expansion of f on B5-valid triples;
2. U = tau(b5), its prefixes and bit counts, and the five-bit lookahead
   decoder of tau on every B5-valid word of length at most three;
3. the exact factor sets of b5 and U up to a fixed length and the two-level
   synchronization parameters (margin, synchronization length, threshold,
   short factors, suffix and prefix pieces), each found by search;
4. the shortest prefixes of U that contain C3, TT3 and TT4;
5. exhaustive binary decision trees for the six 3- and 4-vertex
   tournaments, and exact counts of binary words avoiding TT5;
6. a direct search of a prefix of U for cubes and occurrences of TT5;
7. the instant witness check printed in Section 1, verbatim.

The script reads the archived logs and Lean receipt in `checks/` and the
claim ledger `trust-boundary.json`. It compares selected fields and emits
recomputed and imported values for the manuscript's numerical macros.
The manuscript also reports counts from Lean certificates, including the
132 leaves of tt3CertTree and the 129 leaves of c3CertTree.
"""

# Standard Library
from collections import defaultdict
import json
import re

# First Party
from ouropen_emit import Emitter
from ouropen_emit import format_tex_int

F_B5 = ('01', '23', '4', '21', '0')
TAU = ('01', '1001', '0110', '1', '0')
TT3 = '01 02 12'
C3 = '01 12 20'
TT4 = '01 02 03 12 13 23'
T4_1 = '01 02 03 12 23 31'
T4_2 = '01 02 12 13 23 30'
T4_3 = '01 02 12 13 30 32'
TT5 = '01 02 03 04 12 13 14 23 24 34'
W16 = '0011010110101100'  # sharpness witness of XYXAvoid.tt3_sharp_16
H12 = ('0011', '01', '001', '011', '')  # h_12 of Badkobeh and Ochem
C_BO = ('0010111100', '1101000011', '', '1101001100', '0010110011')
COMPARE_LEN = 24  # factor length used to tell binary images of b5 apart

ITER_STEPS = 8  # iterates f^0(0), ..., f^8(0)
FACTOR_LEN = 52  # factor sets of b5 and U are computed up to this length
U_SHORT = 36  # displayed prefix of U
U_LEAN = 100  # prefix of U pinned by XYXAvoid.U_prefix_100
BIT_WINDOW = 200  # window for the bit counts of U
TT5_CAP = 16  # exact TT5-avoiding counts are recomputed up to this length
DIRECT_LEN = 500  # direct search window of U
MARGIN_MAX = 5  # synchronization search range for the margin r
SYNC_MAX = 30  # synchronization search range for the length m

PROOFS_LOG = 'checks/proofs_r17.out'
PROVER2_RECORD = 'checks/prover2_design.out'
THRESHOLD_LOG = 'checks/threshold.out'
COLOURS_LOG = 'checks/colours.out'
LEAN_RECEIPT = 'checks/lean-receipt.json'
LEAN_IMPORTS = 'checks/lean_imports.out'
TRUST = 'trust-boundary.json'


def apply_morph(word: str, morph: tuple[str, ...]) -> str:
    return ''.join(morph[int(ch)] for ch in word)


def parse_graph(spec: str) -> frozenset[tuple[int, int]]:
    return frozenset((int(tok[0]), int(tok[1])) for tok in spec.split())


def tex_list(values: list[int]) -> str:
    return ', '.join(format_tex_int(v) for v in values)


def u_prefix(n: int) -> str:
    w = '0'
    while True:
        u = apply_morph(w, TAU)
        if len(u) >= n:
            return u[:n]
        w = apply_morph(w, F_B5)


def closed_bigrams() -> set[str]:
    """Close {01} under taking bigrams of f-images."""
    out = {'01'}
    queue = ['01']
    while queue:
        img = apply_morph(queue.pop(), F_B5)
        for i in range(len(img) - 1):
            pair = img[i:i + 2]
            if pair not in out:
                out.add(pair)
                queue.append(pair)
    return out


def xyx_pairs(w: str) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
    """Return all pairs (x, y) of non-empty words with xyx a factor of w."""
    out: dict[str, set[str]] = {}
    inn: dict[str, set[str]] = {}
    n = len(w)
    for d in range(2, n):
        run = 0
        for p in range(n - d - 1, -1, -1):
            run = run + 1 if w[p] == w[p + d] else 0
            lim = run if run < d - 1 else d - 1
            for i in range(1, lim + 1):
                x = w[p:p + i]
                y = w[p + i:p + d]
                ys = out.setdefault(x, set())
                if y not in ys:
                    ys.add(y)
                    inn.setdefault(y, set()).add(x)
    return out, inn


def find_occurrence(graph, w, table=None):
    """Backtracking search for an occurrence of F_graph in the word w."""
    out, inn = table if table is not None else xyx_pairs(w)
    verts = sorted({v for e in graph for v in e})
    deg = {v: sum(v in e for e in graph) for v in verts}
    order = sorted(verts, key=lambda v: (-deg[v], v))

    def cands(v, h):
        sets = []
        for a, b in graph:
            if a == v and b in h:
                sets.append(inn.get(h[b], ()))
            elif b == v and a in h:
                sets.append(out.get(h[a], ()))
        if not sets:
            if any(a == v for a, _ in graph):
                sets.append(out.keys())
            if any(b == v for _, b in graph):
                sets.append(inn.keys())
        sets.sort(key=len)
        first, rest = sets[0], sets[1:]
        return sorted((x for x in first if all(x in s for s in rest)),
                      key=lambda s: (len(s), s))

    def backtrack(h):
        if len(h) == len(order):
            return dict(h)
        v = next(u for u in order if u not in h)
        for x in cands(v, h):
            h[v] = x
            ans = backtrack(h)
            del h[v]
            if ans is not None:
                return ans
        return None

    return backtrack({})


class AvoidanceTree:
    """Exact binary backtracking tree rooted at '0' (bit-flip symmetry)."""

    def __init__(self, graph, cap: int = 1000) -> None:
        self.graph = graph
        self.cap = cap
        self.verts = sorted({v for e in graph for v in e})
        self.arcs = sorted(graph)
        self.out: dict[str, set[str]] = {}
        self.inn: dict[str, set[str]] = {}
        self.counts: dict[int, int] = {}
        self.tested_half = 0
        self.longest = 0

    def new_pairs(self, w: str) -> list[tuple[str, str]]:
        n = len(w)
        found = []
        for i in range(1, (n - 1) // 2 + 1):
            x = w[n - i:]
            for j in range(1, n - 2 * i + 1):
                if w[n - 2 * i - j:n - i - j] == x:
                    y = w[n - i - j:n - i]
                    if y not in self.out.get(x, ()):
                        found.append((x, y))
        return found

    def extend(self, h: dict[int, str]) -> bool:
        if len(h) == len(self.verts):
            return True
        best_v, best = -1, None
        for v in self.verts:
            if v in h:
                continue
            sets = []
            for a, b in self.arcs:
                if a == v and b in h:
                    sets.append(self.inn.get(h[b], ()))
                elif b == v and a in h:
                    sets.append(self.out.get(h[a], ()))
            if not sets:
                sets = [self.out.keys()]
            sets.sort(key=len)
            c = [x for x in sets[0] if all(x in s for s in sets[1:])]
            if not c:
                return False
            if best is None or len(c) < len(best):
                best_v, best = v, c
        for x in best:
            h[best_v] = x
            ok = self.extend(h)
            del h[best_v]
            if ok:
                return True
        return False

    def dies(self, found: list[tuple[str, str]]) -> bool:
        for x, y in found:
            for a, b in self.arcs:
                if (b, a) in self.graph and x not in self.out.get(y, ()):
                    continue
                if self.extend({a: x, b: y}):
                    return True
        return False

    def grow(self, w: str) -> None:
        if len(w) >= self.cap:
            return
        for c in '01':
            v = w + c
            self.tested_half += 1
            found = self.new_pairs(v)
            for x, y in found:
                self.out.setdefault(x, set()).add(y)
                self.inn.setdefault(y, set()).add(x)
            if not self.dies(found):
                self.counts[len(v)] = self.counts.get(len(v), 0) + 1
                self.longest = max(self.longest, len(v))
                self.grow(v)
            for x, y in found:
                self.out[x].discard(y)
                self.inn[y].discard(x)

    def run(self) -> tuple[int, int, list[int]]:
        """Return (longest, words tested, counts by length) for both roots."""
        self.tested_half = 1
        self.counts[1] = 1
        self.longest = 1
        self.grow('0')
        counts = [2 * self.counts.get(n, 0)
                  for n in range(1, self.longest + 1)]
        return self.longest, 2 * self.tested_half, counts


# Rules of XYXAvoid.tauHeadTag, tried in order: (letter, exact, prefixes).
TAG_RULES = (
    (4, ('0',), ('00',)),
    (0, ('01',), ('010', '01100')),
    (2, ('0110',), ('01101',)),
    (1, ('1001',), ('10010',)),
    (3, ('1', '10'), ('101', '10011')),
)


def tau_head_tag(bits: str) -> int | None:
    """Five-bit lookahead decoder matching XYXAvoid.tauHeadTag."""
    for letter, exact, prefixes in TAG_RULES:
        if bits in exact or any(bits.startswith(p) for p in prefixes):
            return letter
    return None


def decoder_rows(bigrams: set[str], short: tuple[str, str]) -> str:
    """LaTeX items: each decoder rule and the tau-images that force it."""
    rows = []
    for letter, exact, prefixes in TAG_RULES:
        keys = [f'${w}$ (exact)' for w in exact]
        keys += [f'${w}\\cdots$' for w in prefixes]
        imgs = [f'$\\tau({ab}) = {apply_morph(ab, TAU)}$'
                for ab in sorted(bigrams) if ab[0] == str(letter)]
        row = (f'\\item {", ".join(keys)} $\\Rightarrow a = {letter}$ '
               f'({", ".join(imgs)}')
        if short[0][0] == str(letter):
            row += (f'; the only $\\mathcal{{B}}_5$-valid triple with a '
                    f'shorter image is $\\tau({short[0]}) = {short[1]}$')
        rows.append(row + ').')
    return '\n'.join(rows)


def long_blocks(bigrams: set[str]) -> list[str]:
    """Words f^k(ab), ab in B5, whose factors cover all short factors."""
    img = {a: a for a in '01234'}
    while min(len(v) for v in img.values()) < FACTOR_LEN - 1:
        img = {a: apply_morph(v, F_B5) for a, v in img.items()}
    return [img[ab[0]] + img[ab[1]] for ab in sorted(bigrams)]


def factors(blocks: list[str], max_len: int) -> set[str]:
    out: set[str] = set()
    for blk in blocks:
        for n in range(1, max_len + 1):
            for i in range(len(blk) - n + 1):
                out.add(blk[i:i + n])
    return out


def cut_table(blocks, morph, r: int, m: int) -> dict[str, set]:
    """Map each length-m factor of morph(blocks) to its interior cut sets."""
    table: dict[str, set] = defaultdict(set)
    for blk in blocks:
        parts = [morph[int(c)] for c in blk]
        img = ''.join(parts)
        cuts = {0}
        pos = 0
        for part in parts:
            pos += len(part)
            cuts.add(pos)
        for i in range(len(img) - m + 1):
            inner = tuple(c - i for c in range(i + r, i + m - r + 1)
                          if c in cuts)
            table[img[i:i + m]].add(inner)
    return table


def synchronizes(blocks, morph, r: int, m: int) -> bool:
    return all(len(v) == 1 for v in cut_table(blocks, morph, r, m).values())


def find_sync(blocks, morph) -> tuple[int, int, int, int]:
    """Return (r, m, L, least) for the bounded synchronization search.

    Minimize L = max(m, 2r + 2M - 1) over synchronizing pairs with
    0 <= r <= 5 and 2r + 1 <= m < SYNC_MAX, where M is the longest
    codeword length. Break ties by least r, then least m. The fourth
    value is the least successful margin anywhere in this search.
    """
    big_m = max(len(c) for c in morph)
    best = None
    least = None
    for r in range(MARGIN_MAX + 1):
        for m in range(2 * r + 1, SYNC_MAX):
            if synchronizes(blocks, morph, r, m):
                least = r if least is None else least
                thr = max(m, 2 * r + 2 * big_m - 1)
                if best is None or thr < best[2]:
                    best = (r, m, thr)
                break
    assert best is not None
    return (*best, least)


def pieces(blocks, morph, r: int, thr: int) -> tuple[int, int]:
    """Count suffix pieces s and prefix pieces p of length-thr factors."""
    suf, pre = set(), set()
    for x, cut_sets in cut_table(blocks, morph, r, thr).items():
        (cuts,) = cut_sets
        first = min(c for c in cuts if c >= r)
        last = max(c for c in cuts if c <= len(x) - r)
        suf.add(x[:first])
        pre.add(x[last:])
    return len(suf), len(pre)


def instant_witness_check() -> None:
    """Box 1 of Section 1, verbatim (its line breaks fit one column)."""
    f = {'0':'01','1':'23','2':'4','3':'21','4':'0'}
    tau = {'0':'01','1':'1001','2':'0110','3':'1','4':'0'}
    b5 = '0'
    for _ in range(5): b5 = ''.join(f[c] for c in b5)
    U = ''.join(tau[c] for c in b5)
    assert b5 == '01234210423010421'
    assert U[:13] == '0110010110100'
    h = {'A':'0','B':'1','C':'01','D':'10'}
    arcs = ['AB','AC','AD','BC','BD','CD']
    assert all(h[x]+h[y]+h[x] in U[:13] for x,y in arcs)


def read(path: str) -> str:
    with open(path, encoding='utf-8') as fh:
        return fh.read()


def ints(text: str) -> list[int]:
    return [int(t) for t in re.findall(r'\d+', text)]


def parse_proofs(text: str) -> dict[str, object]:
    """Parse the archived descent-prover log."""
    out: dict[str, object] = {}
    steps = re.findall(
        r'up to (\d+): (\d+); margin (\d+); sync (\d+); L (\d+); '
        r'short values (\d+); suffix parts (\d+), prefix parts (\d+)', text)
    out['steps'] = [tuple(int(v) for v in s) for s in steps]
    m = re.search(r'states expanded (\d+), freezes (\d+) \(dead (\d+)\), '
                  r'desubstitutions (\d+)', text)
    out['p1'] = tuple(int(v) for v in m.groups())
    m = re.search(r'\((\d+) parts\): (\d+) CLOSED; (\d+) states', text)
    out['checker'] = tuple(int(v) for v in m.groups())
    m = re.search(r'cover_tests (\d+), desub (\d+), desub_dead (\d+), '
                  r'freeze (\d+), freeze_dead (\d+)', text)
    out['checker_sums'] = tuple(int(v) for v in m.groups())
    runs = re.findall(r'(falsifier lemma|falsifier main|reviewer rerun) '
                      r'\[([0-9 ]+)\]: AVOIDED, (\d+) states, (\d+) hits',
                      text)
    out['p2'] = [(who, spec, int(st), int(h)) for who, spec, st, h in runs]
    block = text.split('every run in fdesc_T5all', 1)[1]
    block = block.split('direct searches:', 1)[0]
    tourn = re.findall(r'\[([0-9 ]+)\]: AVOIDED, (\d+) states, (\d+) hits',
                       block)
    out['t5'] = [(spec, int(st), int(h)) for spec, st, h in tourn
                 if len(spec.split()) == len(TT5.split())]
    m = re.search(r'N=(\d+): no occurrence of F_TT5; n=\d+ cube=(\d+) '
                  r'tt5=(\d+) arcs=(\d+)', text)
    out['direct_big'] = tuple(int(v) for v in m.groups())
    m = re.search(r'n=(\d+) k=5 mode=T words_in_arcs=\d+ arcs=(\d+) '
                  r'triples=\d+ cubes=(\d+) found=(\d+)', text)
    out['direct_mid'] = tuple(int(v) for v in m.groups())
    m = re.search(r'N=(\d+) words=\d+ factors\(1\.\.N\)=(\d+) arcs=(\d+) '
                  r'related pairs=(\d+) cubes\(u->u\)=(\d+)', text)
    out['graph'] = tuple(int(v) for v in m.groups())
    m = re.search(r'length >= 1: edges=(\d+) K3=(\d+) K4=(\d+) K5=(\d+)',
                  text)
    out['cliques'] = tuple(int(v) for v in m.groups())
    rows = re.findall(r'length >= (\d+): edges=\d+ K3=(\d+) K4=(\d+) '
                      r'K5=(\d+)', text)
    out['long_cliques'] = max(tuple(int(v) for v in r) for r in rows)
    return out


def parse_prover2(text: str) -> tuple[int, list[int]]:
    """Length from which Prover 2 calls a value long, and its state counts."""
    long_len = int(re.search(r'all of (\d+)\s+letters or more', text)[1])
    states = re.findall(r'\(([\d,]+)\s+states\)', text)
    return long_len, [int(s.replace(',', '')) for s in states]


def parse_imports(text: str) -> tuple[dict[str, int], dict[str, list[str]]]:
    """Audited declarations and public imports of each Lean module."""
    rows = [line.split(' | ') for line in text.splitlines()[1:]]
    return ({name: int(count) for name, count, _ in rows},
            {name: used.replace('-', '').split() for name, _, used in rows})


def import_closure(imports: dict[str, list[str]], root: str) -> set[str]:
    """The module `root` and everything it imports publicly."""
    seen: set[str] = set()
    todo = [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo += imports[name]
    return seen


def parse_threshold(text: str) -> dict[str, object]:
    """Parse the archived tree, deletion and growth log."""
    out: dict[str, object] = {}
    rows = re.findall(r'^\s+(\S+)\s+\[([0-9 ]+)\]: longest (\d+), most words '
                      r'at one length (\d+)$', text, re.M)
    out['deaths'] = {name: (spec, int(lg), int(pk))
                     for name, spec, lg, pk in rows}
    m = re.search(r'TT5 alive at (\d+), counts ([0-9 ]+)\n', text)
    out['tt5_alive'] = int(m.group(1))
    out['tt5_counts'] = ints(m.group(2))
    est = re.findall(r'n =\s*(\d+): about ([0-9.e+]+) words', text)
    out['estimates'] = [(int(n), float(v)) for n, v in est]
    recomputed = re.findall(r'^\s+(\S+) \[([0-9 ]+)\]: longest (\d+), '
                            r'(\d+) words tested', text, re.M)
    out['tested'] = {name: (int(lg), int(t))
                     for name, _, lg, t in recomputed}
    return out


def parse_colours(text: str) -> dict[str, object]:
    """Parse the archived colouring log of the relation graph."""
    out: dict[str, object] = {}
    rows = re.findall(r'^\s+(.+?)\s+n =\s*(\d+)\s+(\d+) points\s+(\d+) lines'
                      r'\s+(\d+) colours$', text, re.M)
    out['rows'] = [(w.strip(), int(n), int(p), int(li), int(c))
                   for w, n, p, li, c in rows]
    m = re.search(r'fragments up to (\d+) letters: (\d+) points, (\d+) '
                  r'lines, (\d+) colours; (\d+) sets of four pairwise related '
                  r'factors, (\d+) of five', text)
    out['full'] = tuple(int(v) for v in m.groups())
    return out


def g11_counts(trust: dict) -> dict[str, tuple[int, int]]:
    """Lean-kernel share of main, abstract and all proved claims."""
    claims = [c for c in trust['claims'] if c['tier'] != 'open']

    def share(rows):
        lean = sum(c['tier'] == 'lean_kernel' for c in rows)
        return lean, len(rows)

    return {
        'main': share([c for c in claims if c['in_main']]),
        'abstract': share([c for c in claims if c['in_abstract']]),
        'all': share(claims),
    }


def factor_set(word: str, n: int) -> set[str]:
    return {word[i:i + n] for i in range(len(word) - n + 1)}


def distinct_images() -> bool:
    """U differs from h12(b5) and c(b5) up to reversal and complement."""
    def full_language(morph):
        # Expand until a window can meet at most two adjacent blocks.
        blocks = morph
        while min(map(len, blocks)) < COMPARE_LEN:
            blocks = tuple(apply_morph(word, blocks) for word in F_B5)
        factors = set()
        for pair in closed_bigrams():
            factors.update(factor_set(apply_morph(pair, blocks), COMPARE_LEN))
        return factors

    flip = str.maketrans('01', '10')
    mine = full_language(TAU)
    for morph in (H12, C_BO):
        theirs = full_language(morph)
        variants = (theirs, {w[::-1] for w in theirs},
                    {w.translate(flip) for w in theirs},
                    {w[::-1].translate(flip) for w in theirs})
        if any(v == mine for v in variants):
            return False
    return True


def emit_morphic(e: Emitter) -> dict[str, object]:
    """Items 1-2: b5, the bigram invariant, U and the tau decoder."""
    rows = ['0']
    for _ in range(ITER_STEPS):
        rows.append(apply_morph(rows[-1], F_B5))
    lengths = [len(r) for r in rows]
    e.check('b5_iterates_nested',
            all(rows[k + 1].startswith(rows[k]) for k in range(ITER_STEPS)))
    e.emit('b5_iter_steps', ITER_STEPS,
           note='input_param: last iterate index k shown')
    e.emit('b5_lengths', tex_list(lengths), note='|f^k(0)| for k = 0..8')
    e.emit('b5_prefix_len', lengths[5], note='|f^5(0)|')
    e.emit('b5_prefix', rows[5], note='f^5(0), the prefix in Box 1')

    bigrams = closed_bigrams()
    e.emit('bigram_count', len(bigrams), note='|B5|')
    e.emit('bigram_set', ', '.join(sorted(bigrams)), note='B5')
    images = []
    for ab in sorted(bigrams):
        fa, fb = apply_morph(ab[0], F_B5), apply_morph(ab[1], F_B5)
        across = fa[-1] + fb[0]
        e.check(f'bigram_boundary_{ab}', across in bigrams)
        images.append(f'${ab} \\mapsto {across}$')
    e.emit('bigram_boundary', ', '.join(images),
           note='boundary bigram of f(a)f(b) for each ab in B5')
    triples = [a + b + c for a in '01234' for b in '01234' for c in '01234'
               if a + b in bigrams and b + c in bigrams]
    e.check('triples_expand',
            all(len(apply_morph(t, F_B5)) > len(t) for t in triples))
    e.emit('valid_triples', len(triples), note='B5-valid triples')
    min_f3 = min(len(apply_morph(apply_morph(apply_morph(a, F_B5), F_B5),
                                 F_B5)) for a in '01234')
    e.check('f3_doubles', min_f3 >= 2)

    window = u_prefix(BIT_WINDOW)
    e.check('u_prefix_consistent', window[:U_LEAN] == u_prefix(U_LEAN))
    e.emit('u_short_len', U_SHORT, note='input_param: displayed prefix')
    e.emit('u_short', window[:U_SHORT], note='U[0..36]')
    e.emit('u_lean_len', U_LEAN, note='input_param: Lean-pinned prefix')
    e.emit('u_window', BIT_WINDOW, note='input_param: bit-count window')
    e.emit('u_zeros', window.count('0'), note='zeros in U[0..200]')
    e.emit('u_ones', window.count('1'), note='ones in U[0..200]')

    for a in '01234':
        e.check(f'tag_letter_{a}', tau_head_tag(TAU[int(a)]) == int(a))
    for ab in sorted(bigrams):
        e.check(f'tag_bigram_{ab}',
                tau_head_tag(apply_morph(ab, TAU)) == int(ab[0]))
    lookahead = 5
    short_images = []
    for t in triples:
        img = apply_morph(t, TAU)
        if len(img) >= lookahead:
            e.check(f'tag_triple_{t}', tau_head_tag(img[:lookahead]) == int(
                t[0]))
        else:
            short_images.append((t, img))
            e.check(f'tag_short_{t}', all(
                tau_head_tag(img + ext) == int(t[0])
                for ext in ('', '0', '1')))
    e.check('one_short_triple', len(short_images) == 1)
    e.emit('compare_len', COMPARE_LEN, note='input_param: comparison length')
    e.emit('sync_limit', SYNC_MAX, note='input_param: strict window limit')
    e.check('bigram_coverage', factor_set(rows[5], 2) == bigrams)
    e.check('u_not_h12_or_c', distinct_images())
    e.emit('tau_lookahead', lookahead, note='bits read by the decoder')
    e.emit_table('tau_decoder', decoder_rows(bigrams, short_images[0]))
    return {'bigrams': bigrams, 'window': window}


def emit_sync(e: Emitter, bigrams: set[str], log: dict) -> None:
    """Item 3: factor sets and the two-level synchronization tower."""
    blocks = long_blocks(bigrams)
    fac_b5 = factors(blocks, FACTOR_LEN)
    fac_u = factors([apply_morph(b, TAU) for b in blocks], FACTOR_LEN)
    e.emit('fac_len', FACTOR_LEN, note='input_param: factor length bound')
    e.emit('fac_b5', len(fac_b5), note='non-empty factors of b5, len <= 52')
    e.emit('fac_u', len(fac_u), note='non-empty factors of U, len <= 52')
    levels = (('0', TAU, fac_u, len(fac_u) + 1),
              ('1', F_B5, fac_b5, len(fac_b5) + 1))
    for (lvl, morph, facs, n_fac), step in zip(levels, log['steps']):
        r, m, thr, least = find_sync(blocks, morph)
        e.check(f'sync{lvl}_least_margin', least == r)
        short = sum(1 for w in facs if len(w) < thr)
        suf, pre = pieces(blocks, morph, r, thr)
        e.check(f'sync{lvl}_matches_log',
                (FACTOR_LEN, n_fac, r, m, thr, short, suf, pre) == step,
                detail=f'{step}')
        e.emit(f'sync{lvl}_maxlen', max(len(c) for c in morph),
               note='longest codeword')
        e.emit(f'sync{lvl}_r', r, note='margin')
        e.emit(f'sync{lvl}_m', m, note='synchronization length')
        e.emit(f'sync{lvl}_L', thr, note='length threshold')
        e.emit(f'sync{lvl}_short', short, note='short non-empty factors')
        e.emit(f'sync{lvl}_suf', suf, note='suffix pieces')
        e.emit(f'sync{lvl}_pre', pre, note='prefix pieces')


def emit_prefixes(e: Emitter, window: str) -> None:
    """Item 4: shortest prefixes of U containing C3, TT3 and TT4."""
    for name, spec in (('c3', C3), ('tt3', TT3), ('tt4', TT4)):
        graph = parse_graph(spec)
        n = 1
        while find_occurrence(graph, window[:n]) is None:
            n += 1
        e.emit(f'{name}_prefix', n, note=f'shortest prefix of U with {name}')


def emit_trees(e: Emitter, log: dict) -> None:
    """Item 5: exhaustive decision trees and TT5-avoiding counts."""
    names = (('tt3', 'T3_0', TT3), ('c3', 'T3_1', C3), ('tt4', 'T4_0', TT4),
             ('t41', 'T4_1', T4_1), ('t42', 'T4_2', T4_2),
             ('t43', 'T4_3', T4_3))
    others = []
    longest_of = {}
    for key, logname, spec in names:
        longest, tested, counts = AvoidanceTree(parse_graph(spec)).run()
        peak = max(counts)
        longest_of[key] = longest
        e.check(f'{key}_matches_log',
                log['deaths'][logname][1:] == (longest, peak)
                and log['tested'][logname] == (longest, tested))
        if key in ('t41', 't42', 't43'):
            others.append((longest, tested, peak))
            continue
        e.emit(f'{key}_longest', longest, note='longest avoiding word')
        e.emit(f'{key}_unavoid', longest + 1, note='unavoidable length')
        e.emit(f'{key}_tested', tested, note='words tested by the tree')
        e.emit(f'{key}_peak', peak, note='most avoiding words of one length')
        if key == 'tt4':
            e.emit('tt4_peak_at', counts.index(peak) + 1,
                   note='length of the peak')
    e.emit('t4o_longest', tex_list([o[0] for o in others]),
           note='longest avoiding words, T4_1..3')
    e.emit('t4o_unavoid', tex_list([o[0] + 1 for o in others]),
           note='unavoidable lengths, T4_1..3')
    e.emit('t4o_tested', tex_list([o[1] for o in others]),
           note='words tested, T4_1..3')
    e.emit('t4o_peak', tex_list([o[2] for o in others]),
           note='peaks, T4_1..3')

    tt3 = parse_graph(TT3)
    e.check('w16_sharp', find_occurrence(tt3, W16) is None
            and find_occurrence(parse_graph(C3), W16) is None)
    e.check('w16_length', len(W16) == longest_of['tt3'] == longest_of['c3'])
    w16_out, _ = xyx_pairs(W16)
    e.emit('w16_pairs', sum(len(v) for v in w16_out.values()),
           note='xyx-pairs of the sharpness witness')
    e.emit('t4_max', max(longest_of[k] for k in ('tt4', 't41', 't42', 't43')),
           note='largest longest-avoiding length, 4-vertex tournaments')
    _, tested, counts = AvoidanceTree(parse_graph(TT5), cap=TT5_CAP).run()
    e.check('tt5_counts_match_log', counts == log['tt5_counts'][:TT5_CAP])
    e.emit('tt5_cap', TT5_CAP, note='input_param: exact recount bound')
    e.emit('tt5_counts_lo', tex_list(counts), note='TT5 counts n=1..16')
    e.emit('tt5_counts_hi', tex_list(log['tt5_counts'][TT5_CAP:]),
           note='TT5 counts n=17..22 from the archived log')
    e.emit('tt5_alive', log['tt5_alive'], note='last exact length')
    e.emit('tt5_alive_count', log['tt5_counts'][-1], note='count at 22')

    tt5_arcs = sorted(parse_graph(TT5))
    e.emit('tt5_arcs', len(tt5_arcs), note='arcs of TT5')
    dels = {name: v for name, v in log['deaths'].items()
            if name.startswith('TT5-')}
    e.check('one_deletion_per_arc', len(dels) == len(tt5_arcs))
    lengths = [v[1] for v in dels.values()]
    peaks = [v[2] for v in dels.values()]
    e.emit('del_count', len(dels), note='single-arc deletions')
    e.emit('del_min', min(lengths), note='shortest longest-avoiding')
    e.emit('del_max', max(lengths), note='longest longest-avoiding')
    e.emit('del_max_unavoid', max(lengths) + 1, note='e04 unavoidable')
    e.emit('del_peak_min', min(peaks), note='smallest peak')
    e.emit('del_peak_max', max(peaks), note='largest peak (e04)')
    adjacent = [f'TT5-{a}{b}' for a, b in tt5_arcs if b == a + 1]
    e.emit('adj_arcs', ', '.join(f'$e_{{{n[4:]}}}$' for n in adjacent),
           note='adjacent arcs of TT5')
    e.check('adjacent_equal_tt4', all(
        dels[n][1] == log['deaths']['T4_0'][1] for n in adjacent))
    far = [f'TT5-{a}{b}' for a, b in tt5_arcs if b > a + 1]
    e.emit('far_arcs', ', '.join(f'$e_{{{n[4:]}}}$' for n in far),
           note='non-adjacent arcs of TT5')
    top = max(dels, key=lambda n: dels[n][1])
    e.emit('del_max_arc', f'e_{{{top[4:]}}}', note='deletion living longest')
    e.emit('far_sharp', tex_list([dels[n][1] for n in far]),
           note='sharp lengths, non-adjacent deletions')
    e.emit('far_unavoid', tex_list([dels[n][1] + 1 for n in far]),
           note='unavoidable lengths, non-adjacent deletions')

    est = dict(log['estimates'])
    n_hi = max(est)
    n_lo = min(n for n in est if n > log['tt5_alive'])
    mant, expo = f'{est[n_hi]:.0e}'.split('e')
    e.emit('walk_n', n_hi, note='largest estimated length')
    e.emit('walk_est', est[n_hi], tex=f'{mant} \\times 10^{{{int(expo)}}}',
           note='random-walk estimate at n = 200')
    e.emit('growth_lo_n', n_lo, note='first estimate past the exact range')
    e.emit('growth_lo', est[n_lo] ** (1 / n_lo), fmt='.2f',
           note='N(n)^(1/n) at the low end')
    e.emit('growth_hi', est[n_hi] ** (1 / n_hi), fmt='.2f',
           note='N(n)^(1/n) at n = 200')


def emit_direct(e: Emitter) -> None:
    """Item 6: direct search of U[0..500]."""
    word = u_prefix(DIRECT_LEN)
    out, inn = xyx_pairs(word)
    cubes = sum(1 for x, ys in out.items() if x in ys)
    hit = find_occurrence(parse_graph(TT5), word, table=(out, inn))
    e.check('direct_no_tt5', hit is None and cubes == 0)
    e.emit('direct_len', DIRECT_LEN, note='input_param: search window')
    e.emit('direct_pairs', sum(len(v) for v in out.values()),
           note='xyx-pairs in U[0..500]')


def emit_external(e: Emitter, proofs: dict, colours: dict,
                  prover2: tuple[int, list[int]]) -> None:
    """Archived external provers, direct searches and colourings."""
    states, freezes, dead, desubs = proofs['p1']
    parts, closed, cert_states = proofs['checker']
    cover, desub, desub_dead, freeze, freeze_dead = proofs['checker_sums']
    e.check('checker_matches_state_and_freeze_totals', cert_states == states
            and freeze == freezes and freeze_dead == dead)
    e.emit('p1_states', states, note='Prover 1 states expanded')
    e.emit('p1_freezes', freezes, note='Prover 1 freeze branches')
    e.emit('p1_dead', dead, note='Prover 1 immediately dead freezes')
    e.emit('p1_desubs', desubs, note='Prover 1 desubstitutions')
    e.emit_ratio('ck_closed', closed, parts, sep='/', note='parts CLOSED')
    e.emit('ck_desub', desub, note='checker desubstitution checks')
    e.emit('ck_desub_dead', desub_dead, note='checker dead desubs')
    e.emit('ck_cover', cover, note='checker cover tests')

    runs = {(who.split()[0], spec): (st, h)
            for who, spec, st, h in proofs['p2']}
    lemma3 = [v for (who, spec), v in runs.items()
              if who == 'falsifier' and spec == TT3]
    lemmac = [v for (who, spec), v in runs.items()
              if who == 'falsifier' and spec == C3]
    main = [v for (who, spec), v in runs.items()
            if who == 'falsifier' and spec == TT5]
    e.check('p2_rerun_agrees', all(
        runs[('reviewer', s)] == runs[('falsifier', s)]
        for s in (TT3, C3, TT5)))
    e.check('p2_no_hits', all(h == 0 for _, h in runs.values()))
    e.emit('p2_tt3', lemma3[0][0], note='Prover 2 long TT3 states')
    e.emit('p2_c3', lemmac[0][0], note='Prover 2 long C3 states')
    e.emit('p2_tt5', main[0][0], note='Prover 2 TT5 states')
    long_from, design_states = prover2
    e.check('p2_design_states', design_states == [
        lemma3[0][0], lemmac[0][0], main[0][0]])
    e.emit('p2_long', long_from, note='length from which a value is long')
    t5 = proofs['t5']
    e.check('t5_all_avoided', all(h == 0 for _, _, h in t5))
    e.emit('t5_count', len(t5), note='5-vertex tournaments run')
    e.emit('t5_min', min(st for _, st, _ in t5), note='fewest states')
    e.emit('t5_max', max(st for _, st, _ in t5), note='most states')

    n_big, cubes_big, tt5_big, arcs_big = proofs['direct_big']
    n_mid, arcs_mid, cubes_mid, found_mid = proofs['direct_mid']
    e.check('direct_logs_clean',
            cubes_big == tt5_big == cubes_mid == found_mid == 0)
    e.emit('dir_big_n', n_big, note='direct search prefix length')
    e.emit('dir_big_arcs', arcs_big, note='arcs in that search')
    e.emit('dir_mid_n', n_mid, note='second direct search prefix')
    e.emit('dir_mid_arcs', arcs_mid, note='arcs in second search')
    g_n, g_fac, g_arcs, g_pairs, g_cubes = proofs['graph']
    _, k3, k4, k5 = proofs['cliques']
    long_len, lk3, lk4, lk5 = proofs['long_cliques']
    e.check('graph_clean', g_cubes == k5 == lk3 == lk4 == lk5 == 0)
    e.emit('g_n', g_n, note='factor length bound of the factor graph')
    e.emit('g_factors', g_fac, note='factors up to that length')
    e.emit('g_arcs', g_arcs, note='directed xyx-arcs')
    e.emit('g_pairs', g_pairs, note='related unordered pairs')
    e.emit('g_k3', k3, note='triangles')
    e.emit('g_k4', k4, note='4-cliques')
    e.emit('g_long', long_len, note='length bound of the long-factor check')

    col_n, points, lines, ncol, sets4, sets5 = colours['full']
    e.check('colours_match_graph', col_n == g_n and lines == g_pairs
            and sets4 == k4 and sets5 == 0)
    e.emit('col_points', points, note='related factors coloured')
    e.emit('col_u', ncol, note='colours used for U')
    controls = [c for w, _, _, _, c in colours['rows']
                if w in ('Thue-Morse', 'Fibonacci', 'alpha(nar)',
                         'beta(nar)')]
    lengths = {w: n for w, n, _, _, _ in colours['rows']}
    for key, first, second in [('ctrl_classic', 'Thue-Morse', 'Fibonacci'),
                               ('ctrl_nar', 'alpha(nar)', 'beta(nar)')]:
        e.check(key + '_paired', lengths[first] == lengths[second])
        e.emit(key, lengths[first], note='prefix length for ' + first +
               ' and ' + second)
    e.emit('col_ctrl_min', min(controls), note='fewest control colours')
    e.emit('col_ctrl_max', max(controls), note='most control colours')


def emit_lean(e: Emitter, receipt: dict, trust: dict,
              modules: tuple[dict, dict]) -> None:
    """Lean receipt and claim-ledger counts."""
    e.check('lean_receipt_pass', receipt['status'] == 'PASS'
            and not receipt['allow_native_decide'])
    e.emit('lean_decls', receipt['declarations_verified'],
           note='axiom-audited declarations')
    count, imports = modules
    total = count.pop('total')
    e.check('lean_module_total', total == sum(count.values())
            == receipt['declarations_verified'])
    e.emit('lean_tt5_decls',
           sum(count[m] for m in import_closure(imports, 'TT5Avoid')),
           note='audited declarations in TT5Avoid and its public imports')
    e.emit('lean_files', receipt['source_files'], note='Lean source files')
    g11 = g11_counts(trust)
    e.emit_ratio('lean_main', *g11['main'], note='main results in Lean')
    e.emit_ratio('lean_abstract', *g11['abstract'],
                 note='abstract claims in Lean')
    e.emit_ratio('lean_all', *g11['all'], note='proved claims in Lean')


def main() -> None:
    e = Emitter()
    instant_witness_check()
    e.check('instant_witness_check', True)
    proofs = parse_proofs(read(PROOFS_LOG))
    threshold = parse_threshold(read(THRESHOLD_LOG))
    colours = parse_colours(read(COLOURS_LOG))
    receipt = json.loads(read(LEAN_RECEIPT))
    trust = json.loads(read(TRUST))

    found = emit_morphic(e)
    emit_sync(e, found['bigrams'], proofs)
    emit_prefixes(e, found['window'])
    emit_trees(e, threshold)
    emit_direct(e)
    emit_external(e, proofs, colours, parse_prover2(read(PROVER2_RECORD)))
    emit_lean(e, receipt, trust, parse_imports(read(LEAN_IMPORTS)))
    e.save()


if __name__ == '__main__':
    main()
