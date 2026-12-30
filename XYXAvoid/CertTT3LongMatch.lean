/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertTT3LongS3P0
public import XYXAvoid.CertTT3LongS3P1
public import XYXAvoid.CertTT3LongS3P2
public import XYXAvoid.CertTT3LongS3P3
public import XYXAvoid.CertTT3LongS3P4
public import XYXAvoid.CertTT3LongS3P5
public import XYXAvoid.CertTT3LongS3P6
public import XYXAvoid.CertTT3LongS3P7
import XYXAvoid.CertCase2P3 -- serialize CI lake build RAM

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

def s3List : List S3Entry :=
  s3List0 ++ s3List1 ++ s3List2 ++ s3List3 ++ s3List4 ++ s3List5 ++ s3List6 ++ s3List7

theorem s3_tree_match :
    bstMatchesList s3Tree
      (fun e => packS3 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1)
      (fun e => e.2.2.2.2.2.2.2.2) s3List = true := rfl

end XYXAvoid
