/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.CertB5Tables
public import XYXAvoid.CertTT3LongTreesS3
import XYXAvoid.CertTT3LongBaseS2 -- serialize CI lake build RAM

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

@[expose] public section

namespace XYXAvoid

theorem init8_p0_ok : checkInit8Slice cylSmallTbl tauDecPSTbl l0Hulls r0Hulls l0InitIdx r0InitIdx s3Tree (typesTau.take 14) = true := rfl

theorem init8_p1_ok : checkInit8Slice cylSmallTbl tauDecPSTbl l0Hulls r0Hulls l0InitIdx r0InitIdx s3Tree ((typesTau.drop 14).take 14) = true := rfl

theorem init8_p2_ok : checkInit8Slice cylSmallTbl tauDecPSTbl l0Hulls r0Hulls l0InitIdx r0InitIdx s3Tree ((typesTau.drop 28).take 14) = true := rfl

theorem init8_p3_ok : checkInit8Slice cylSmallTbl tauDecPSTbl l0Hulls r0Hulls l0InitIdx r0InitIdx s3Tree (typesTau.drop 42) = true := rfl

end XYXAvoid
