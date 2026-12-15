import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0214
import Diffraction.Enumeration.Checks.Batch0215
import Diffraction.Enumeration.Checks.Batch0216
import Diffraction.Enumeration.Checks.Batch0217
import Diffraction.Enumeration.Checks.Batch0218
import Diffraction.Enumeration.Checks.Batch0219
import Diffraction.Enumeration.Checks.Batch0220
import Diffraction.Enumeration.Checks.Batch0221
import Diffraction.Enumeration.Checks.Batch0222
import Diffraction.Enumeration.Checks.Batch0223
import Diffraction.Enumeration.Checks.Batch0224
import Diffraction.Enumeration.Checks.Batch0225
import Diffraction.Enumeration.Checks.Batch0226
import Diffraction.Enumeration.Checks.Batch0227
import Diffraction.Enumeration.Checks.Batch0228
import Diffraction.Enumeration.Checks.Batch0229
import Diffraction.Enumeration.Checks.Batch0230
import Diffraction.Enumeration.Checks.Batch0231
import Diffraction.Enumeration.Checks.Batch0232
import Diffraction.Enumeration.Checks.Batch0233
import Diffraction.Enumeration.Checks.Batch0234
import Diffraction.Enumeration.Checks.Batch0235
import Diffraction.Enumeration.Checks.Batch0236

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved0603 : Job ⟨11,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0603) (checked grid11x3x2 block0603_0_0)

theorem solved0105 : Job ⟨11,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0105) (checked grid11x3x2 block0105_0_0)

theorem solved1178 : Job ⟨11,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1178) (branch_split (p := plan1178) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1178) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x3x2 block1178_2_0)
      (checked grid11x3x2 block1178_2_1))
    (branch_split (p := plan1178) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1178) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block1178_3_4)
        (checked grid11x3x2 block1178_3_5))
      (branch_split (p := plan1178) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block1178_3_6)
        (checked grid11x3x2 block1178_3_7))))

theorem solved1488 : Job ⟨11,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1488) (checked grid11x3x2 block1488_0_0)

theorem solved1853 : Job ⟨11,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1853) (checked grid11x3x2 block1853_0_0)

theorem solved0021 : Job ⟨11,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0021) (branch_split (p := plan0021) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0021_1_0)
    (branch_split (p := plan0021) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0021) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block0021_3_4)
        (branch_split (p := plan0021) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0021) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0021) (n := 5) (j := 20) (by decide +kernel)
              (branch_split (p := plan0021) (n := 6) (j := 40) (by decide +kernel)
              (branch_split (p := plan0021) (n := 7) (j := 80) (by decide +kernel)
              (checked grid11x3x2 block0021_8_160)
              (checked grid11x3x2 block0021_8_161))
              (checked grid11x3x2 block0021_7_81))
              (branch_split (p := plan0021) (n := 6) (j := 41) (by decide +kernel)
              (checked grid11x3x2 block0021_7_82)
              (checked grid11x3x2 block0021_7_83)))
            (branch_split (p := plan0021) (n := 5) (j := 21) (by decide +kernel)
              (branch_split (p := plan0021) (n := 6) (j := 42) (by decide +kernel)
              (checked grid11x3x2 block0021_7_84)
              (checked grid11x3x2 block0021_7_85))
              (checked grid11x3x2 block0021_6_43)))
          (branch_split (p := plan0021) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0021) (n := 5) (j := 22) (by decide +kernel)
              (checked grid11x3x2 block0021_6_44)
              (branch_split (p := plan0021) (n := 6) (j := 45) (by decide +kernel)
              (checked grid11x3x2 block0021_7_90)
              (checked grid11x3x2 block0021_7_91)))
            (checked grid11x3x2 block0021_5_23))))
      (branch_split (p := plan0021) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0021) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0021) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0021) (n := 5) (j := 24) (by decide +kernel)
              (branch_split (p := plan0021) (n := 6) (j := 48) (by decide +kernel)
              (branch_split (p := plan0021) (n := 7) (j := 96) (by decide +kernel)
              (checked grid11x3x2 block0021_8_192)
              (checked grid11x3x2 block0021_8_193))
              (checked grid11x3x2 block0021_7_97))
              (branch_split (p := plan0021) (n := 6) (j := 49) (by decide +kernel)
              (checked grid11x3x2 block0021_7_98)
              (checked grid11x3x2 block0021_7_99)))
            (branch_split (p := plan0021) (n := 5) (j := 25) (by decide +kernel)
              (branch_split (p := plan0021) (n := 6) (j := 50) (by decide +kernel)
              (checked grid11x3x2 block0021_7_100)
              (checked grid11x3x2 block0021_7_101))
              (checked grid11x3x2 block0021_6_51)))
          (branch_split (p := plan0021) (n := 4) (j := 13) (by decide +kernel)
            (branch_split (p := plan0021) (n := 5) (j := 26) (by decide +kernel)
              (checked grid11x3x2 block0021_6_52)
              (branch_split (p := plan0021) (n := 6) (j := 53) (by decide +kernel)
              (checked grid11x3x2 block0021_7_106)
              (checked grid11x3x2 block0021_7_107)))
            (checked grid11x3x2 block0021_5_27)))
        (checked grid11x3x2 block0021_3_7))))

theorem solved0753 : Job ⟨11,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0753) (checked grid11x3x2 block0753_0_0)

theorem solved0156 : Job ⟨11,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0156) (branch_split (p := plan0156) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0156_1_0)
    (branch_split (p := plan0156) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block0156_2_2)
      (checked grid11x3x2 block0156_2_3)))

theorem solved0910 : Job ⟨11,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan0910) (branch_split (p := plan0910) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0910) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x3x2 block0910_2_0)
      (checked grid11x3x2 block0910_2_1))
    (branch_split (p := plan0910) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0910) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block0910_3_4)
        (checked grid11x3x2 block0910_3_5))
      (branch_split (p := plan0910) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block0910_3_6)
        (checked grid11x3x2 block0910_3_7))))

theorem solved1302 : Job ⟨11,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1302) (checked grid11x3x2 block1302_0_0)

theorem solved1261 : Job ⟨11,3,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1261) (checked grid11x3x2 block1261_0_0)

theorem solved0045 : Job ⟨11,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0045) (branch_split (p := plan0045) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0045_1_0)
    (branch_split (p := plan0045) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0045) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block0045_3_4)
        (checked grid11x3x2 block0045_3_5))
      (branch_split (p := plan0045) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block0045_3_6)
        (checked grid11x3x2 block0045_3_7))))

theorem solved0806 : Job ⟨11,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan0806) (checked grid11x3x2 block0806_0_0)

theorem solved0237 : Job ⟨11,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0237) (branch_split (p := plan0237) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0237) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x3x2 block0237_2_0)
      (checked grid11x3x2 block0237_2_1))
    (branch_split (p := plan0237) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0237) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block0237_3_4)
        (checked grid11x3x2 block0237_3_5))
      (branch_split (p := plan0237) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block0237_3_6)
        (checked grid11x3x2 block0237_3_7))))

theorem solved0683 : Job ⟨11,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0683) (branch_split (p := plan0683) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0683_1_0)
    (branch_split (p := plan0683) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0683) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block0683_3_4)
        (checked grid11x3x2 block0683_3_5))
      (branch_split (p := plan0683) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block0683_3_6)
        (checked grid11x3x2 block0683_3_7))))

theorem solved1198 : Job ⟨11,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1198) (branch_split (p := plan1198) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block1198_1_0)
    (branch_split (p := plan1198) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block1198_2_2)
      (checked grid11x3x2 block1198_2_3)))

theorem solved0607 : Job ⟨11,3,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0607) (checked grid11x3x2 block0607_0_0)

theorem solved0095 : Job ⟨11,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0095) (branch_split (p := plan0095) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0095_1_0)
    (branch_split (p := plan0095) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0095) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0095) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x3x2 block0095_4_8)
          (checked grid11x3x2 block0095_4_9))
        (checked grid11x3x2 block0095_3_5))
      (branch_split (p := plan0095) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x3x2 block0095_3_6)
        (checked grid11x3x2 block0095_3_7))))

theorem solved0976 : Job ⟨11,3,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan0976) (branch_split (p := plan0976) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0976_1_0)
    (checked grid11x3x2 block0976_1_1))

theorem solved0354 : Job ⟨11,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0354) (branch_split (p := plan0354) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0354) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0354) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x3x2 block0354_3_0)
        (checked grid11x3x2 block0354_3_1))
      (branch_split (p := plan0354) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x3x2 block0354_3_2)
        (checked grid11x3x2 block0354_3_3)))
    (branch_split (p := plan0354) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0354) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0354) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x3x2 block0354_4_8)
          (checked grid11x3x2 block0354_4_9))
        (branch_split (p := plan0354) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x3x2 block0354_4_10)
          (checked grid11x3x2 block0354_4_11)))
      (branch_split (p := plan0354) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0354) (n := 3) (j := 6) (by decide +kernel)
          (checked grid11x3x2 block0354_4_12)
          (checked grid11x3x2 block0354_4_13))
        (branch_split (p := plan0354) (n := 3) (j := 7) (by decide +kernel)
          (checked grid11x3x2 block0354_4_14)
          (checked grid11x3x2 block0354_4_15)))))

theorem solved0498 : Job ⟨11,3,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0498) (branch_split (p := plan0498) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0498_1_0)
    (branch_split (p := plan0498) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block0498_2_2)
      (checked grid11x3x2 block0498_2_3)))

theorem solved1082 : Job ⟨11,3,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1082) (branch_split (p := plan1082) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block1082_1_0)
    (checked grid11x3x2 block1082_1_1))

theorem solved0273 : Job ⟨11,3,2⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0273) (checked grid11x3x2 block0273_0_0)

theorem solved0276 : Job ⟨11,3,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0276) (branch_split (p := plan0276) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0276_1_0)
    (branch_split (p := plan0276) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block0276_2_2)
      (checked grid11x3x2 block0276_2_3)))

theorem solved1087 : Job ⟨11,3,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1087) (branch_split (p := plan1087) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block1087_1_0)
    (branch_split (p := plan1087) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block1087_2_2)
      (checked grid11x3x2 block1087_2_3)))

theorem solved0512 : Job ⟨11,3,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0512) (branch_split (p := plan0512) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0512) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0512) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x3x2 block0512_3_0)
        (checked grid11x3x2 block0512_3_1))
      (branch_split (p := plan0512) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x3x2 block0512_3_2)
        (checked grid11x3x2 block0512_3_3)))
    (branch_split (p := plan0512) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0512) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0512) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0512) (n := 4) (j := 8) (by decide +kernel)
            (checked grid11x3x2 block0512_5_16)
            (checked grid11x3x2 block0512_5_17))
          (branch_split (p := plan0512) (n := 4) (j := 9) (by decide +kernel)
            (checked grid11x3x2 block0512_5_18)
            (checked grid11x3x2 block0512_5_19)))
        (branch_split (p := plan0512) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0512) (n := 4) (j := 10) (by decide +kernel)
            (checked grid11x3x2 block0512_5_20)
            (checked grid11x3x2 block0512_5_21))
          (branch_split (p := plan0512) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x3x2 block0512_5_22)
            (checked grid11x3x2 block0512_5_23))))
      (branch_split (p := plan0512) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0512) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0512) (n := 4) (j := 12) (by decide +kernel)
            (checked grid11x3x2 block0512_5_24)
            (checked grid11x3x2 block0512_5_25))
          (branch_split (p := plan0512) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x3x2 block0512_5_26)
            (checked grid11x3x2 block0512_5_27)))
        (branch_split (p := plan0512) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0512) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x3x2 block0512_5_28)
            (checked grid11x3x2 block0512_5_29))
          (branch_split (p := plan0512) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x3x2 block0512_5_30)
            (checked grid11x3x2 block0512_5_31))))))

theorem solved0340 : Job ⟨11,3,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0340) (checked grid11x3x2 block0340_0_0)

theorem solved0962 : Job ⟨11,3,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0962) (checked grid11x3x2 block0962_0_0)

theorem solved0094 : Job ⟨11,3,2⟩ ⟨7,3,2⟩ :=
  branch_root (p := plan0094) (checked grid11x3x2 block0094_0_0)

theorem solved0609 : Job ⟨11,3,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0609) (branch_split (p := plan0609) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0609_1_0)
    (branch_split (p := plan0609) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block0609_2_2)
      (checked grid11x3x2 block0609_2_3)))

theorem solved1210 : Job ⟨11,3,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1210) (branch_split (p := plan1210) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block1210_1_0)
    (branch_split (p := plan1210) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1210) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x3x2 block1210_3_4)
        (checked grid11x3x2 block1210_3_5))
      (checked grid11x3x2 block1210_2_3)))

theorem solved0690 : Job ⟨11,3,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0690) (branch_split (p := plan0690) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0690) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0690) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0690) (n := 3) (j := 0) (by decide +kernel)
          (checked grid11x3x2 block0690_4_0)
          (checked grid11x3x2 block0690_4_1))
        (branch_split (p := plan0690) (n := 3) (j := 1) (by decide +kernel)
          (checked grid11x3x2 block0690_4_2)
          (checked grid11x3x2 block0690_4_3)))
      (branch_split (p := plan0690) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0690) (n := 3) (j := 2) (by decide +kernel)
          (checked grid11x3x2 block0690_4_4)
          (checked grid11x3x2 block0690_4_5))
        (branch_split (p := plan0690) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x3x2 block0690_4_6)
          (checked grid11x3x2 block0690_4_7))))
    (branch_split (p := plan0690) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0690) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0690) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0690) (n := 4) (j := 8) (by decide +kernel)
            (checked grid11x3x2 block0690_5_16)
            (checked grid11x3x2 block0690_5_17))
          (branch_split (p := plan0690) (n := 4) (j := 9) (by decide +kernel)
            (checked grid11x3x2 block0690_5_18)
            (checked grid11x3x2 block0690_5_19)))
        (branch_split (p := plan0690) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0690) (n := 4) (j := 10) (by decide +kernel)
            (checked grid11x3x2 block0690_5_20)
            (checked grid11x3x2 block0690_5_21))
          (branch_split (p := plan0690) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x3x2 block0690_5_22)
            (checked grid11x3x2 block0690_5_23))))
      (branch_split (p := plan0690) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0690) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0690) (n := 4) (j := 12) (by decide +kernel)
            (checked grid11x3x2 block0690_5_24)
            (checked grid11x3x2 block0690_5_25))
          (branch_split (p := plan0690) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x3x2 block0690_5_26)
            (checked grid11x3x2 block0690_5_27)))
        (branch_split (p := plan0690) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0690) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x3x2 block0690_5_28)
            (checked grid11x3x2 block0690_5_29))
          (branch_split (p := plan0690) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x3x2 block0690_5_30)
            (checked grid11x3x2 block0690_5_31))))))

theorem solved0226 : Job ⟨11,3,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0226) (checked grid11x3x2 block0226_0_0)

theorem solved0804 : Job ⟨11,3,2⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0804) (checked grid11x3x2 block0804_0_0)

theorem solved0044 : Job ⟨11,3,2⟩ ⟨8,3,2⟩ :=
  branch_root (p := plan0044) (branch_split (p := plan0044) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x3x2 block0044_1_0)
    (branch_split (p := plan0044) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x3x2 block0044_2_2)
      (checked grid11x3x2 block0044_2_3)))

theorem solved1270 : Job ⟨11,3,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1270) (checked grid11x3x2 block1270_0_0)

theorem solved1298 : Job ⟨11,3,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1298) (checked grid11x3x2 block1298_0_0)

theorem solved0922 : Job ⟨11,3,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0922) (branch_split (p := plan0922) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0922) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0922) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0922) (n := 3) (j := 0) (by decide +kernel)
          (checked grid11x3x2 block0922_4_0)
          (checked grid11x3x2 block0922_4_1))
        (branch_split (p := plan0922) (n := 3) (j := 1) (by decide +kernel)
          (checked grid11x3x2 block0922_4_2)
          (checked grid11x3x2 block0922_4_3)))
      (branch_split (p := plan0922) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0922) (n := 3) (j := 2) (by decide +kernel)
          (checked grid11x3x2 block0922_4_4)
          (checked grid11x3x2 block0922_4_5))
        (branch_split (p := plan0922) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x3x2 block0922_4_6)
          (checked grid11x3x2 block0922_4_7))))
    (branch_split (p := plan0922) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0922) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0922) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0922) (n := 4) (j := 8) (by decide +kernel)
            (checked grid11x3x2 block0922_5_16)
            (checked grid11x3x2 block0922_5_17))
          (branch_split (p := plan0922) (n := 4) (j := 9) (by decide +kernel)
            (checked grid11x3x2 block0922_5_18)
            (checked grid11x3x2 block0922_5_19)))
        (branch_split (p := plan0922) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0922) (n := 4) (j := 10) (by decide +kernel)
            (checked grid11x3x2 block0922_5_20)
            (checked grid11x3x2 block0922_5_21))
          (branch_split (p := plan0922) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x3x2 block0922_5_22)
            (checked grid11x3x2 block0922_5_23))))
      (branch_split (p := plan0922) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0922) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0922) (n := 4) (j := 12) (by decide +kernel)
            (checked grid11x3x2 block0922_5_24)
            (checked grid11x3x2 block0922_5_25))
          (branch_split (p := plan0922) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x3x2 block0922_5_26)
            (checked grid11x3x2 block0922_5_27)))
        (branch_split (p := plan0922) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0922) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x3x2 block0922_5_28)
            (checked grid11x3x2 block0922_5_29))
          (branch_split (p := plan0922) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x3x2 block0922_5_30)
            (checked grid11x3x2 block0922_5_31))))))

theorem solved0151 : Job ⟨11,3,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0151) (checked grid11x3x2 block0151_0_0)

theorem solved0743 : Job ⟨11,3,2⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0743) (checked grid11x3x2 block0743_0_0)

theorem solved1864 : Job ⟨11,3,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1864) (checked grid11x3x2 block1864_0_0)

theorem solved1474 : Job ⟨11,3,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan1474) (checked grid11x3x2 block1474_0_0)

theorem solved1186 : Job ⟨11,3,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1186) (branch_split (p := plan1186) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1186) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1186) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan1186) (n := 3) (j := 0) (by decide +kernel)
          (checked grid11x3x2 block1186_4_0)
          (checked grid11x3x2 block1186_4_1))
        (checked grid11x3x2 block1186_3_1))
      (branch_split (p := plan1186) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1186) (n := 3) (j := 2) (by decide +kernel)
          (checked grid11x3x2 block1186_4_4)
          (checked grid11x3x2 block1186_4_5))
        (branch_split (p := plan1186) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x3x2 block1186_4_6)
          (checked grid11x3x2 block1186_4_7))))
    (branch_split (p := plan1186) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1186) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1186) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x3x2 block1186_4_8)
          (checked grid11x3x2 block1186_4_9))
        (branch_split (p := plan1186) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x3x2 block1186_4_10)
          (checked grid11x3x2 block1186_4_11)))
      (branch_split (p := plan1186) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1186) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan1186) (n := 4) (j := 12) (by decide +kernel)
            (checked grid11x3x2 block1186_5_24)
            (checked grid11x3x2 block1186_5_25))
          (branch_split (p := plan1186) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x3x2 block1186_5_26)
            (checked grid11x3x2 block1186_5_27)))
        (branch_split (p := plan1186) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan1186) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x3x2 block1186_5_28)
            (checked grid11x3x2 block1186_5_29))
          (branch_split (p := plan1186) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x3x2 block1186_5_30)
            (checked grid11x3x2 block1186_5_31))))))

theorem solved0101 : Job ⟨11,3,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0101) (checked grid11x3x2 block0101_0_0)

theorem solved0596 : Job ⟨11,3,2⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0596) (checked grid11x3x2 block0596_0_0)

theorem solved2381 : Job ⟨11,3,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2381) (checked grid11x3x2 block2381_0_0)

theorem solved1566 : Job ⟨11,3,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1566) (checked grid11x3x2 block1566_0_0)

theorem done11x3x2 : Done ⟨11,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨7,3,1⟩,⟨7,3,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨8,3,1⟩,⟨8,3,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩]) (by decide +kernel)
    (cons_job solved0603
    (cons_job solved0105
    (cons_job solved1178
    (cons_job solved1488
    (cons_job solved1853
    (cons_job solved0021
    (cons_job solved0753
    (cons_job solved0156
    (cons_job solved0910
    (cons_job solved1302
    (cons_job solved1261
    (cons_job solved0045
    (cons_job solved0806
    (cons_job solved0237
    (cons_job solved0683
    (cons_job solved1198
    (cons_job solved0607
    (cons_job solved0095
    (cons_job solved0976
    (cons_job solved0354
    (cons_job solved0498
    (cons_job solved1082
    (cons_job solved0273
    (cons_job solved0276
    (cons_job solved1087
    (cons_job solved0512
    (cons_job solved0340
    (cons_job solved0962
    (cons_job solved0094
    (cons_job solved0609
    (cons_job solved1210
    (cons_job solved0690
    (cons_job solved0226
    (cons_job solved0804
    (cons_job solved0044
    (cons_job solved1270
    (cons_job solved1298
    (cons_job solved0922
    (cons_job solved0151
    (cons_job solved0743
    (cons_job solved1864
    (cons_job solved1474
    (cons_job solved1186
    (cons_job solved0101
    (cons_job solved0596
    (cons_job solved2381
    (cons_job solved1566
    (nil_jobs _))))))))))))))))))))))))))))))))))))))))))))))))

theorem solved0373 : Job ⟨17,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0373) (checked grid17x2x2 block0373_0_0)

theorem solved0374 : Job ⟨17,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0374) (checked grid17x2x2 block0374_0_0)

theorem solved1584 : Job ⟨17,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1584) (checked grid17x2x2 block1584_0_0)

theorem solved0003 : Job ⟨17,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0003) (branch_split (p := plan0003) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0003_1_0)
    (branch_split (p := plan0003) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0003) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0003_3_4)
        (branch_split (p := plan0003) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0003) (n := 4) (j := 10) (by decide +kernel)
            (checked grid17x2x2 block0003_5_20)
            (checked grid17x2x2 block0003_5_21))
          (checked grid17x2x2 block0003_4_11)))
      (branch_split (p := plan0003) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0003) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0003) (n := 4) (j := 12) (by decide +kernel)
            (checked grid17x2x2 block0003_5_24)
            (checked grid17x2x2 block0003_5_25))
          (checked grid17x2x2 block0003_4_13))
        (checked grid17x2x2 block0003_3_7))))

theorem solved0366 : Job ⟨17,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0366) (checked grid17x2x2 block0366_0_0)

theorem solved0367 : Job ⟨17,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0367) (checked grid17x2x2 block0367_0_0)

theorem solved1215 : Job ⟨17,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1215) (checked grid17x2x2 block1215_0_0)

theorem solved0008 : Job ⟨17,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0008) (branch_split (p := plan0008) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0008_1_0)
    (branch_split (p := plan0008) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0008) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0008_3_4)
        (checked grid17x2x2 block0008_3_5))
      (branch_split (p := plan0008) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0008_3_6)
        (checked grid17x2x2 block0008_3_7))))

theorem solved0359 : Job ⟨17,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan0359) (checked grid17x2x2 block0359_0_0)

theorem solved0360 : Job ⟨17,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0360) (checked grid17x2x2 block0360_0_0)

theorem solved0800 : Job ⟨17,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0800) (checked grid17x2x2 block0800_0_0)

theorem solved0013 : Job ⟨17,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0013) (branch_split (p := plan0013) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0013_1_0)
    (branch_split (p := plan0013) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0013) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0013) (n := 3) (j := 4) (by decide +kernel)
          (checked grid17x2x2 block0013_4_8)
          (branch_split (p := plan0013) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0013) (n := 5) (j := 18) (by decide +kernel)
              (checked grid17x2x2 block0013_6_36)
              (checked grid17x2x2 block0013_6_37))
            (checked grid17x2x2 block0013_5_19)))
        (branch_split (p := plan0013) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0013) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0013) (n := 5) (j := 20) (by decide +kernel)
              (checked grid17x2x2 block0013_6_40)
              (checked grid17x2x2 block0013_6_41))
            (checked grid17x2x2 block0013_5_21))
          (checked grid17x2x2 block0013_4_11)))
      (branch_split (p := plan0013) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0013) (n := 3) (j := 6) (by decide +kernel)
          (checked grid17x2x2 block0013_4_12)
          (checked grid17x2x2 block0013_4_13))
        (branch_split (p := plan0013) (n := 3) (j := 7) (by decide +kernel)
          (checked grid17x2x2 block0013_4_14)
          (checked grid17x2x2 block0013_4_15)))))

theorem solved0355 : Job ⟨17,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan0355) (branch_split (p := plan0355) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0355_1_0)
    (branch_split (p := plan0355) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0355_2_2)
      (checked grid17x2x2 block0355_2_3)))

theorem solved0356 : Job ⟨17,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0356) (branch_split (p := plan0356) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0356_1_0)
    (branch_split (p := plan0356) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0356_2_2)
      (checked grid17x2x2 block0356_2_3)))

theorem solved0543 : Job ⟨17,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0543) (checked grid17x2x2 block0543_0_0)

theorem solved0024 : Job ⟨17,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0024) (branch_split (p := plan0024) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0024_1_0)
    (branch_split (p := plan0024) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0024) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0024) (n := 3) (j := 4) (by decide +kernel)
          (checked grid17x2x2 block0024_4_8)
          (checked grid17x2x2 block0024_4_9))
        (branch_split (p := plan0024) (n := 3) (j := 5) (by decide +kernel)
          (checked grid17x2x2 block0024_4_10)
          (checked grid17x2x2 block0024_4_11)))
      (branch_split (p := plan0024) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0024) (n := 3) (j := 6) (by decide +kernel)
          (checked grid17x2x2 block0024_4_12)
          (checked grid17x2x2 block0024_4_13))
        (branch_split (p := plan0024) (n := 3) (j := 7) (by decide +kernel)
          (checked grid17x2x2 block0024_4_14)
          (checked grid17x2x2 block0024_4_15)))))

theorem solved0346 : Job ⟨17,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan0346) (branch_split (p := plan0346) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0346) (n := 1) (j := 0) (by decide +kernel)
      (checked grid17x2x2 block0346_2_0)
      (checked grid17x2x2 block0346_2_1))
    (branch_split (p := plan0346) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0346) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0346_3_4)
        (checked grid17x2x2 block0346_3_5))
      (branch_split (p := plan0346) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0346_3_6)
        (checked grid17x2x2 block0346_3_7))))

theorem solved0347 : Job ⟨17,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0347) (branch_split (p := plan0347) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0347) (n := 1) (j := 0) (by decide +kernel)
      (checked grid17x2x2 block0347_2_0)
      (checked grid17x2x2 block0347_2_1))
    (branch_split (p := plan0347) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0347) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0347_3_4)
        (checked grid17x2x2 block0347_3_5))
      (branch_split (p := plan0347) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0347_3_6)
        (checked grid17x2x2 block0347_3_7))))

theorem solved0282 : Job ⟨17,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0282) (branch_split (p := plan0282) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0282_1_0)
    (branch_split (p := plan0282) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0282_2_2)
      (checked grid17x2x2 block0282_2_3)))

theorem solved0034 : Job ⟨17,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0034) (branch_split (p := plan0034) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0034_1_0)
    (branch_split (p := plan0034) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0034) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0034) (n := 3) (j := 4) (by decide +kernel)
          (checked grid17x2x2 block0034_4_8)
          (checked grid17x2x2 block0034_4_9))
        (branch_split (p := plan0034) (n := 3) (j := 5) (by decide +kernel)
          (checked grid17x2x2 block0034_4_10)
          (checked grid17x2x2 block0034_4_11)))
      (branch_split (p := plan0034) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0034) (n := 3) (j := 6) (by decide +kernel)
          (checked grid17x2x2 block0034_4_12)
          (checked grid17x2x2 block0034_4_13))
        (branch_split (p := plan0034) (n := 3) (j := 7) (by decide +kernel)
          (checked grid17x2x2 block0034_4_14)
          (checked grid17x2x2 block0034_4_15)))))

theorem solved0342 : Job ⟨17,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan0342) (branch_split (p := plan0342) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0342) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0342) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0342) (n := 3) (j := 0) (by decide +kernel)
          (checked grid17x2x2 block0342_4_0)
          (checked grid17x2x2 block0342_4_1))
        (branch_split (p := plan0342) (n := 3) (j := 1) (by decide +kernel)
          (checked grid17x2x2 block0342_4_2)
          (checked grid17x2x2 block0342_4_3)))
      (branch_split (p := plan0342) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0342) (n := 3) (j := 2) (by decide +kernel)
          (checked grid17x2x2 block0342_4_4)
          (checked grid17x2x2 block0342_4_5))
        (checked grid17x2x2 block0342_3_3)))
    (branch_split (p := plan0342) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0342) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0342) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0342) (n := 4) (j := 8) (by decide +kernel)
            (checked grid17x2x2 block0342_5_16)
            (checked grid17x2x2 block0342_5_17))
          (branch_split (p := plan0342) (n := 4) (j := 9) (by decide +kernel)
            (checked grid17x2x2 block0342_5_18)
            (checked grid17x2x2 block0342_5_19)))
        (branch_split (p := plan0342) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0342) (n := 4) (j := 10) (by decide +kernel)
            (checked grid17x2x2 block0342_5_20)
            (checked grid17x2x2 block0342_5_21))
          (branch_split (p := plan0342) (n := 4) (j := 11) (by decide +kernel)
            (checked grid17x2x2 block0342_5_22)
            (checked grid17x2x2 block0342_5_23))))
      (branch_split (p := plan0342) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0342) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0342) (n := 4) (j := 12) (by decide +kernel)
            (checked grid17x2x2 block0342_5_24)
            (checked grid17x2x2 block0342_5_25))
          (branch_split (p := plan0342) (n := 4) (j := 13) (by decide +kernel)
            (checked grid17x2x2 block0342_5_26)
            (checked grid17x2x2 block0342_5_27)))
        (branch_split (p := plan0342) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0342) (n := 4) (j := 14) (by decide +kernel)
            (checked grid17x2x2 block0342_5_28)
            (checked grid17x2x2 block0342_5_29))
          (branch_split (p := plan0342) (n := 4) (j := 15) (by decide +kernel)
            (checked grid17x2x2 block0342_5_30)
            (checked grid17x2x2 block0342_5_31))))))

theorem solved0343 : Job ⟨17,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0343) (branch_split (p := plan0343) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0343) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0343) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0343) (n := 3) (j := 0) (by decide +kernel)
          (checked grid17x2x2 block0343_4_0)
          (checked grid17x2x2 block0343_4_1))
        (branch_split (p := plan0343) (n := 3) (j := 1) (by decide +kernel)
          (checked grid17x2x2 block0343_4_2)
          (checked grid17x2x2 block0343_4_3)))
      (branch_split (p := plan0343) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0343) (n := 3) (j := 2) (by decide +kernel)
          (checked grid17x2x2 block0343_4_4)
          (checked grid17x2x2 block0343_4_5))
        (checked grid17x2x2 block0343_3_3)))
    (branch_split (p := plan0343) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0343) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0343) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0343) (n := 4) (j := 8) (by decide +kernel)
            (checked grid17x2x2 block0343_5_16)
            (checked grid17x2x2 block0343_5_17))
          (branch_split (p := plan0343) (n := 4) (j := 9) (by decide +kernel)
            (checked grid17x2x2 block0343_5_18)
            (checked grid17x2x2 block0343_5_19)))
        (branch_split (p := plan0343) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0343) (n := 4) (j := 10) (by decide +kernel)
            (checked grid17x2x2 block0343_5_20)
            (checked grid17x2x2 block0343_5_21))
          (branch_split (p := plan0343) (n := 4) (j := 11) (by decide +kernel)
            (checked grid17x2x2 block0343_5_22)
            (checked grid17x2x2 block0343_5_23))))
      (branch_split (p := plan0343) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0343) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0343) (n := 4) (j := 12) (by decide +kernel)
            (checked grid17x2x2 block0343_5_24)
            (checked grid17x2x2 block0343_5_25))
          (branch_split (p := plan0343) (n := 4) (j := 13) (by decide +kernel)
            (checked grid17x2x2 block0343_5_26)
            (checked grid17x2x2 block0343_5_27)))
        (branch_split (p := plan0343) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0343) (n := 4) (j := 14) (by decide +kernel)
            (checked grid17x2x2 block0343_5_28)
            (checked grid17x2x2 block0343_5_29))
          (branch_split (p := plan0343) (n := 4) (j := 15) (by decide +kernel)
            (checked grid17x2x2 block0343_5_30)
            (checked grid17x2x2 block0343_5_31))))))

theorem solved0158 : Job ⟨17,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0158) (branch_split (p := plan0158) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0158_1_0)
    (branch_split (p := plan0158) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0158_2_2)
      (checked grid17x2x2 block0158_2_3)))

theorem solved0061 : Job ⟨17,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0061) (branch_split (p := plan0061) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0061_1_0)
    (branch_split (p := plan0061) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0061) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0061) (n := 3) (j := 4) (by decide +kernel)
          (checked grid17x2x2 block0061_4_8)
          (checked grid17x2x2 block0061_4_9))
        (branch_split (p := plan0061) (n := 3) (j := 5) (by decide +kernel)
          (checked grid17x2x2 block0061_4_10)
          (checked grid17x2x2 block0061_4_11)))
      (branch_split (p := plan0061) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0061) (n := 3) (j := 6) (by decide +kernel)
          (checked grid17x2x2 block0061_4_12)
          (checked grid17x2x2 block0061_4_13))
        (branch_split (p := plan0061) (n := 3) (j := 7) (by decide +kernel)
          (checked grid17x2x2 block0061_4_14)
          (checked grid17x2x2 block0061_4_15)))))

theorem solved0335 : Job ⟨17,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan0335) (branch_split (p := plan0335) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0335) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0335) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0335) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 0) (by decide +kernel)
            (checked grid17x2x2 block0335_5_0)
            (checked grid17x2x2 block0335_5_1))
          (branch_split (p := plan0335) (n := 4) (j := 1) (by decide +kernel)
            (checked grid17x2x2 block0335_5_2)
            (checked grid17x2x2 block0335_5_3)))
        (branch_split (p := plan0335) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 2) (by decide +kernel)
            (checked grid17x2x2 block0335_5_4)
            (checked grid17x2x2 block0335_5_5))
          (branch_split (p := plan0335) (n := 4) (j := 3) (by decide +kernel)
            (checked grid17x2x2 block0335_5_6)
            (checked grid17x2x2 block0335_5_7))))
      (branch_split (p := plan0335) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0335) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 4) (by decide +kernel)
            (checked grid17x2x2 block0335_5_8)
            (checked grid17x2x2 block0335_5_9))
          (branch_split (p := plan0335) (n := 4) (j := 5) (by decide +kernel)
            (checked grid17x2x2 block0335_5_10)
            (checked grid17x2x2 block0335_5_11)))
        (branch_split (p := plan0335) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 6) (by decide +kernel)
            (checked grid17x2x2 block0335_5_12)
            (checked grid17x2x2 block0335_5_13))
          (branch_split (p := plan0335) (n := 4) (j := 7) (by decide +kernel)
            (checked grid17x2x2 block0335_5_14)
            (checked grid17x2x2 block0335_5_15)))))
    (branch_split (p := plan0335) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0335) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0335) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 8) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 16) (by decide +kernel)
              (checked grid17x2x2 block0335_6_32)
              (checked grid17x2x2 block0335_6_33))
            (branch_split (p := plan0335) (n := 5) (j := 17) (by decide +kernel)
              (checked grid17x2x2 block0335_6_34)
              (checked grid17x2x2 block0335_6_35)))
          (branch_split (p := plan0335) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 18) (by decide +kernel)
              (checked grid17x2x2 block0335_6_36)
              (checked grid17x2x2 block0335_6_37))
            (branch_split (p := plan0335) (n := 5) (j := 19) (by decide +kernel)
              (checked grid17x2x2 block0335_6_38)
              (checked grid17x2x2 block0335_6_39))))
        (branch_split (p := plan0335) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 20) (by decide +kernel)
              (checked grid17x2x2 block0335_6_40)
              (checked grid17x2x2 block0335_6_41))
            (branch_split (p := plan0335) (n := 5) (j := 21) (by decide +kernel)
              (checked grid17x2x2 block0335_6_42)
              (checked grid17x2x2 block0335_6_43)))
          (branch_split (p := plan0335) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 22) (by decide +kernel)
              (checked grid17x2x2 block0335_6_44)
              (checked grid17x2x2 block0335_6_45))
            (branch_split (p := plan0335) (n := 5) (j := 23) (by decide +kernel)
              (checked grid17x2x2 block0335_6_46)
              (checked grid17x2x2 block0335_6_47)))))
      (branch_split (p := plan0335) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0335) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 24) (by decide +kernel)
              (checked grid17x2x2 block0335_6_48)
              (checked grid17x2x2 block0335_6_49))
            (branch_split (p := plan0335) (n := 5) (j := 25) (by decide +kernel)
              (checked grid17x2x2 block0335_6_50)
              (checked grid17x2x2 block0335_6_51)))
          (branch_split (p := plan0335) (n := 4) (j := 13) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 26) (by decide +kernel)
              (checked grid17x2x2 block0335_6_52)
              (checked grid17x2x2 block0335_6_53))
            (branch_split (p := plan0335) (n := 5) (j := 27) (by decide +kernel)
              (checked grid17x2x2 block0335_6_54)
              (checked grid17x2x2 block0335_6_55))))
        (branch_split (p := plan0335) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0335) (n := 4) (j := 14) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 28) (by decide +kernel)
              (checked grid17x2x2 block0335_6_56)
              (checked grid17x2x2 block0335_6_57))
            (branch_split (p := plan0335) (n := 5) (j := 29) (by decide +kernel)
              (checked grid17x2x2 block0335_6_58)
              (checked grid17x2x2 block0335_6_59)))
          (branch_split (p := plan0335) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0335) (n := 5) (j := 30) (by decide +kernel)
              (checked grid17x2x2 block0335_6_60)
              (checked grid17x2x2 block0335_6_61))
            (branch_split (p := plan0335) (n := 5) (j := 31) (by decide +kernel)
              (checked grid17x2x2 block0335_6_62)
              (checked grid17x2x2 block0335_6_63)))))))

theorem solved0336 : Job ⟨17,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0336) (branch_split (p := plan0336) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0336) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0336) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0336) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 0) (by decide +kernel)
            (checked grid17x2x2 block0336_5_0)
            (checked grid17x2x2 block0336_5_1))
          (branch_split (p := plan0336) (n := 4) (j := 1) (by decide +kernel)
            (checked grid17x2x2 block0336_5_2)
            (checked grid17x2x2 block0336_5_3)))
        (branch_split (p := plan0336) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 2) (by decide +kernel)
            (checked grid17x2x2 block0336_5_4)
            (checked grid17x2x2 block0336_5_5))
          (branch_split (p := plan0336) (n := 4) (j := 3) (by decide +kernel)
            (checked grid17x2x2 block0336_5_6)
            (checked grid17x2x2 block0336_5_7))))
      (branch_split (p := plan0336) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0336) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 4) (by decide +kernel)
            (checked grid17x2x2 block0336_5_8)
            (checked grid17x2x2 block0336_5_9))
          (branch_split (p := plan0336) (n := 4) (j := 5) (by decide +kernel)
            (checked grid17x2x2 block0336_5_10)
            (checked grid17x2x2 block0336_5_11)))
        (branch_split (p := plan0336) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 6) (by decide +kernel)
            (checked grid17x2x2 block0336_5_12)
            (checked grid17x2x2 block0336_5_13))
          (branch_split (p := plan0336) (n := 4) (j := 7) (by decide +kernel)
            (checked grid17x2x2 block0336_5_14)
            (checked grid17x2x2 block0336_5_15)))))
    (branch_split (p := plan0336) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0336) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0336) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 8) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 16) (by decide +kernel)
              (checked grid17x2x2 block0336_6_32)
              (checked grid17x2x2 block0336_6_33))
            (branch_split (p := plan0336) (n := 5) (j := 17) (by decide +kernel)
              (checked grid17x2x2 block0336_6_34)
              (checked grid17x2x2 block0336_6_35)))
          (branch_split (p := plan0336) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 18) (by decide +kernel)
              (checked grid17x2x2 block0336_6_36)
              (checked grid17x2x2 block0336_6_37))
            (branch_split (p := plan0336) (n := 5) (j := 19) (by decide +kernel)
              (checked grid17x2x2 block0336_6_38)
              (checked grid17x2x2 block0336_6_39))))
        (branch_split (p := plan0336) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 20) (by decide +kernel)
              (checked grid17x2x2 block0336_6_40)
              (checked grid17x2x2 block0336_6_41))
            (branch_split (p := plan0336) (n := 5) (j := 21) (by decide +kernel)
              (checked grid17x2x2 block0336_6_42)
              (checked grid17x2x2 block0336_6_43)))
          (branch_split (p := plan0336) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 22) (by decide +kernel)
              (checked grid17x2x2 block0336_6_44)
              (checked grid17x2x2 block0336_6_45))
            (branch_split (p := plan0336) (n := 5) (j := 23) (by decide +kernel)
              (checked grid17x2x2 block0336_6_46)
              (checked grid17x2x2 block0336_6_47)))))
      (branch_split (p := plan0336) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0336) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 24) (by decide +kernel)
              (checked grid17x2x2 block0336_6_48)
              (checked grid17x2x2 block0336_6_49))
            (branch_split (p := plan0336) (n := 5) (j := 25) (by decide +kernel)
              (checked grid17x2x2 block0336_6_50)
              (checked grid17x2x2 block0336_6_51)))
          (branch_split (p := plan0336) (n := 4) (j := 13) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 26) (by decide +kernel)
              (checked grid17x2x2 block0336_6_52)
              (checked grid17x2x2 block0336_6_53))
            (branch_split (p := plan0336) (n := 5) (j := 27) (by decide +kernel)
              (checked grid17x2x2 block0336_6_54)
              (checked grid17x2x2 block0336_6_55))))
        (branch_split (p := plan0336) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0336) (n := 4) (j := 14) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 28) (by decide +kernel)
              (checked grid17x2x2 block0336_6_56)
              (checked grid17x2x2 block0336_6_57))
            (branch_split (p := plan0336) (n := 5) (j := 29) (by decide +kernel)
              (checked grid17x2x2 block0336_6_58)
              (checked grid17x2x2 block0336_6_59)))
          (branch_split (p := plan0336) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0336) (n := 5) (j := 30) (by decide +kernel)
              (checked grid17x2x2 block0336_6_60)
              (checked grid17x2x2 block0336_6_61))
            (branch_split (p := plan0336) (n := 5) (j := 31) (by decide +kernel)
              (checked grid17x2x2 block0336_6_62)
              (checked grid17x2x2 block0336_6_63)))))))

theorem solved0088 : Job ⟨17,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0088) (branch_split (p := plan0088) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0088_1_0)
    (branch_split (p := plan0088) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0088_2_2)
      (checked grid17x2x2 block0088_2_3)))

theorem solved0090 : Job ⟨17,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0090) (branch_split (p := plan0090) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0090_1_0)
    (branch_split (p := plan0090) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0090) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0090) (n := 3) (j := 4) (by decide +kernel)
          (checked grid17x2x2 block0090_4_8)
          (checked grid17x2x2 block0090_4_9))
        (branch_split (p := plan0090) (n := 3) (j := 5) (by decide +kernel)
          (checked grid17x2x2 block0090_4_10)
          (checked grid17x2x2 block0090_4_11)))
      (branch_split (p := plan0090) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0090) (n := 3) (j := 6) (by decide +kernel)
          (checked grid17x2x2 block0090_4_12)
          (checked grid17x2x2 block0090_4_13))
        (branch_split (p := plan0090) (n := 3) (j := 7) (by decide +kernel)
          (checked grid17x2x2 block0090_4_14)
          (checked grid17x2x2 block0090_4_15)))))

theorem solved0332 : Job ⟨17,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan0332) (branch_split (p := plan0332) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0332_1_0)
    (branch_split (p := plan0332) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0332_2_2)
      (checked grid17x2x2 block0332_2_3)))

theorem solved0333 : Job ⟨17,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0333) (branch_split (p := plan0333) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0333_1_0)
    (branch_split (p := plan0333) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0333_2_2)
      (checked grid17x2x2 block0333_2_3)))

theorem solved0059 : Job ⟨17,2,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0059) (branch_split (p := plan0059) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0059_1_0)
    (branch_split (p := plan0059) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0059_2_2)
      (checked grid17x2x2 block0059_2_3)))

theorem solved0161 : Job ⟨17,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0161) (branch_split (p := plan0161) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0161_1_0)
    (branch_split (p := plan0161) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0161) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0161_3_4)
        (checked grid17x2x2 block0161_3_5))
      (branch_split (p := plan0161) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0161_3_6)
        (checked grid17x2x2 block0161_3_7))))

theorem solved0337 : Job ⟨17,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan0337) (branch_split (p := plan0337) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0337_1_0)
    (checked grid17x2x2 block0337_1_1))

theorem solved0338 : Job ⟨17,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0338) (branch_split (p := plan0338) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0338_1_0)
    (checked grid17x2x2 block0338_1_1))

theorem solved0033 : Job ⟨17,2,2⟩ ⟨11,2,2⟩ :=
  branch_root (p := plan0033) (branch_split (p := plan0033) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0033_1_0)
    (branch_split (p := plan0033) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0033_2_2)
      (checked grid17x2x2 block0033_2_3)))

theorem solved0284 : Job ⟨17,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan0284) (branch_split (p := plan0284) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0284_1_0)
    (branch_split (p := plan0284) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0284) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0284_3_4)
        (checked grid17x2x2 block0284_3_5))
      (branch_split (p := plan0284) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0284_3_6)
        (checked grid17x2x2 block0284_3_7))))

theorem solved0344 : Job ⟨17,2,2⟩ ⟨12,1,2⟩ :=
  branch_root (p := plan0344) (checked grid17x2x2 block0344_0_0)

theorem solved0345 : Job ⟨17,2,2⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0345) (checked grid17x2x2 block0345_0_0)

theorem solved0023 : Job ⟨17,2,2⟩ ⟨12,2,2⟩ :=
  branch_root (p := plan0023) (branch_split (p := plan0023) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0023_1_0)
    (branch_split (p := plan0023) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0023_2_2)
      (checked grid17x2x2 block0023_2_3)))

theorem solved0547 : Job ⟨17,2,2⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan0547) (branch_split (p := plan0547) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0547_1_0)
    (branch_split (p := plan0547) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0547) (n := 2) (j := 2) (by decide +kernel)
        (checked grid17x2x2 block0547_3_4)
        (checked grid17x2x2 block0547_3_5))
      (branch_split (p := plan0547) (n := 2) (j := 3) (by decide +kernel)
        (checked grid17x2x2 block0547_3_6)
        (checked grid17x2x2 block0547_3_7))))

theorem solved0348 : Job ⟨17,2,2⟩ ⟨13,1,2⟩ :=
  branch_root (p := plan0348) (checked grid17x2x2 block0348_0_0)

theorem solved0349 : Job ⟨17,2,2⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0349) (checked grid17x2x2 block0349_0_0)

theorem solved0012 : Job ⟨17,2,2⟩ ⟨13,2,2⟩ :=
  branch_root (p := plan0012) (checked grid17x2x2 block0012_0_0)

theorem solved0802 : Job ⟨17,2,2⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan0802) (branch_split (p := plan0802) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0802_1_0)
    (branch_split (p := plan0802) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0802_2_2)
      (checked grid17x2x2 block0802_2_3)))

theorem solved0357 : Job ⟨17,2,2⟩ ⟨14,1,2⟩ :=
  branch_root (p := plan0357) (checked grid17x2x2 block0357_0_0)

theorem solved0358 : Job ⟨17,2,2⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0358) (checked grid17x2x2 block0358_0_0)

theorem solved0007 : Job ⟨17,2,2⟩ ⟨14,2,2⟩ :=
  branch_root (p := plan0007) (branch_split (p := plan0007) (n := 0) (j := 0) (by decide +kernel)
    (checked grid17x2x2 block0007_1_0)
    (branch_split (p := plan0007) (n := 1) (j := 1) (by decide +kernel)
      (checked grid17x2x2 block0007_2_2)
      (checked grid17x2x2 block0007_2_3)))

theorem solved1227 : Job ⟨17,2,2⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan1227) (checked grid17x2x2 block1227_0_0)

theorem solved0361 : Job ⟨17,2,2⟩ ⟨15,1,2⟩ :=
  branch_root (p := plan0361) (checked grid17x2x2 block0361_0_0)

theorem solved0362 : Job ⟨17,2,2⟩ ⟨15,2,1⟩ :=
  branch_root (p := plan0362) (checked grid17x2x2 block0362_0_0)

theorem solved1587 : Job ⟨17,2,2⟩ ⟨16,1,1⟩ :=
  branch_root (p := plan1587) (checked grid17x2x2 block1587_0_0)

theorem solved0368 : Job ⟨17,2,2⟩ ⟨16,1,2⟩ :=
  branch_root (p := plan0368) (checked grid17x2x2 block0368_0_0)

theorem solved0369 : Job ⟨17,2,2⟩ ⟨16,2,1⟩ :=
  branch_root (p := plan0369) (checked grid17x2x2 block0369_0_0)

theorem solved2038 : Job ⟨17,2,2⟩ ⟨17,1,1⟩ :=
  branch_root (p := plan2038) (checked grid17x2x2 block2038_0_0)

theorem done17x2x2 : Done ⟨17,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨11,2,2⟩,⟨12,1,1⟩,⟨12,1,2⟩,⟨12,2,1⟩,⟨12,2,2⟩,⟨13,1,1⟩,⟨13,1,2⟩,⟨13,2,1⟩,⟨13,2,2⟩,⟨14,1,1⟩,⟨14,1,2⟩,⟨14,2,1⟩,⟨14,2,2⟩,⟨15,1,1⟩,⟨15,1,2⟩,⟨15,2,1⟩,⟨16,1,1⟩,⟨16,1,2⟩,⟨16,2,1⟩,⟨17,1,1⟩]) (by decide +kernel)
    (cons_job solved0373
    (cons_job solved0374
    (cons_job solved1584
    (cons_job solved0003
    (cons_job solved0366
    (cons_job solved0367
    (cons_job solved1215
    (cons_job solved0008
    (cons_job solved0359
    (cons_job solved0360
    (cons_job solved0800
    (cons_job solved0013
    (cons_job solved0355
    (cons_job solved0356
    (cons_job solved0543
    (cons_job solved0024
    (cons_job solved0346
    (cons_job solved0347
    (cons_job solved0282
    (cons_job solved0034
    (cons_job solved0342
    (cons_job solved0343
    (cons_job solved0158
    (cons_job solved0061
    (cons_job solved0335
    (cons_job solved0336
    (cons_job solved0088
    (cons_job solved0090
    (cons_job solved0332
    (cons_job solved0333
    (cons_job solved0059
    (cons_job solved0161
    (cons_job solved0337
    (cons_job solved0338
    (cons_job solved0033
    (cons_job solved0284
    (cons_job solved0344
    (cons_job solved0345
    (cons_job solved0023
    (cons_job solved0547
    (cons_job solved0348
    (cons_job solved0349
    (cons_job solved0012
    (cons_job solved0802
    (cons_job solved0357
    (cons_job solved0358
    (cons_job solved0007
    (cons_job solved1227
    (cons_job solved0361
    (cons_job solved0362
    (cons_job solved1587
    (cons_job solved0368
    (cons_job solved0369
    (cons_job solved2038
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
