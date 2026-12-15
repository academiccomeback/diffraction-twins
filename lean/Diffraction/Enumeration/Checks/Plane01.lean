import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0034
import Diffraction.Enumeration.Checks.Batch0035
import Diffraction.Enumeration.Checks.Batch0036
import Diffraction.Enumeration.Checks.Batch0037
import Diffraction.Enumeration.Checks.Batch0038
import Diffraction.Enumeration.Checks.Batch0039
import Diffraction.Enumeration.Checks.Batch0040
import Diffraction.Enumeration.Checks.Batch0041
import Diffraction.Enumeration.Checks.Batch0042
import Diffraction.Enumeration.Checks.Batch0043
import Diffraction.Enumeration.Checks.Batch0044
import Diffraction.Enumeration.Checks.Batch0045
import Diffraction.Enumeration.Checks.Batch0046
import Diffraction.Enumeration.Checks.Batch0047

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved1120 : Job ⟨4,12,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1120) (checked grid4x12x1 block1120_0_0)

theorem solved1121 : Job ⟨4,12,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1121) (checked grid4x12x1 block1121_0_0)

theorem solved1122 : Job ⟨4,12,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1122) (checked grid4x12x1 block1122_0_0)

theorem solved1123 : Job ⟨4,12,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1123) (checked grid4x12x1 block1123_0_0)

theorem solved1124 : Job ⟨4,12,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1124) (branch_split (p := plan1124) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x12x1 block1124_1_0)
    (checked grid4x12x1 block1124_1_1))

theorem solved1125 : Job ⟨4,12,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1125) (branch_split (p := plan1125) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x12x1 block1125_1_0)
    (branch_split (p := plan1125) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x12x1 block1125_2_2)
      (checked grid4x12x1 block1125_2_3)))

theorem solved1126 : Job ⟨4,12,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1126) (checked grid4x12x1 block1126_0_0)

theorem solved1127 : Job ⟨4,12,1⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan1127) (checked grid4x12x1 block1127_0_0)

theorem solved1128 : Job ⟨4,12,1⟩ ⟨3,10,1⟩ :=
  branch_root (p := plan1128) (checked grid4x12x1 block1128_0_0)

theorem solved1129 : Job ⟨4,12,1⟩ ⟨3,11,1⟩ :=
  branch_root (p := plan1129) (checked grid4x12x1 block1129_0_0)

theorem solved2443 : Job ⟨4,12,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2443) (checked grid4x12x1 block2443_0_0)

theorem solved2242 : Job ⟨4,12,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2242) (checked grid4x12x1 block2242_0_0)

theorem solved2054 : Job ⟨4,12,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2054) (checked grid4x12x1 block2054_0_0)

theorem solved1839 : Job ⟨4,12,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1839) (checked grid4x12x1 block1839_0_0)

theorem solved1598 : Job ⟨4,12,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1598) (checked grid4x12x1 block1598_0_0)

theorem solved1314 : Job ⟨4,12,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1314) (checked grid4x12x1 block1314_0_0)

theorem solved1097 : Job ⟨4,12,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1097) (checked grid4x12x1 block1097_0_0)

theorem solved0811 : Job ⟨4,12,1⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0811) (checked grid4x12x1 block0811_0_0)

theorem solved0601 : Job ⟨4,12,1⟩ ⟨4,9,1⟩ :=
  branch_root (p := plan0601) (checked grid4x12x1 block0601_0_0)

theorem done4x12x1 : Done ⟨4,12,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨3,9,1⟩,⟨3,10,1⟩,⟨3,11,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩,⟨4,9,1⟩]) (by decide +kernel)
    (cons_job solved1120
    (cons_job solved1121
    (cons_job solved1122
    (cons_job solved1123
    (cons_job solved1124
    (cons_job solved1125
    (cons_job solved1126
    (cons_job solved1127
    (cons_job solved1128
    (cons_job solved1129
    (cons_job solved2443
    (cons_job solved2242
    (cons_job solved2054
    (cons_job solved1839
    (cons_job solved1598
    (cons_job solved1314
    (cons_job solved1097
    (cons_job solved0811
    (cons_job solved0601
    (nil_jobs _))))))))))))))))))))

theorem solved0847 : Job ⟨5,9,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0847) (checked grid5x9x1 block0847_0_0)

theorem solved1040 : Job ⟨5,9,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1040) (checked grid5x9x1 block1040_0_0)

theorem solved1132 : Job ⟨5,9,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1132) (branch_split (p := plan1132) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x9x1 block1132_1_0)
    (checked grid5x9x1 block1132_1_1))

theorem solved1280 : Job ⟨5,9,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1280) (branch_split (p := plan1280) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1280) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x9x1 block1280_2_0)
      (checked grid5x9x1 block1280_2_1))
    (branch_split (p := plan1280) (n := 1) (j := 1) (by decide +kernel)
      (checked grid5x9x1 block1280_2_2)
      (checked grid5x9x1 block1280_2_3)))

theorem solved1363 : Job ⟨5,9,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1363) (checked grid5x9x1 block1363_0_0)

theorem solved1570 : Job ⟨5,9,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1570) (checked grid5x9x1 block1570_0_0)

theorem solved1642 : Job ⟨5,9,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1642) (checked grid5x9x1 block1642_0_0)

theorem solved1885 : Job ⟨5,9,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1885) (checked grid5x9x1 block1885_0_0)

theorem solved1643 : Job ⟨5,9,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1643) (checked grid5x9x1 block1643_0_0)

theorem solved1571 : Job ⟨5,9,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1571) (checked grid5x9x1 block1571_0_0)

theorem solved1364 : Job ⟨5,9,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1364) (checked grid5x9x1 block1364_0_0)

theorem solved1281 : Job ⟨5,9,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1281) (branch_split (p := plan1281) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x9x1 block1281_1_0)
    (checked grid5x9x1 block1281_1_1))

theorem solved1133 : Job ⟨5,9,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1133) (branch_split (p := plan1133) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x9x1 block1133_1_0)
    (checked grid5x9x1 block1133_1_1))

theorem solved1041 : Job ⟨5,9,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1041) (checked grid5x9x1 block1041_0_0)

theorem solved0848 : Job ⟨5,9,1⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0848) (checked grid5x9x1 block0848_0_0)

theorem solved2538 : Job ⟨5,9,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2538) (checked grid5x9x1 block2538_0_0)

theorem solved2339 : Job ⟨5,9,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2339) (checked grid5x9x1 block2339_0_0)

theorem solved2067 : Job ⟨5,9,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2067) (checked grid5x9x1 block2067_0_0)

theorem solved1772 : Job ⟨5,9,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1772) (checked grid5x9x1 block1772_0_0)

theorem solved1328 : Job ⟨5,9,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1328) (checked grid5x9x1 block1328_0_0)

theorem solved1014 : Job ⟨5,9,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan1014) (checked grid5x9x1 block1014_0_0)

theorem done5x9x1 : Done ⟨5,9,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩]) (by decide +kernel)
    (cons_job solved0847
    (cons_job solved1040
    (cons_job solved1132
    (cons_job solved1280
    (cons_job solved1363
    (cons_job solved1570
    (cons_job solved1642
    (cons_job solved1885
    (cons_job solved1643
    (cons_job solved1571
    (cons_job solved1364
    (cons_job solved1281
    (cons_job solved1133
    (cons_job solved1041
    (cons_job solved0848
    (cons_job solved2538
    (cons_job solved2339
    (cons_job solved2067
    (cons_job solved1772
    (cons_job solved1328
    (cons_job solved1014
    (nil_jobs _))))))))))))))))))))))

theorem solved0458 : Job ⟨6,8,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0458) (branch_split (p := plan0458) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x8x1 block0458_1_0)
    (checked grid6x8x1 block0458_1_1))

theorem solved0624 : Job ⟨6,8,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0624) (branch_split (p := plan0624) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0624) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0624) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0624) (n := 3) (j := 0) (by decide +kernel)
          (checked grid6x8x1 block0624_4_0)
          (checked grid6x8x1 block0624_4_1))
        (checked grid6x8x1 block0624_3_1))
      (branch_split (p := plan0624) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block0624_3_2)
        (checked grid6x8x1 block0624_3_3)))
    (branch_split (p := plan0624) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0624) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0624) (n := 3) (j := 4) (by decide +kernel)
          (checked grid6x8x1 block0624_4_8)
          (checked grid6x8x1 block0624_4_9))
        (checked grid6x8x1 block0624_3_5))
      (branch_split (p := plan0624) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block0624_3_6)
        (checked grid6x8x1 block0624_3_7))))

theorem solved0857 : Job ⟨6,8,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0857) (branch_split (p := plan0857) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0857) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0857) (n := 2) (j := 0) (by decide +kernel)
        (checked grid6x8x1 block0857_3_0)
        (checked grid6x8x1 block0857_3_1))
      (branch_split (p := plan0857) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0857) (n := 3) (j := 2) (by decide +kernel)
          (checked grid6x8x1 block0857_4_4)
          (checked grid6x8x1 block0857_4_5))
        (branch_split (p := plan0857) (n := 3) (j := 3) (by decide +kernel)
          (checked grid6x8x1 block0857_4_6)
          (checked grid6x8x1 block0857_4_7))))
    (branch_split (p := plan0857) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0857) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0857) (n := 3) (j := 4) (by decide +kernel)
          (checked grid6x8x1 block0857_4_8)
          (checked grid6x8x1 block0857_4_9))
        (branch_split (p := plan0857) (n := 3) (j := 5) (by decide +kernel)
          (checked grid6x8x1 block0857_4_10)
          (checked grid6x8x1 block0857_4_11)))
      (branch_split (p := plan0857) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block0857_3_6)
        (branch_split (p := plan0857) (n := 3) (j := 7) (by decide +kernel)
          (checked grid6x8x1 block0857_4_14)
          (checked grid6x8x1 block0857_4_15)))))

theorem solved1140 : Job ⟨6,8,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1140) (branch_split (p := plan1140) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1140) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1140) (n := 2) (j := 0) (by decide +kernel)
        (checked grid6x8x1 block1140_3_0)
        (checked grid6x8x1 block1140_3_1))
      (branch_split (p := plan1140) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block1140_3_2)
        (branch_split (p := plan1140) (n := 3) (j := 3) (by decide +kernel)
          (checked grid6x8x1 block1140_4_6)
          (checked grid6x8x1 block1140_4_7))))
    (branch_split (p := plan1140) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1140) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1140) (n := 3) (j := 4) (by decide +kernel)
          (checked grid6x8x1 block1140_4_8)
          (checked grid6x8x1 block1140_4_9))
        (branch_split (p := plan1140) (n := 3) (j := 5) (by decide +kernel)
          (checked grid6x8x1 block1140_4_10)
          (checked grid6x8x1 block1140_4_11)))
      (branch_split (p := plan1140) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block1140_3_6)
        (branch_split (p := plan1140) (n := 3) (j := 7) (by decide +kernel)
          (checked grid6x8x1 block1140_4_14)
          (checked grid6x8x1 block1140_4_15)))))

theorem solved1379 : Job ⟨6,8,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1379) (branch_split (p := plan1379) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x8x1 block1379_1_0)
    (checked grid6x8x1 block1379_1_1))

theorem solved1648 : Job ⟨6,8,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1648) (checked grid6x8x1 block1648_0_0)

theorem solved2030 : Job ⟨6,8,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan2030) (checked grid6x8x1 block2030_0_0)

theorem solved1115 : Job ⟨6,8,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1115) (checked grid6x8x1 block1115_0_0)

theorem solved1046 : Job ⟨6,8,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1046) (checked grid6x8x1 block1046_0_0)

theorem solved1047 : Job ⟨6,8,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1047) (branch_split (p := plan1047) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1047) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block1047_2_0)
      (checked grid6x8x1 block1047_2_1))
    (branch_split (p := plan1047) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x8x1 block1047_2_2)
      (checked grid6x8x1 block1047_2_3)))

theorem solved1048 : Job ⟨6,8,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1048) (branch_split (p := plan1048) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1048) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1048) (n := 2) (j := 0) (by decide +kernel)
        (checked grid6x8x1 block1048_3_0)
        (checked grid6x8x1 block1048_3_1))
      (branch_split (p := plan1048) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block1048_3_2)
        (checked grid6x8x1 block1048_3_3)))
    (branch_split (p := plan1048) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1048) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x8x1 block1048_3_4)
        (checked grid6x8x1 block1048_3_5))
      (branch_split (p := plan1048) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block1048_3_6)
        (checked grid6x8x1 block1048_3_7))))

theorem solved1049 : Job ⟨6,8,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1049) (branch_split (p := plan1049) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1049) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block1049_2_0)
      (branch_split (p := plan1049) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block1049_3_2)
        (branch_split (p := plan1049) (n := 3) (j := 3) (by decide +kernel)
          (checked grid6x8x1 block1049_4_6)
          (checked grid6x8x1 block1049_4_7))))
    (branch_split (p := plan1049) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1049) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1049) (n := 3) (j := 4) (by decide +kernel)
          (checked grid6x8x1 block1049_4_8)
          (checked grid6x8x1 block1049_4_9))
        (branch_split (p := plan1049) (n := 3) (j := 5) (by decide +kernel)
          (checked grid6x8x1 block1049_4_10)
          (checked grid6x8x1 block1049_4_11)))
      (branch_split (p := plan1049) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block1049_3_6)
        (branch_split (p := plan1049) (n := 3) (j := 7) (by decide +kernel)
          (checked grid6x8x1 block1049_4_14)
          (checked grid6x8x1 block1049_4_15)))))

theorem solved1050 : Job ⟨6,8,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1050) (branch_split (p := plan1050) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1050) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block1050_2_0)
      (checked grid6x8x1 block1050_2_1))
    (branch_split (p := plan1050) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x8x1 block1050_2_2)
      (checked grid6x8x1 block1050_2_3)))

theorem solved1051 : Job ⟨6,8,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1051) (checked grid6x8x1 block1051_0_0)

theorem solved2034 : Job ⟨6,8,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2034) (checked grid6x8x1 block2034_0_0)

theorem solved1649 : Job ⟨6,8,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1649) (checked grid6x8x1 block1649_0_0)

theorem solved1380 : Job ⟨6,8,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1380) (checked grid6x8x1 block1380_0_0)

theorem solved1141 : Job ⟨6,8,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1141) (branch_split (p := plan1141) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1141) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block1141_2_0)
      (branch_split (p := plan1141) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block1141_3_2)
        (checked grid6x8x1 block1141_3_3)))
    (branch_split (p := plan1141) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1141) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x8x1 block1141_3_4)
        (checked grid6x8x1 block1141_3_5))
      (checked grid6x8x1 block1141_2_3)))

theorem solved0858 : Job ⟨6,8,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan0858) (branch_split (p := plan0858) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0858) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block0858_2_0)
      (branch_split (p := plan0858) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block0858_3_2)
        (checked grid6x8x1 block0858_3_3)))
    (branch_split (p := plan0858) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0858) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x8x1 block0858_3_4)
        (checked grid6x8x1 block0858_3_5))
      (branch_split (p := plan0858) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block0858_3_6)
        (checked grid6x8x1 block0858_3_7))))

theorem solved0625 : Job ⟨6,8,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan0625) (branch_split (p := plan0625) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0625) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x8x1 block0625_2_0)
      (branch_split (p := plan0625) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x8x1 block0625_3_2)
        (branch_split (p := plan0625) (n := 3) (j := 3) (by decide +kernel)
          (checked grid6x8x1 block0625_4_6)
          (checked grid6x8x1 block0625_4_7))))
    (branch_split (p := plan0625) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0625) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x8x1 block0625_3_4)
        (branch_split (p := plan0625) (n := 3) (j := 5) (by decide +kernel)
          (checked grid6x8x1 block0625_4_10)
          (checked grid6x8x1 block0625_4_11)))
      (branch_split (p := plan0625) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x8x1 block0625_3_6)
        (branch_split (p := plan0625) (n := 3) (j := 7) (by decide +kernel)
          (checked grid6x8x1 block0625_4_14)
          (checked grid6x8x1 block0625_4_15)))))

theorem solved0459 : Job ⟨6,8,1⟩ ⟨5,7,1⟩ :=
  branch_root (p := plan0459) (branch_split (p := plan0459) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x8x1 block0459_1_0)
    (branch_split (p := plan0459) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x8x1 block0459_2_2)
      (checked grid6x8x1 block0459_2_3)))

theorem solved2533 : Job ⟨6,8,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2533) (checked grid6x8x1 block2533_0_0)

theorem solved2264 : Job ⟨6,8,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2264) (checked grid6x8x1 block2264_0_0)

theorem solved1873 : Job ⟨6,8,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1873) (checked grid6x8x1 block1873_0_0)

theorem solved1333 : Job ⟨6,8,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1333) (checked grid6x8x1 block1333_0_0)

theorem solved0824 : Job ⟨6,8,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0824) (checked grid6x8x1 block0824_0_0)

theorem done6x8x1 : Done ⟨6,8,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨5,7,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩]) (by decide +kernel)
    (cons_job solved0458
    (cons_job solved0624
    (cons_job solved0857
    (cons_job solved1140
    (cons_job solved1379
    (cons_job solved1648
    (cons_job solved2030
    (cons_job solved1115
    (cons_job solved1046
    (cons_job solved1047
    (cons_job solved1048
    (cons_job solved1049
    (cons_job solved1050
    (cons_job solved1051
    (cons_job solved2034
    (cons_job solved1649
    (cons_job solved1380
    (cons_job solved1141
    (cons_job solved0858
    (cons_job solved0625
    (cons_job solved0459
    (cons_job solved2533
    (cons_job solved2264
    (cons_job solved1873
    (cons_job solved1333
    (cons_job solved0824
    (nil_jobs _)))))))))))))))))))))))))))

theorem solved0304 : Job ⟨8,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0304) (branch_split (p := plan0304) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0304) (n := 1) (j := 0) (by decide +kernel)
      (checked grid8x6x1 block0304_2_0)
      (checked grid8x6x1 block0304_2_1))
    (branch_split (p := plan0304) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x6x1 block0304_2_2)
      (checked grid8x6x1 block0304_2_3)))

theorem solved0637 : Job ⟨8,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0637) (checked grid8x6x1 block0637_0_0)

theorem solved1152 : Job ⟨8,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1152) (checked grid8x6x1 block1152_0_0)

theorem solved1658 : Job ⟨8,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1658) (checked grid8x6x1 block1658_0_0)

theorem solved2211 : Job ⟨8,6,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2211) (checked grid8x6x1 block2211_0_0)

theorem solved0452 : Job ⟨8,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0452) (checked grid8x6x1 block0452_0_0)

theorem solved0575 : Job ⟨8,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0575) (branch_split (p := plan0575) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0575) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0575) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x6x1 block0575_3_0)
        (checked grid8x6x1 block0575_3_1))
      (branch_split (p := plan0575) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x6x1 block0575_3_2)
        (checked grid8x6x1 block0575_3_3)))
    (branch_split (p := plan0575) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0575) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x6x1 block0575_3_4)
        (checked grid8x6x1 block0575_3_5))
      (branch_split (p := plan0575) (n := 2) (j := 3) (by decide +kernel)
        (checked grid8x6x1 block0575_3_6)
        (checked grid8x6x1 block0575_3_7))))

theorem solved0782 : Job ⟨8,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0782) (branch_split (p := plan0782) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0782) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0782) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x6x1 block0782_3_0)
        (checked grid8x6x1 block0782_3_1))
      (branch_split (p := plan0782) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x6x1 block0782_3_2)
        (checked grid8x6x1 block0782_3_3)))
    (branch_split (p := plan0782) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0782) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x6x1 block0782_3_4)
        (checked grid8x6x1 block0782_3_5))
      (branch_split (p := plan0782) (n := 2) (j := 3) (by decide +kernel)
        (checked grid8x6x1 block0782_3_6)
        (checked grid8x6x1 block0782_3_7))))

theorem solved1054 : Job ⟨8,6,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1054) (branch_split (p := plan1054) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1054) (n := 1) (j := 0) (by decide +kernel)
      (checked grid8x6x1 block1054_2_0)
      (checked grid8x6x1 block1054_2_1))
    (branch_split (p := plan1054) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x6x1 block1054_2_2)
      (checked grid8x6x1 block1054_2_3)))

theorem solved1288 : Job ⟨8,6,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1288) (checked grid8x6x1 block1288_0_0)

theorem solved1616 : Job ⟨8,6,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1616) (checked grid8x6x1 block1616_0_0)

theorem solved1030 : Job ⟨8,6,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1030) (checked grid8x6x1 block1030_0_0)

theorem solved0871 : Job ⟨8,6,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0871) (branch_split (p := plan0871) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0871) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0871) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x6x1 block0871_3_0)
        (checked grid8x6x1 block0871_3_1))
      (branch_split (p := plan0871) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x6x1 block0871_3_2)
        (branch_split (p := plan0871) (n := 3) (j := 3) (by decide +kernel)
          (checked grid8x6x1 block0871_4_6)
          (checked grid8x6x1 block0871_4_7))))
    (branch_split (p := plan0871) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0871) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x6x1 block0871_3_4)
        (branch_split (p := plan0871) (n := 3) (j := 5) (by decide +kernel)
          (checked grid8x6x1 block0871_4_10)
          (checked grid8x6x1 block0871_4_11)))
      (branch_split (p := plan0871) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0871) (n := 3) (j := 6) (by decide +kernel)
          (checked grid8x6x1 block0871_4_12)
          (checked grid8x6x1 block0871_4_13))
        (branch_split (p := plan0871) (n := 3) (j := 7) (by decide +kernel)
          (checked grid8x6x1 block0871_4_14)
          (checked grid8x6x1 block0871_4_15)))))

theorem solved0872 : Job ⟨8,6,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0872) (branch_split (p := plan0872) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0872) (n := 1) (j := 0) (by decide +kernel)
      (checked grid8x6x1 block0872_2_0)
      (branch_split (p := plan0872) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x6x1 block0872_3_2)
        (checked grid8x6x1 block0872_3_3)))
    (branch_split (p := plan0872) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0872) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x6x1 block0872_3_4)
        (checked grid8x6x1 block0872_3_5))
      (branch_split (p := plan0872) (n := 2) (j := 3) (by decide +kernel)
        (checked grid8x6x1 block0872_3_6)
        (branch_split (p := plan0872) (n := 3) (j := 7) (by decide +kernel)
          (checked grid8x6x1 block0872_4_14)
          (checked grid8x6x1 block0872_4_15)))))

theorem solved0873 : Job ⟨8,6,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan0873) (branch_split (p := plan0873) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0873) (n := 1) (j := 0) (by decide +kernel)
      (checked grid8x6x1 block0873_2_0)
      (checked grid8x6x1 block0873_2_1))
    (branch_split (p := plan0873) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x6x1 block0873_2_2)
      (checked grid8x6x1 block0873_2_3)))

theorem solved0874 : Job ⟨8,6,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan0874) (checked grid8x6x1 block0874_0_0)

theorem solved1020 : Job ⟨8,6,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan1020) (checked grid8x6x1 block1020_0_0)

theorem solved1624 : Job ⟨8,6,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1624) (checked grid8x6x1 block1624_0_0)

theorem solved1289 : Job ⟨8,6,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1289) (checked grid8x6x1 block1289_0_0)

theorem solved1055 : Job ⟨8,6,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1055) (checked grid8x6x1 block1055_0_0)

theorem solved0783 : Job ⟨8,6,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0783) (checked grid8x6x1 block0783_0_0)

theorem solved0576 : Job ⟨8,6,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0576) (branch_split (p := plan0576) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x6x1 block0576_1_0)
    (checked grid8x6x1 block0576_1_1))

theorem solved2224 : Job ⟨8,6,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2224) (checked grid8x6x1 block2224_0_0)

theorem solved1659 : Job ⟨8,6,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1659) (checked grid8x6x1 block1659_0_0)

theorem solved1153 : Job ⟨8,6,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1153) (checked grid8x6x1 block1153_0_0)

theorem solved0638 : Job ⟨8,6,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0638) (checked grid8x6x1 block0638_0_0)

theorem solved0305 : Job ⟨8,6,1⟩ ⟨7,5,1⟩ :=
  branch_root (p := plan0305) (checked grid8x6x1 block0305_0_0)

theorem solved2530 : Job ⟨8,6,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2530) (checked grid8x6x1 block2530_0_0)

theorem solved2091 : Job ⟨8,6,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2091) (checked grid8x6x1 block2091_0_0)

theorem solved1343 : Job ⟨8,6,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1343) (checked grid8x6x1 block1343_0_0)

theorem done8x6x1 : Done ⟨8,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨7,5,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩]) (by decide +kernel)
    (cons_job solved0304
    (cons_job solved0637
    (cons_job solved1152
    (cons_job solved1658
    (cons_job solved2211
    (cons_job solved0452
    (cons_job solved0575
    (cons_job solved0782
    (cons_job solved1054
    (cons_job solved1288
    (cons_job solved1616
    (cons_job solved1030
    (cons_job solved0871
    (cons_job solved0872
    (cons_job solved0873
    (cons_job solved0874
    (cons_job solved1020
    (cons_job solved1624
    (cons_job solved1289
    (cons_job solved1055
    (cons_job solved0783
    (cons_job solved0576
    (cons_job solved2224
    (cons_job solved1659
    (cons_job solved1153
    (cons_job solved0638
    (cons_job solved0305
    (cons_job solved2530
    (cons_job solved2091
    (cons_job solved1343
    (nil_jobs _)))))))))))))))))))))))))))))))

theorem solved0467 : Job ⟨9,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0467) (checked grid9x5x1 block0467_0_0)

theorem solved1056 : Job ⟨9,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1056) (checked grid9x5x1 block1056_0_0)

theorem solved1662 : Job ⟨9,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1662) (checked grid9x5x1 block1662_0_0)

theorem solved2262 : Job ⟨9,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2262) (checked grid9x5x1 block2262_0_0)

theorem solved0450 : Job ⟨9,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0450) (checked grid9x5x1 block0450_0_0)

theorem solved0639 : Job ⟨9,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0639) (checked grid9x5x1 block0639_0_0)

theorem solved1057 : Job ⟨9,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1057) (checked grid9x5x1 block1057_0_0)

theorem solved1396 : Job ⟨9,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1396) (checked grid9x5x1 block1396_0_0)

theorem solved1868 : Job ⟨9,5,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1868) (checked grid9x5x1 block1868_0_0)

theorem solved0828 : Job ⟨9,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0828) (checked grid9x5x1 block0828_0_0)

theorem solved0875 : Job ⟨9,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0875) (branch_split (p := plan0875) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x5x1 block0875_1_0)
    (branch_split (p := plan0875) (n := 1) (j := 1) (by decide +kernel)
      (checked grid9x5x1 block0875_2_2)
      (checked grid9x5x1 block0875_2_3)))

theorem solved1058 : Job ⟨9,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1058) (checked grid9x5x1 block1058_0_0)

theorem solved1154 : Job ⟨9,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1154) (checked grid9x5x1 block1154_0_0)

theorem solved1329 : Job ⟨9,5,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1329) (checked grid9x5x1 block1329_0_0)

theorem solved1334 : Job ⟨9,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1334) (checked grid9x5x1 block1334_0_0)

theorem solved1155 : Job ⟨9,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1155) (checked grid9x5x1 block1155_0_0)

theorem solved1059 : Job ⟨9,5,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1059) (checked grid9x5x1 block1059_0_0)

theorem solved0876 : Job ⟨9,5,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0876) (checked grid9x5x1 block0876_0_0)

theorem solved0820 : Job ⟨9,5,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0820) (checked grid9x5x1 block0820_0_0)

theorem solved1877 : Job ⟨9,5,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1877) (checked grid9x5x1 block1877_0_0)

theorem solved1397 : Job ⟨9,5,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1397) (checked grid9x5x1 block1397_0_0)

theorem solved1060 : Job ⟨9,5,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1060) (checked grid9x5x1 block1060_0_0)

theorem solved0640 : Job ⟨9,5,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0640) (checked grid9x5x1 block0640_0_0)

theorem solved2268 : Job ⟨9,5,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2268) (checked grid9x5x1 block2268_0_0)

theorem solved1663 : Job ⟨9,5,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1663) (checked grid9x5x1 block1663_0_0)

theorem solved1061 : Job ⟨9,5,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1061) (checked grid9x5x1 block1061_0_0)

theorem solved0468 : Job ⟨9,5,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0468) (checked grid9x5x1 block0468_0_0)

theorem solved2534 : Job ⟨9,5,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2534) (checked grid9x5x1 block2534_0_0)

theorem solved2036 : Job ⟨9,5,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan2036) (checked grid9x5x1 block2036_0_0)

theorem done9x5x1 : Done ⟨9,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨9,1,1⟩,⟨9,2,1⟩]) (by decide +kernel)
    (cons_job solved0467
    (cons_job solved1056
    (cons_job solved1662
    (cons_job solved2262
    (cons_job solved0450
    (cons_job solved0639
    (cons_job solved1057
    (cons_job solved1396
    (cons_job solved1868
    (cons_job solved0828
    (cons_job solved0875
    (cons_job solved1058
    (cons_job solved1154
    (cons_job solved1329
    (cons_job solved1334
    (cons_job solved1155
    (cons_job solved1059
    (cons_job solved0876
    (cons_job solved0820
    (cons_job solved1877
    (cons_job solved1397
    (cons_job solved1060
    (cons_job solved0640
    (cons_job solved2268
    (cons_job solved1663
    (cons_job solved1061
    (cons_job solved0468
    (cons_job solved2534
    (cons_job solved2036
    (nil_jobs _))))))))))))))))))))))))))))))

theorem solved0312 : Job ⟨12,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0312) (checked grid12x4x1 block0312_0_0)

theorem solved1164 : Job ⟨12,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1164) (checked grid12x4x1 block1164_0_0)

theorem solved2148 : Job ⟨12,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2148) (checked grid12x4x1 block2148_0_0)

theorem solved0138 : Job ⟨12,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0138) (checked grid12x4x1 block0138_0_0)

theorem solved0422 : Job ⟨12,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0422) (checked grid12x4x1 block0422_0_0)

theorem solved1068 : Job ⟨12,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1068) (checked grid12x4x1 block1068_0_0)

theorem solved1845 : Job ⟨12,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1845) (checked grid12x4x1 block1845_0_0)

theorem solved0275 : Job ⟨12,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0275) (checked grid12x4x1 block0275_0_0)

theorem solved0475 : Job ⟨12,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0475) (checked grid12x4x1 block0475_0_0)

theorem solved0885 : Job ⟨12,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0885) (checked grid12x4x1 block0885_0_0)

theorem solved1513 : Job ⟨12,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1513) (checked grid12x4x1 block1513_0_0)

theorem solved0449 : Job ⟨12,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0449) (checked grid12x4x1 block0449_0_0)

theorem solved0581 : Job ⟨12,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0581) (checked grid12x4x1 block0581_0_0)

theorem solved0788 : Job ⟨12,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0788) (checked grid12x4x1 block0788_0_0)

theorem solved1101 : Job ⟨12,4,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1101) (checked grid12x4x1 block1101_0_0)

theorem solved0763 : Job ⟨12,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0763) (checked grid12x4x1 block0763_0_0)

theorem solved0658 : Job ⟨12,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0658) (checked grid12x4x1 block0658_0_0)

theorem solved0659 : Job ⟨12,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0659) (checked grid12x4x1 block0659_0_0)

theorem solved0757 : Job ⟨12,4,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0757) (checked grid12x4x1 block0757_0_0)

theorem solved1107 : Job ⟨12,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1107) (checked grid12x4x1 block1107_0_0)

theorem solved0789 : Job ⟨12,4,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0789) (checked grid12x4x1 block0789_0_0)

theorem solved0582 : Job ⟨12,4,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0582) (checked grid12x4x1 block0582_0_0)

theorem solved0445 : Job ⟨12,4,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0445) (checked grid12x4x1 block0445_0_0)

theorem solved1533 : Job ⟨12,4,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1533) (checked grid12x4x1 block1533_0_0)

theorem solved0886 : Job ⟨12,4,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0886) (checked grid12x4x1 block0886_0_0)

theorem solved0476 : Job ⟨12,4,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0476) (checked grid12x4x1 block0476_0_0)

theorem solved0270 : Job ⟨12,4,1⟩ ⟨9,4,1⟩ :=
  branch_root (p := plan0270) (checked grid12x4x1 block0270_0_0)

theorem solved1855 : Job ⟨12,4,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1855) (checked grid12x4x1 block1855_0_0)

theorem solved1069 : Job ⟨12,4,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1069) (checked grid12x4x1 block1069_0_0)

theorem solved0423 : Job ⟨12,4,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0423) (checked grid12x4x1 block0423_0_0)

theorem solved2171 : Job ⟨12,4,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2171) (checked grid12x4x1 block2171_0_0)

theorem solved1165 : Job ⟨12,4,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1165) (checked grid12x4x1 block1165_0_0)

theorem solved0313 : Job ⟨12,4,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0313) (checked grid12x4x1 block0313_0_0)

theorem solved2440 : Job ⟨12,4,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan2440) (checked grid12x4x1 block2440_0_0)

theorem done12x4x1 : Done ⟨12,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨9,4,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩]) (by decide +kernel)
    (cons_job solved0312
    (cons_job solved1164
    (cons_job solved2148
    (cons_job solved0138
    (cons_job solved0422
    (cons_job solved1068
    (cons_job solved1845
    (cons_job solved0275
    (cons_job solved0475
    (cons_job solved0885
    (cons_job solved1513
    (cons_job solved0449
    (cons_job solved0581
    (cons_job solved0788
    (cons_job solved1101
    (cons_job solved0763
    (cons_job solved0658
    (cons_job solved0659
    (cons_job solved0757
    (cons_job solved1107
    (cons_job solved0789
    (cons_job solved0582
    (cons_job solved0445
    (cons_job solved1533
    (cons_job solved0886
    (cons_job solved0476
    (cons_job solved0270
    (cons_job solved1855
    (cons_job solved1069
    (cons_job solved0423
    (cons_job solved2171
    (cons_job solved1165
    (cons_job solved0313
    (cons_job solved2440
    (nil_jobs _)))))))))))))))))))))))))))))))))))

theorem solved0662 : Job ⟨15,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0662) (checked grid15x3x1 block0662_0_0)

theorem solved2047 : Job ⟨15,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2047) (checked grid15x3x1 block2047_0_0)

theorem solved0135 : Job ⟨15,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0135) (checked grid15x3x1 block0135_0_0)

theorem solved0663 : Job ⟨15,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0663) (checked grid15x3x1 block0663_0_0)

theorem solved1824 : Job ⟨15,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1824) (checked grid15x3x1 block1824_0_0)

theorem solved0173 : Job ⟨15,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0173) (checked grid15x3x1 block0173_0_0)

theorem solved0664 : Job ⟨15,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0664) (checked grid15x3x1 block0664_0_0)

theorem solved1591 : Job ⟨15,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1591) (checked grid15x3x1 block1591_0_0)

theorem solved0288 : Job ⟨15,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0288) (checked grid15x3x1 block0288_0_0)

theorem solved0665 : Job ⟨15,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0665) (checked grid15x3x1 block0665_0_0)

theorem solved1306 : Job ⟨15,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1306) (checked grid15x3x1 block1306_0_0)

theorem solved0443 : Job ⟨15,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0443) (checked grid15x3x1 block0443_0_0)

theorem solved0666 : Job ⟨15,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0666) (checked grid15x3x1 block0666_0_0)

theorem solved1090 : Job ⟨15,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1090) (checked grid15x3x1 block1090_0_0)

theorem solved0595 : Job ⟨15,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0595) (checked grid15x3x1 block0595_0_0)

theorem solved0667 : Job ⟨15,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0667) (checked grid15x3x1 block0667_0_0)

theorem solved0805 : Job ⟨15,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0805) (checked grid15x3x1 block0805_0_0)

theorem solved0808 : Job ⟨15,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0808) (checked grid15x3x1 block0808_0_0)

theorem solved0668 : Job ⟨15,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0668) (checked grid15x3x1 block0668_0_0)

theorem solved0593 : Job ⟨15,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0593) (checked grid15x3x1 block0593_0_0)

theorem solved1093 : Job ⟨15,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1093) (checked grid15x3x1 block1093_0_0)

theorem solved0669 : Job ⟨15,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0669) (checked grid15x3x1 block0669_0_0)

theorem solved0439 : Job ⟨15,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0439) (checked grid15x3x1 block0439_0_0)

theorem solved1310 : Job ⟨15,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan1310) (checked grid15x3x1 block1310_0_0)

theorem solved0670 : Job ⟨15,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0670) (checked grid15x3x1 block0670_0_0)

theorem solved0286 : Job ⟨15,3,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0286) (checked grid15x3x1 block0286_0_0)

theorem solved1593 : Job ⟨15,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan1593) (checked grid15x3x1 block1593_0_0)

theorem solved0671 : Job ⟨15,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0671) (checked grid15x3x1 block0671_0_0)

theorem solved0171 : Job ⟨15,3,1⟩ ⟨12,3,1⟩ :=
  branch_root (p := plan0171) (checked grid15x3x1 block0171_0_0)

theorem solved1832 : Job ⟨15,3,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan1832) (checked grid15x3x1 block1832_0_0)

theorem solved0672 : Job ⟨15,3,1⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0672) (checked grid15x3x1 block0672_0_0)

theorem solved2048 : Job ⟨15,3,1⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan2048) (checked grid15x3x1 block2048_0_0)

theorem solved0673 : Job ⟨15,3,1⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0673) (checked grid15x3x1 block0673_0_0)

theorem done15x3x1 : Done ⟨15,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨12,3,1⟩,⟨13,1,1⟩,⟨13,2,1⟩,⟨14,1,1⟩,⟨14,2,1⟩]) (by decide +kernel)
    (cons_job solved0662
    (cons_job solved2047
    (cons_job solved0135
    (cons_job solved0663
    (cons_job solved1824
    (cons_job solved0173
    (cons_job solved0664
    (cons_job solved1591
    (cons_job solved0288
    (cons_job solved0665
    (cons_job solved1306
    (cons_job solved0443
    (cons_job solved0666
    (cons_job solved1090
    (cons_job solved0595
    (cons_job solved0667
    (cons_job solved0805
    (cons_job solved0808
    (cons_job solved0668
    (cons_job solved0593
    (cons_job solved1093
    (cons_job solved0669
    (cons_job solved0439
    (cons_job solved1310
    (cons_job solved0670
    (cons_job solved0286
    (cons_job solved1593
    (cons_job solved0671
    (cons_job solved0171
    (cons_job solved1832
    (cons_job solved0672
    (cons_job solved2048
    (cons_job solved0673
    (nil_jobs _))))))))))))))))))))))))))))))))))

theorem solved0479 : Job ⟨16,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0479) (checked grid16x3x1 block0479_0_0)

theorem solved1933 : Job ⟨16,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1933) (checked grid16x3x1 block1933_0_0)

theorem solved0084 : Job ⟨16,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0084) (checked grid16x3x1 block0084_0_0)

theorem solved0480 : Job ⟨16,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0480) (checked grid16x3x1 block0480_0_0)

theorem solved1689 : Job ⟨16,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1689) (checked grid16x3x1 block1689_0_0)

theorem solved0117 : Job ⟨16,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0117) (checked grid16x3x1 block0117_0_0)

theorem solved0481 : Job ⟨16,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0481) (checked grid16x3x1 block0481_0_0)

theorem solved1460 : Job ⟨16,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1460) (checked grid16x3x1 block1460_0_0)

theorem solved0162 : Job ⟨16,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0162) (checked grid16x3x1 block0162_0_0)

theorem solved0482 : Job ⟨16,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0482) (checked grid16x3x1 block0482_0_0)

theorem solved1226 : Job ⟨16,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1226) (checked grid16x3x1 block1226_0_0)

theorem solved0265 : Job ⟨16,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0265) (checked grid16x3x1 block0265_0_0)

theorem solved0483 : Job ⟨16,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0483) (checked grid16x3x1 block0483_0_0)

theorem solved0968 : Job ⟨16,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0968) (checked grid16x3x1 block0968_0_0)

theorem solved0382 : Job ⟨16,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0382) (checked grid16x3x1 block0382_0_0)

theorem solved0484 : Job ⟨16,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0484) (checked grid16x3x1 block0484_0_0)

theorem solved0737 : Job ⟨16,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0737) (checked grid16x3x1 block0737_0_0)

theorem solved0551 : Job ⟨16,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0551) (checked grid16x3x1 block0551_0_0)

theorem solved0485 : Job ⟨16,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0485) (checked grid16x3x1 block0485_0_0)

theorem solved0546 : Job ⟨16,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0546) (checked grid16x3x1 block0546_0_0)

theorem solved0742 : Job ⟨16,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0742) (checked grid16x3x1 block0742_0_0)

theorem solved0486 : Job ⟨16,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0486) (checked grid16x3x1 block0486_0_0)

theorem solved0378 : Job ⟨16,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0378) (checked grid16x3x1 block0378_0_0)

theorem solved0980 : Job ⟨16,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0980) (checked grid16x3x1 block0980_0_0)

theorem solved0487 : Job ⟨16,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0487) (checked grid16x3x1 block0487_0_0)

theorem solved0261 : Job ⟨16,3,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0261) (checked grid16x3x1 block0261_0_0)

theorem solved1239 : Job ⟨16,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan1239) (checked grid16x3x1 block1239_0_0)

theorem solved0488 : Job ⟨16,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0488) (checked grid16x3x1 block0488_0_0)

theorem solved0160 : Job ⟨16,3,1⟩ ⟨12,3,1⟩ :=
  branch_root (p := plan0160) (checked grid16x3x1 block0160_0_0)

theorem solved1480 : Job ⟨16,3,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan1480) (checked grid16x3x1 block1480_0_0)

theorem solved0489 : Job ⟨16,3,1⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0489) (checked grid16x3x1 block0489_0_0)

theorem solved0112 : Job ⟨16,3,1⟩ ⟨13,3,1⟩ :=
  branch_root (p := plan0112) (checked grid16x3x1 block0112_0_0)

theorem solved1706 : Job ⟨16,3,1⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan1706) (checked grid16x3x1 block1706_0_0)

theorem solved0490 : Job ⟨16,3,1⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0490) (checked grid16x3x1 block0490_0_0)

theorem solved1941 : Job ⟨16,3,1⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan1941) (checked grid16x3x1 block1941_0_0)

theorem solved0491 : Job ⟨16,3,1⟩ ⟨15,2,1⟩ :=
  branch_root (p := plan0491) (checked grid16x3x1 block0491_0_0)

theorem done16x3x1 : Done ⟨16,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨12,3,1⟩,⟨13,1,1⟩,⟨13,2,1⟩,⟨13,3,1⟩,⟨14,1,1⟩,⟨14,2,1⟩,⟨15,1,1⟩,⟨15,2,1⟩]) (by decide +kernel)
    (cons_job solved0479
    (cons_job solved1933
    (cons_job solved0084
    (cons_job solved0480
    (cons_job solved1689
    (cons_job solved0117
    (cons_job solved0481
    (cons_job solved1460
    (cons_job solved0162
    (cons_job solved0482
    (cons_job solved1226
    (cons_job solved0265
    (cons_job solved0483
    (cons_job solved0968
    (cons_job solved0382
    (cons_job solved0484
    (cons_job solved0737
    (cons_job solved0551
    (cons_job solved0485
    (cons_job solved0546
    (cons_job solved0742
    (cons_job solved0486
    (cons_job solved0378
    (cons_job solved0980
    (cons_job solved0487
    (cons_job solved0261
    (cons_job solved1239
    (cons_job solved0488
    (cons_job solved0160
    (cons_job solved1480
    (cons_job solved0489
    (cons_job solved0112
    (cons_job solved1706
    (cons_job solved0490
    (cons_job solved1941
    (cons_job solved0491
    (nil_jobs _)))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
