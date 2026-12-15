import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0194
import Diffraction.Enumeration.Checks.Batch0195
import Diffraction.Enumeration.Checks.Batch0196
import Diffraction.Enumeration.Checks.Batch0197
import Diffraction.Enumeration.Checks.Batch0198
import Diffraction.Enumeration.Checks.Batch0199
import Diffraction.Enumeration.Checks.Batch0200
import Diffraction.Enumeration.Checks.Batch0201
import Diffraction.Enumeration.Checks.Batch0202
import Diffraction.Enumeration.Checks.Batch0203
import Diffraction.Enumeration.Checks.Batch0204
import Diffraction.Enumeration.Checks.Batch0205
import Diffraction.Enumeration.Checks.Batch0206
import Diffraction.Enumeration.Checks.Batch0207
import Diffraction.Enumeration.Checks.Batch0208
import Diffraction.Enumeration.Checks.Batch0209
import Diffraction.Enumeration.Checks.Batch0210
import Diffraction.Enumeration.Checks.Batch0211
import Diffraction.Enumeration.Checks.Batch0212
import Diffraction.Enumeration.Checks.Batch0213

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved1008 : Job ⟨4,4,4⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1008) (checked grid4x4x4 block1008_0_0)

theorem solved1763 : Job ⟨4,4,4⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan1763) (checked grid4x4x4 block1763_0_0)

theorem solved2333 : Job ⟨4,4,4⟩ ⟨3,1,4⟩ :=
  branch_root (p := plan2333) (checked grid4x4x4 block2333_0_0)

theorem solved1009 : Job ⟨4,4,4⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1009) (checked grid4x4x4 block1009_0_0)

theorem solved1118 : Job ⟨4,4,4⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1118) (branch_split (p := plan1118) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1118) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1118) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan1118) (n := 3) (j := 0) (by decide +kernel)
          (checked grid4x4x4 block1118_4_0)
          (checked grid4x4x4 block1118_4_1))
        (branch_split (p := plan1118) (n := 3) (j := 1) (by decide +kernel)
          (checked grid4x4x4 block1118_4_2)
          (checked grid4x4x4 block1118_4_3)))
      (branch_split (p := plan1118) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1118) (n := 3) (j := 2) (by decide +kernel)
          (checked grid4x4x4 block1118_4_4)
          (checked grid4x4x4 block1118_4_5))
        (branch_split (p := plan1118) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan1118) (n := 4) (j := 6) (by decide +kernel)
            (checked grid4x4x4 block1118_5_12)
            (checked grid4x4x4 block1118_5_13))
          (branch_split (p := plan1118) (n := 4) (j := 7) (by decide +kernel)
            (checked grid4x4x4 block1118_5_14)
            (checked grid4x4x4 block1118_5_15)))))
    (branch_split (p := plan1118) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1118) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1118) (n := 3) (j := 4) (by decide +kernel)
          (checked grid4x4x4 block1118_4_8)
          (branch_split (p := plan1118) (n := 4) (j := 9) (by decide +kernel)
            (checked grid4x4x4 block1118_5_18)
            (checked grid4x4x4 block1118_5_19)))
        (branch_split (p := plan1118) (n := 3) (j := 5) (by decide +kernel)
          (checked grid4x4x4 block1118_4_10)
          (branch_split (p := plan1118) (n := 4) (j := 11) (by decide +kernel)
            (checked grid4x4x4 block1118_5_22)
            (checked grid4x4x4 block1118_5_23))))
      (branch_split (p := plan1118) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1118) (n := 3) (j := 6) (by decide +kernel)
          (checked grid4x4x4 block1118_4_12)
          (branch_split (p := plan1118) (n := 4) (j := 13) (by decide +kernel)
            (checked grid4x4x4 block1118_5_26)
            (checked grid4x4x4 block1118_5_27)))
        (branch_split (p := plan1118) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan1118) (n := 4) (j := 14) (by decide +kernel)
            (checked grid4x4x4 block1118_5_28)
            (checked grid4x4x4 block1118_5_29))
          (branch_split (p := plan1118) (n := 4) (j := 15) (by decide +kernel)
            (checked grid4x4x4 block1118_5_30)
            (checked grid4x4x4 block1118_5_31))))))

theorem solved1345 : Job ⟨4,4,4⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1345) (branch_split (p := plan1345) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1345) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x4x4 block1345_2_0)
      (checked grid4x4x4 block1345_2_1))
    (branch_split (p := plan1345) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x4x4 block1345_2_2)
      (checked grid4x4x4 block1345_2_3)))

theorem solved1746 : Job ⟨4,4,4⟩ ⟨3,2,4⟩ :=
  branch_root (p := plan1746) (checked grid4x4x4 block1746_0_0)

theorem solved1764 : Job ⟨4,4,4⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1764) (checked grid4x4x4 block1764_0_0)

theorem solved1346 : Job ⟨4,4,4⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1346) (branch_split (p := plan1346) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1346) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x4x4 block1346_2_0)
      (checked grid4x4x4 block1346_2_1))
    (branch_split (p := plan1346) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x4x4 block1346_2_2)
      (checked grid4x4x4 block1346_2_3)))

theorem solved1119 : Job ⟨4,4,4⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1119) (branch_split (p := plan1119) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1119) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x4x4 block1119_2_0)
      (checked grid4x4x4 block1119_2_1))
    (branch_split (p := plan1119) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x4x4 block1119_2_2)
      (checked grid4x4x4 block1119_2_3)))

theorem solved0989 : Job ⟨4,4,4⟩ ⟨3,3,4⟩ :=
  branch_root (p := plan0989) (checked grid4x4x4 block0989_0_0)

theorem solved2334 : Job ⟨4,4,4⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2334) (checked grid4x4x4 block2334_0_0)

theorem solved1747 : Job ⟨4,4,4⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1747) (checked grid4x4x4 block1747_0_0)

theorem solved0990 : Job ⟨4,4,4⟩ ⟨3,4,3⟩ :=
  branch_root (p := plan0990) (checked grid4x4x4 block0990_0_0)

theorem solved2096 : Job ⟨4,4,4⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2096) (checked grid4x4x4 block2096_0_0)

theorem solved2201 : Job ⟨4,4,4⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2201) (checked grid4x4x4 block2201_0_0)

theorem solved2249 : Job ⟨4,4,4⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2249) (checked grid4x4x4 block2249_0_0)

theorem solved2388 : Job ⟨4,4,4⟩ ⟨4,1,4⟩ :=
  branch_root (p := plan2388) (checked grid4x4x4 block2388_0_0)

theorem solved2202 : Job ⟨4,4,4⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2202) (checked grid4x4x4 block2202_0_0)

theorem solved1836 : Job ⟨4,4,4⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1836) (checked grid4x4x4 block1836_0_0)

theorem solved1514 : Job ⟨4,4,4⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1514) (checked grid4x4x4 block1514_0_0)

theorem solved2250 : Job ⟨4,4,4⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2250) (checked grid4x4x4 block2250_0_0)

theorem solved1515 : Job ⟨4,4,4⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1515) (checked grid4x4x4 block1515_0_0)

theorem solved0600 : Job ⟨4,4,4⟩ ⟨4,3,3⟩ :=
  branch_root (p := plan0600) (checked grid4x4x4 block0600_0_0)

theorem solved2389 : Job ⟨4,4,4⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2389) (checked grid4x4x4 block2389_0_0)

theorem done4x4x4 : Done ⟨4,4,4⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,1,4⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,2,4⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,3,4⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,4,3⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,1,4⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,1⟩]) (by decide +kernel)
    (cons_job solved1008
    (cons_job solved1763
    (cons_job solved2333
    (cons_job solved1009
    (cons_job solved1118
    (cons_job solved1345
    (cons_job solved1746
    (cons_job solved1764
    (cons_job solved1346
    (cons_job solved1119
    (cons_job solved0989
    (cons_job solved2334
    (cons_job solved1747
    (cons_job solved0990
    (cons_job solved2096
    (cons_job solved2201
    (cons_job solved2249
    (cons_job solved2388
    (cons_job solved2202
    (cons_job solved1836
    (cons_job solved1514
    (cons_job solved2250
    (cons_job solved1515
    (cons_job solved0600
    (cons_job solved2389
    (nil_jobs _))))))))))))))))))))))))))

theorem solved2031 : Job ⟨4,8,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2031) (checked grid4x8x2 block2031_0_0)

theorem solved0537 : Job ⟨4,8,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0537) (checked grid4x8x2 block0537_0_0)

theorem solved1674 : Job ⟨4,8,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1674) (checked grid4x8x2 block1674_0_0)

theorem solved0720 : Job ⟨4,8,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0720) (checked grid4x8x2 block0720_0_0)

theorem solved1418 : Job ⟨4,8,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1418) (checked grid4x8x2 block1418_0_0)

theorem solved0950 : Job ⟨4,8,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0950) (branch_split (p := plan0950) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0950) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x8x2 block0950_2_0)
      (checked grid4x8x2 block0950_2_1))
    (checked grid4x8x2 block0950_1_1))

theorem solved1181 : Job ⟨4,8,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1181) (checked grid4x8x2 block1181_0_0)

theorem solved1204 : Job ⟨4,8,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1204) (checked grid4x8x2 block1204_0_0)

theorem solved0912 : Job ⟨4,8,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan0912) (checked grid4x8x2 block0912_0_0)

theorem solved1434 : Job ⟨4,8,2⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1434) (checked grid4x8x2 block1434_0_0)

theorem solved0677 : Job ⟨4,8,2⟩ ⟨3,6,2⟩ :=
  branch_root (p := plan0677) (checked grid4x8x2 block0677_0_0)

theorem solved1680 : Job ⟨4,8,2⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1680) (checked grid4x8x2 block1680_0_0)

theorem solved0494 : Job ⟨4,8,2⟩ ⟨3,7,2⟩ :=
  branch_root (p := plan0494) (checked grid4x8x2 block0494_0_0)

theorem solved2028 : Job ⟨4,8,2⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan2028) (checked grid4x8x2 block2028_0_0)

theorem solved2097 : Job ⟨4,8,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2097) (checked grid4x8x2 block2097_0_0)

theorem solved2491 : Job ⟨4,8,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2491) (checked grid4x8x2 block2491_0_0)

theorem solved1967 : Job ⟨4,8,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1967) (checked grid4x8x2 block1967_0_0)

theorem solved2076 : Job ⟨4,8,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2076) (checked grid4x8x2 block2076_0_0)

theorem solved1825 : Job ⟨4,8,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1825) (checked grid4x8x2 block1825_0_0)

theorem solved1542 : Job ⟨4,8,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1542) (checked grid4x8x2 block1542_0_0)

theorem solved1718 : Job ⟨4,8,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1718) (checked grid4x8x2 block1718_0_0)

theorem solved0822 : Job ⟨4,8,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0822) (checked grid4x8x2 block0822_0_0)

theorem solved1597 : Job ⟨4,8,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1597) (checked grid4x8x2 block1597_0_0)

theorem solved0402 : Job ⟨4,8,2⟩ ⟨4,5,2⟩ :=
  branch_root (p := plan0402) (checked grid4x8x2 block0402_0_0)

theorem solved1518 : Job ⟨4,8,2⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1518) (checked grid4x8x2 block1518_0_0)

theorem solved1320 : Job ⟨4,8,2⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1320) (checked grid4x8x2 block1320_0_0)

theorem done4x8x2 : Done ⟨4,8,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨3,6,2⟩,⟨3,7,1⟩,⟨3,7,2⟩,⟨3,8,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,5,2⟩,⟨4,6,1⟩,⟨4,7,1⟩]) (by decide +kernel)
    (cons_job solved2031
    (cons_job solved0537
    (cons_job solved1674
    (cons_job solved0720
    (cons_job solved1418
    (cons_job solved0950
    (cons_job solved1181
    (cons_job solved1204
    (cons_job solved0912
    (cons_job solved1434
    (cons_job solved0677
    (cons_job solved1680
    (cons_job solved0494
    (cons_job solved2028
    (cons_job solved2097
    (cons_job solved2491
    (cons_job solved1967
    (cons_job solved2076
    (cons_job solved1825
    (cons_job solved1542
    (cons_job solved1718
    (cons_job solved0822
    (cons_job solved1597
    (cons_job solved0402
    (cons_job solved1518
    (cons_job solved1320
    (nil_jobs _)))))))))))))))))))))))))))

theorem solved1015 : Job ⟨8,4,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1015) (checked grid8x4x2 block1015_0_0)

theorem solved0104 : Job ⟨8,4,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0104) (branch_split (p := plan0104) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0104) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0104) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x4x2 block0104_3_0)
        (branch_split (p := plan0104) (n := 3) (j := 1) (by decide +kernel)
          (checked grid8x4x2 block0104_4_2)
          (branch_split (p := plan0104) (n := 4) (j := 3) (by decide +kernel)
            (branch_split (p := plan0104) (n := 5) (j := 6) (by decide +kernel)
              (checked grid8x4x2 block0104_6_12)
              (checked grid8x4x2 block0104_6_13))
            (branch_split (p := plan0104) (n := 5) (j := 7) (by decide +kernel)
              (checked grid8x4x2 block0104_6_14)
              (checked grid8x4x2 block0104_6_15)))))
      (branch_split (p := plan0104) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x4x2 block0104_3_2)
        (branch_split (p := plan0104) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0104) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0104) (n := 5) (j := 12) (by decide +kernel)
              (checked grid8x4x2 block0104_6_24)
              (checked grid8x4x2 block0104_6_25))
            (branch_split (p := plan0104) (n := 5) (j := 13) (by decide +kernel)
              (checked grid8x4x2 block0104_6_26)
              (branch_split (p := plan0104) (n := 6) (j := 27) (by decide +kernel)
              (checked grid8x4x2 block0104_7_54)
              (checked grid8x4x2 block0104_7_55))))
          (checked grid8x4x2 block0104_4_7))))
    (branch_split (p := plan0104) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0104) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0104) (n := 3) (j := 4) (by decide +kernel)
          (checked grid8x4x2 block0104_4_8)
          (branch_split (p := plan0104) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0104) (n := 5) (j := 18) (by decide +kernel)
              (checked grid8x4x2 block0104_6_36)
              (checked grid8x4x2 block0104_6_37))
            (branch_split (p := plan0104) (n := 5) (j := 19) (by decide +kernel)
              (checked grid8x4x2 block0104_6_38)
              (branch_split (p := plan0104) (n := 6) (j := 39) (by decide +kernel)
              (checked grid8x4x2 block0104_7_78)
              (checked grid8x4x2 block0104_7_79)))))
        (branch_split (p := plan0104) (n := 3) (j := 5) (by decide +kernel)
          (checked grid8x4x2 block0104_4_10)
          (branch_split (p := plan0104) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block0104_5_22)
            (checked grid8x4x2 block0104_5_23))))
      (branch_split (p := plan0104) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0104) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0104) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0104) (n := 5) (j := 24) (by decide +kernel)
              (branch_split (p := plan0104) (n := 6) (j := 48) (by decide +kernel)
              (checked grid8x4x2 block0104_7_96)
              (checked grid8x4x2 block0104_7_97))
              (checked grid8x4x2 block0104_6_49))
            (branch_split (p := plan0104) (n := 5) (j := 25) (by decide +kernel)
              (checked grid8x4x2 block0104_6_50)
              (checked grid8x4x2 block0104_6_51)))
          (checked grid8x4x2 block0104_4_13))
        (branch_split (p := plan0104) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0104) (n := 4) (j := 14) (by decide +kernel)
            (checked grid8x4x2 block0104_5_28)
            (checked grid8x4x2 block0104_5_29))
          (checked grid8x4x2 block0104_4_15)))))

theorem solved1177 : Job ⟨8,4,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1177) (branch_split (p := plan1177) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1177) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1177) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x4x2 block1177_3_0)
        (checked grid8x4x2 block1177_3_1))
      (branch_split (p := plan1177) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x4x2 block1177_3_2)
        (checked grid8x4x2 block1177_3_3)))
    (branch_split (p := plan1177) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1177) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1177) (n := 3) (j := 4) (by decide +kernel)
          (checked grid8x4x2 block1177_4_8)
          (checked grid8x4x2 block1177_4_9))
        (branch_split (p := plan1177) (n := 3) (j := 5) (by decide +kernel)
          (checked grid8x4x2 block1177_4_10)
          (checked grid8x4x2 block1177_4_11)))
      (branch_split (p := plan1177) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1177) (n := 3) (j := 6) (by decide +kernel)
          (checked grid8x4x2 block1177_4_12)
          (checked grid8x4x2 block1177_4_13))
        (branch_split (p := plan1177) (n := 3) (j := 7) (by decide +kernel)
          (checked grid8x4x2 block1177_4_14)
          (checked grid8x4x2 block1177_4_15)))))

theorem solved0726 : Job ⟨8,4,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0726) (checked grid8x4x2 block0726_0_0)

theorem solved1421 : Job ⟨8,4,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1421) (checked grid8x4x2 block1421_0_0)

theorem solved1958 : Job ⟨8,4,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1958) (checked grid8x4x2 block1958_0_0)

theorem solved1781 : Job ⟨8,4,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1781) (checked grid8x4x2 block1781_0_0)

theorem solved0073 : Job ⟨8,4,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0073) (branch_split (p := plan0073) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0073_1_0)
    (branch_split (p := plan0073) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0073) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x4x2 block0073_3_4)
        (branch_split (p := plan0073) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0073) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0073) (n := 5) (j := 20) (by decide +kernel)
              (checked grid8x4x2 block0073_6_40)
              (checked grid8x4x2 block0073_6_41))
            (checked grid8x4x2 block0073_5_21))
          (branch_split (p := plan0073) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block0073_5_22)
            (checked grid8x4x2 block0073_5_23))))
      (branch_split (p := plan0073) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0073) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0073) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0073) (n := 5) (j := 24) (by decide +kernel)
              (checked grid8x4x2 block0073_6_48)
              (checked grid8x4x2 block0073_6_49))
            (checked grid8x4x2 block0073_5_25))
          (branch_split (p := plan0073) (n := 4) (j := 13) (by decide +kernel)
            (checked grid8x4x2 block0073_5_26)
            (checked grid8x4x2 block0073_5_27)))
        (checked grid8x4x2 block0073_3_7))))

theorem solved1267 : Job ⟨8,4,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1267) (checked grid8x4x2 block1267_0_0)

theorem solved0245 : Job ⟨8,4,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0245) (branch_split (p := plan0245) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0245) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0245) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0245) (n := 3) (j := 0) (by decide +kernel)
          (checked grid8x4x2 block0245_4_0)
          (branch_split (p := plan0245) (n := 4) (j := 1) (by decide +kernel)
            (checked grid8x4x2 block0245_5_2)
            (checked grid8x4x2 block0245_5_3)))
        (branch_split (p := plan0245) (n := 3) (j := 1) (by decide +kernel)
          (checked grid8x4x2 block0245_4_2)
          (branch_split (p := plan0245) (n := 4) (j := 3) (by decide +kernel)
            (checked grid8x4x2 block0245_5_6)
            (checked grid8x4x2 block0245_5_7))))
      (branch_split (p := plan0245) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0245) (n := 3) (j := 2) (by decide +kernel)
          (checked grid8x4x2 block0245_4_4)
          (branch_split (p := plan0245) (n := 4) (j := 5) (by decide +kernel)
            (checked grid8x4x2 block0245_5_10)
            (checked grid8x4x2 block0245_5_11)))
        (branch_split (p := plan0245) (n := 3) (j := 3) (by decide +kernel)
          (checked grid8x4x2 block0245_4_6)
          (branch_split (p := plan0245) (n := 4) (j := 7) (by decide +kernel)
            (checked grid8x4x2 block0245_5_14)
            (checked grid8x4x2 block0245_5_15)))))
    (branch_split (p := plan0245) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0245) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0245) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0245) (n := 4) (j := 8) (by decide +kernel)
            (checked grid8x4x2 block0245_5_16)
            (checked grid8x4x2 block0245_5_17))
          (branch_split (p := plan0245) (n := 4) (j := 9) (by decide +kernel)
            (checked grid8x4x2 block0245_5_18)
            (checked grid8x4x2 block0245_5_19)))
        (branch_split (p := plan0245) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0245) (n := 4) (j := 10) (by decide +kernel)
            (checked grid8x4x2 block0245_5_20)
            (checked grid8x4x2 block0245_5_21))
          (branch_split (p := plan0245) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block0245_5_22)
            (checked grid8x4x2 block0245_5_23))))
      (branch_split (p := plan0245) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0245) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0245) (n := 4) (j := 12) (by decide +kernel)
            (checked grid8x4x2 block0245_5_24)
            (checked grid8x4x2 block0245_5_25))
          (branch_split (p := plan0245) (n := 4) (j := 13) (by decide +kernel)
            (checked grid8x4x2 block0245_5_26)
            (checked grid8x4x2 block0245_5_27)))
        (branch_split (p := plan0245) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0245) (n := 4) (j := 14) (by decide +kernel)
            (checked grid8x4x2 block0245_5_28)
            (checked grid8x4x2 block0245_5_29))
          (branch_split (p := plan0245) (n := 4) (j := 15) (by decide +kernel)
            (checked grid8x4x2 block0245_5_30)
            (checked grid8x4x2 block0245_5_31))))))

theorem solved1073 : Job ⟨8,4,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1073) (branch_split (p := plan1073) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1073) (n := 1) (j := 0) (by decide +kernel)
      (checked grid8x4x2 block1073_2_0)
      (checked grid8x4x2 block1073_2_1))
    (branch_split (p := plan1073) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1073) (n := 2) (j := 2) (by decide +kernel)
        (checked grid8x4x2 block1073_3_4)
        (checked grid8x4x2 block1073_3_5))
      (branch_split (p := plan1073) (n := 2) (j := 3) (by decide +kernel)
        (checked grid8x4x2 block1073_3_6)
        (checked grid8x4x2 block1073_3_7))))

theorem solved0798 : Job ⟨8,4,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0798) (branch_split (p := plan0798) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0798_1_0)
    (branch_split (p := plan0798) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x4x2 block0798_2_2)
      (checked grid8x4x2 block0798_2_3)))

theorem solved0919 : Job ⟨8,4,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan0919) (branch_split (p := plan0919) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0919_1_0)
    (checked grid8x4x2 block0919_1_1))

theorem solved1726 : Job ⟨8,4,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1726) (checked grid8x4x2 block1726_0_0)

theorem solved0826 : Job ⟨8,4,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0826) (checked grid8x4x2 block0826_0_0)

theorem solved0279 : Job ⟨8,4,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0279) (branch_split (p := plan0279) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0279_1_0)
    (branch_split (p := plan0279) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x4x2 block0279_2_2)
      (checked grid8x4x2 block0279_2_3)))

theorem solved1529 : Job ⟨8,4,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1529) (checked grid8x4x2 block1529_0_0)

theorem solved0525 : Job ⟨8,4,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0525) (branch_split (p := plan0525) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0525) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0525) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0525) (n := 3) (j := 0) (by decide +kernel)
          (checked grid8x4x2 block0525_4_0)
          (checked grid8x4x2 block0525_4_1))
        (branch_split (p := plan0525) (n := 3) (j := 1) (by decide +kernel)
          (checked grid8x4x2 block0525_4_2)
          (checked grid8x4x2 block0525_4_3)))
      (branch_split (p := plan0525) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0525) (n := 3) (j := 2) (by decide +kernel)
          (checked grid8x4x2 block0525_4_4)
          (checked grid8x4x2 block0525_4_5))
        (branch_split (p := plan0525) (n := 3) (j := 3) (by decide +kernel)
          (checked grid8x4x2 block0525_4_6)
          (checked grid8x4x2 block0525_4_7))))
    (branch_split (p := plan0525) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0525) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0525) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0525) (n := 4) (j := 8) (by decide +kernel)
            (checked grid8x4x2 block0525_5_16)
            (branch_split (p := plan0525) (n := 5) (j := 17) (by decide +kernel)
              (checked grid8x4x2 block0525_6_34)
              (checked grid8x4x2 block0525_6_35)))
          (branch_split (p := plan0525) (n := 4) (j := 9) (by decide +kernel)
            (checked grid8x4x2 block0525_5_18)
            (branch_split (p := plan0525) (n := 5) (j := 19) (by decide +kernel)
              (checked grid8x4x2 block0525_6_38)
              (checked grid8x4x2 block0525_6_39))))
        (branch_split (p := plan0525) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0525) (n := 4) (j := 10) (by decide +kernel)
            (checked grid8x4x2 block0525_5_20)
            (branch_split (p := plan0525) (n := 5) (j := 21) (by decide +kernel)
              (checked grid8x4x2 block0525_6_42)
              (checked grid8x4x2 block0525_6_43)))
          (branch_split (p := plan0525) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block0525_5_22)
            (branch_split (p := plan0525) (n := 5) (j := 23) (by decide +kernel)
              (checked grid8x4x2 block0525_6_46)
              (checked grid8x4x2 block0525_6_47)))))
      (branch_split (p := plan0525) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0525) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0525) (n := 4) (j := 12) (by decide +kernel)
            (checked grid8x4x2 block0525_5_24)
            (branch_split (p := plan0525) (n := 5) (j := 25) (by decide +kernel)
              (checked grid8x4x2 block0525_6_50)
              (checked grid8x4x2 block0525_6_51)))
          (branch_split (p := plan0525) (n := 4) (j := 13) (by decide +kernel)
            (checked grid8x4x2 block0525_5_26)
            (branch_split (p := plan0525) (n := 5) (j := 27) (by decide +kernel)
              (checked grid8x4x2 block0525_6_54)
              (checked grid8x4x2 block0525_6_55))))
        (branch_split (p := plan0525) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0525) (n := 4) (j := 14) (by decide +kernel)
            (checked grid8x4x2 block0525_5_28)
            (branch_split (p := plan0525) (n := 5) (j := 29) (by decide +kernel)
              (checked grid8x4x2 block0525_6_58)
              (checked grid8x4x2 block0525_6_59)))
          (branch_split (p := plan0525) (n := 4) (j := 15) (by decide +kernel)
            (checked grid8x4x2 block0525_5_30)
            (branch_split (p := plan0525) (n := 5) (j := 31) (by decide +kernel)
              (checked grid8x4x2 block0525_6_62)
              (checked grid8x4x2 block0525_6_63)))))))

theorem solved0920 : Job ⟨8,4,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0920) (branch_split (p := plan0920) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0920_1_0)
    (checked grid8x4x2 block0920_1_1))

theorem solved0933 : Job ⟨8,4,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0933) (branch_split (p := plan0933) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0933) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0933) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x4x2 block0933_3_0)
        (checked grid8x4x2 block0933_3_1))
      (branch_split (p := plan0933) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x4x2 block0933_3_2)
        (checked grid8x4x2 block0933_3_3)))
    (branch_split (p := plan0933) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0933) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0933) (n := 3) (j := 4) (by decide +kernel)
          (checked grid8x4x2 block0933_4_8)
          (checked grid8x4x2 block0933_4_9))
        (branch_split (p := plan0933) (n := 3) (j := 5) (by decide +kernel)
          (checked grid8x4x2 block0933_4_10)
          (checked grid8x4x2 block0933_4_11)))
      (branch_split (p := plan0933) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0933) (n := 3) (j := 6) (by decide +kernel)
          (checked grid8x4x2 block0933_4_12)
          (checked grid8x4x2 block0933_4_13))
        (branch_split (p := plan0933) (n := 3) (j := 7) (by decide +kernel)
          (checked grid8x4x2 block0933_4_14)
          (checked grid8x4x2 block0933_4_15)))))

theorem solved0505 : Job ⟨8,4,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0505) (checked grid8x4x2 block0505_0_0)

theorem solved1509 : Job ⟨8,4,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1509) (checked grid8x4x2 block1509_0_0)

theorem solved0277 : Job ⟨8,4,2⟩ ⟨5,4,2⟩ :=
  branch_root (p := plan0277) (checked grid8x4x2 block0277_0_0)

theorem solved0831 : Job ⟨8,4,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0831) (checked grid8x4x2 block0831_0_0)

theorem solved1739 : Job ⟨8,4,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1739) (checked grid8x4x2 block1739_0_0)

theorem solved0944 : Job ⟨8,4,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0944) (branch_split (p := plan0944) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0944) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0944) (n := 2) (j := 0) (by decide +kernel)
        (checked grid8x4x2 block0944_3_0)
        (checked grid8x4x2 block0944_3_1))
      (branch_split (p := plan0944) (n := 2) (j := 1) (by decide +kernel)
        (checked grid8x4x2 block0944_3_2)
        (checked grid8x4x2 block0944_3_3)))
    (branch_split (p := plan0944) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0944) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0944) (n := 3) (j := 4) (by decide +kernel)
          (checked grid8x4x2 block0944_4_8)
          (checked grid8x4x2 block0944_4_9))
        (branch_split (p := plan0944) (n := 3) (j := 5) (by decide +kernel)
          (checked grid8x4x2 block0944_4_10)
          (checked grid8x4x2 block0944_4_11)))
      (branch_split (p := plan0944) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0944) (n := 3) (j := 6) (by decide +kernel)
          (checked grid8x4x2 block0944_4_12)
          (checked grid8x4x2 block0944_4_13))
        (branch_split (p := plan0944) (n := 3) (j := 7) (by decide +kernel)
          (checked grid8x4x2 block0944_4_14)
          (checked grid8x4x2 block0944_4_15)))))

theorem solved0795 : Job ⟨8,4,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0795) (checked grid8x4x2 block0795_0_0)

theorem solved1078 : Job ⟨8,4,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1078) (branch_split (p := plan1078) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1078) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1078) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan1078) (n := 3) (j := 0) (by decide +kernel)
          (checked grid8x4x2 block1078_4_0)
          (checked grid8x4x2 block1078_4_1))
        (branch_split (p := plan1078) (n := 3) (j := 1) (by decide +kernel)
          (checked grid8x4x2 block1078_4_2)
          (checked grid8x4x2 block1078_4_3)))
      (branch_split (p := plan1078) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1078) (n := 3) (j := 2) (by decide +kernel)
          (checked grid8x4x2 block1078_4_4)
          (checked grid8x4x2 block1078_4_5))
        (branch_split (p := plan1078) (n := 3) (j := 3) (by decide +kernel)
          (checked grid8x4x2 block1078_4_6)
          (checked grid8x4x2 block1078_4_7))))
    (branch_split (p := plan1078) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1078) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1078) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan1078) (n := 4) (j := 8) (by decide +kernel)
            (checked grid8x4x2 block1078_5_16)
            (checked grid8x4x2 block1078_5_17))
          (branch_split (p := plan1078) (n := 4) (j := 9) (by decide +kernel)
            (checked grid8x4x2 block1078_5_18)
            (checked grid8x4x2 block1078_5_19)))
        (branch_split (p := plan1078) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan1078) (n := 4) (j := 10) (by decide +kernel)
            (checked grid8x4x2 block1078_5_20)
            (checked grid8x4x2 block1078_5_21))
          (branch_split (p := plan1078) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block1078_5_22)
            (checked grid8x4x2 block1078_5_23))))
      (branch_split (p := plan1078) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1078) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan1078) (n := 4) (j := 12) (by decide +kernel)
            (checked grid8x4x2 block1078_5_24)
            (checked grid8x4x2 block1078_5_25))
          (branch_split (p := plan1078) (n := 4) (j := 13) (by decide +kernel)
            (checked grid8x4x2 block1078_5_26)
            (checked grid8x4x2 block1078_5_27)))
        (branch_split (p := plan1078) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan1078) (n := 4) (j := 14) (by decide +kernel)
            (checked grid8x4x2 block1078_5_28)
            (checked grid8x4x2 block1078_5_29))
          (branch_split (p := plan1078) (n := 4) (j := 15) (by decide +kernel)
            (checked grid8x4x2 block1078_5_30)
            (checked grid8x4x2 block1078_5_31))))))

theorem solved0225 : Job ⟨8,4,2⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0225) (branch_split (p := plan0225) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0225_1_0)
    (branch_split (p := plan0225) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x4x2 block0225_2_2)
      (checked grid8x4x2 block0225_2_3)))

theorem solved1259 : Job ⟨8,4,2⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1259) (checked grid8x4x2 block1259_0_0)

theorem solved1786 : Job ⟨8,4,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1786) (checked grid8x4x2 block1786_0_0)

theorem solved1959 : Job ⟨8,4,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1959) (checked grid8x4x2 block1959_0_0)

theorem solved1447 : Job ⟨8,4,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1447) (branch_split (p := plan1447) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block1447_1_0)
    (branch_split (p := plan1447) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x4x2 block1447_2_2)
      (checked grid8x4x2 block1447_2_3)))

theorem solved0705 : Job ⟨8,4,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0705) (checked grid8x4x2 block0705_0_0)

theorem solved1184 : Job ⟨8,4,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1184) (branch_split (p := plan1184) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1184) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1184) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan1184) (n := 3) (j := 0) (by decide +kernel)
          (checked grid8x4x2 block1184_4_0)
          (checked grid8x4x2 block1184_4_1))
        (branch_split (p := plan1184) (n := 3) (j := 1) (by decide +kernel)
          (checked grid8x4x2 block1184_4_2)
          (checked grid8x4x2 block1184_4_3)))
      (branch_split (p := plan1184) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1184) (n := 3) (j := 2) (by decide +kernel)
          (checked grid8x4x2 block1184_4_4)
          (checked grid8x4x2 block1184_4_5))
        (branch_split (p := plan1184) (n := 3) (j := 3) (by decide +kernel)
          (checked grid8x4x2 block1184_4_6)
          (checked grid8x4x2 block1184_4_7))))
    (branch_split (p := plan1184) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1184) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1184) (n := 3) (j := 4) (by decide +kernel)
          (checked grid8x4x2 block1184_4_8)
          (branch_split (p := plan1184) (n := 4) (j := 9) (by decide +kernel)
            (checked grid8x4x2 block1184_5_18)
            (checked grid8x4x2 block1184_5_19)))
        (branch_split (p := plan1184) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan1184) (n := 4) (j := 10) (by decide +kernel)
            (checked grid8x4x2 block1184_5_20)
            (checked grid8x4x2 block1184_5_21))
          (branch_split (p := plan1184) (n := 4) (j := 11) (by decide +kernel)
            (checked grid8x4x2 block1184_5_22)
            (checked grid8x4x2 block1184_5_23))))
      (branch_split (p := plan1184) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1184) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan1184) (n := 4) (j := 12) (by decide +kernel)
            (checked grid8x4x2 block1184_5_24)
            (checked grid8x4x2 block1184_5_25))
          (branch_split (p := plan1184) (n := 4) (j := 13) (by decide +kernel)
            (checked grid8x4x2 block1184_5_26)
            (checked grid8x4x2 block1184_5_27)))
        (branch_split (p := plan1184) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan1184) (n := 4) (j := 14) (by decide +kernel)
            (checked grid8x4x2 block1184_5_28)
            (checked grid8x4x2 block1184_5_29))
          (branch_split (p := plan1184) (n := 4) (j := 15) (by decide +kernel)
            (checked grid8x4x2 block1184_5_30)
            (checked grid8x4x2 block1184_5_31))))))

theorem solved0100 : Job ⟨8,4,2⟩ ⟨7,3,2⟩ :=
  branch_root (p := plan0100) (branch_split (p := plan0100) (n := 0) (j := 0) (by decide +kernel)
    (checked grid8x4x2 block0100_1_0)
    (branch_split (p := plan0100) (n := 1) (j := 1) (by decide +kernel)
      (checked grid8x4x2 block0100_2_2)
      (checked grid8x4x2 block0100_2_3)))

theorem solved1005 : Job ⟨8,4,2⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan1005) (checked grid8x4x2 block1005_0_0)

theorem solved2423 : Job ⟨8,4,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2423) (checked grid8x4x2 block2423_0_0)

theorem solved2233 : Job ⟨8,4,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan2233) (checked grid8x4x2 block2233_0_0)

theorem solved2026 : Job ⟨8,4,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2026) (checked grid8x4x2 block2026_0_0)

theorem solved1342 : Job ⟨8,4,2⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1342) (checked grid8x4x2 block1342_0_0)

theorem done8x4x2 : Done ⟨8,4,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨5,4,1⟩,⟨5,4,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨7,3,1⟩,⟨7,3,2⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,3,1⟩]) (by decide +kernel)
    (cons_job solved1015
    (cons_job solved0104
    (cons_job solved1177
    (cons_job solved0726
    (cons_job solved1421
    (cons_job solved1958
    (cons_job solved1781
    (cons_job solved0073
    (cons_job solved1267
    (cons_job solved0245
    (cons_job solved1073
    (cons_job solved0798
    (cons_job solved0919
    (cons_job solved1726
    (cons_job solved0826
    (cons_job solved0279
    (cons_job solved1529
    (cons_job solved0525
    (cons_job solved0920
    (cons_job solved0933
    (cons_job solved0505
    (cons_job solved1509
    (cons_job solved0277
    (cons_job solved0831
    (cons_job solved1739
    (cons_job solved0944
    (cons_job solved0795
    (cons_job solved1078
    (cons_job solved0225
    (cons_job solved1259
    (cons_job solved1786
    (cons_job solved1959
    (cons_job solved1447
    (cons_job solved0705
    (cons_job solved1184
    (cons_job solved0100
    (cons_job solved1005
    (cons_job solved2423
    (cons_job solved2233
    (cons_job solved2026
    (cons_job solved1342
    (nil_jobs _))))))))))))))))))))))))))))))))))))))))))

theorem solved0541 : Job ⟨16,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0541) (checked grid16x2x2 block0541_0_0)

theorem solved0542 : Job ⟨16,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0542) (checked grid16x2x2 block0542_0_0)

theorem solved1688 : Job ⟨16,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1688) (checked grid16x2x2 block1688_0_0)

theorem solved0009 : Job ⟨16,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0009) (branch_split (p := plan0009) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0009_1_0)
    (branch_split (p := plan0009) (n := 1) (j := 1) (by decide +kernel)
      (checked grid16x2x2 block0009_2_2)
      (checked grid16x2x2 block0009_2_3)))

theorem solved0532 : Job ⟨16,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0532) (checked grid16x2x2 block0532_0_0)

theorem solved0533 : Job ⟨16,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0533) (checked grid16x2x2 block0533_0_0)

theorem solved1303 : Job ⟨16,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1303) (checked grid16x2x2 block1303_0_0)

theorem solved0015 : Job ⟨16,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0015) (branch_split (p := plan0015) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0015_1_0)
    (branch_split (p := plan0015) (n := 1) (j := 1) (by decide +kernel)
      (checked grid16x2x2 block0015_2_2)
      (checked grid16x2x2 block0015_2_3)))

theorem solved0528 : Job ⟨16,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan0528) (checked grid16x2x2 block0528_0_0)

theorem solved0529 : Job ⟨16,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0529) (checked grid16x2x2 block0529_0_0)

theorem solved0967 : Job ⟨16,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0967) (checked grid16x2x2 block0967_0_0)

theorem solved0026 : Job ⟨16,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0026) (branch_split (p := plan0026) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0026_1_0)
    (branch_split (p := plan0026) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0026) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0026_3_4)
        (checked grid16x2x2 block0026_3_5))
      (checked grid16x2x2 block0026_2_3)))

theorem solved0517 : Job ⟨16,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan0517) (branch_split (p := plan0517) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0517_1_0)
    (checked grid16x2x2 block0517_1_1))

theorem solved0518 : Job ⟨16,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0518) (branch_split (p := plan0518) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0518_1_0)
    (checked grid16x2x2 block0518_1_1))

theorem solved0590 : Job ⟨16,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0590) (checked grid16x2x2 block0590_0_0)

theorem solved0043 : Job ⟨16,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0043) (branch_split (p := plan0043) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0043_1_0)
    (branch_split (p := plan0043) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0043) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0043_3_4)
        (checked grid16x2x2 block0043_3_5))
      (checked grid16x2x2 block0043_2_3)))

theorem solved0513 : Job ⟨16,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan0513) (branch_split (p := plan0513) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0513_1_0)
    (branch_split (p := plan0513) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0513) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0513_3_4)
        (checked grid16x2x2 block0513_3_5))
      (branch_split (p := plan0513) (n := 2) (j := 3) (by decide +kernel)
        (checked grid16x2x2 block0513_3_6)
        (checked grid16x2x2 block0513_3_7))))

theorem solved0514 : Job ⟨16,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0514) (branch_split (p := plan0514) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0514_1_0)
    (branch_split (p := plan0514) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0514) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0514_3_4)
        (checked grid16x2x2 block0514_3_5))
      (branch_split (p := plan0514) (n := 2) (j := 3) (by decide +kernel)
        (checked grid16x2x2 block0514_3_6)
        (checked grid16x2x2 block0514_3_7))))

theorem solved0377 : Job ⟨16,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0377) (checked grid16x2x2 block0377_0_0)

theorem solved0069 : Job ⟨16,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0069) (branch_split (p := plan0069) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0069_1_0)
    (branch_split (p := plan0069) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0069) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0069_3_4)
        (checked grid16x2x2 block0069_3_5))
      (branch_split (p := plan0069) (n := 2) (j := 3) (by decide +kernel)
        (checked grid16x2x2 block0069_3_6)
        (checked grid16x2x2 block0069_3_7))))

theorem solved0506 : Job ⟨16,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan0506) (branch_split (p := plan0506) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0506) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0506) (n := 2) (j := 0) (by decide +kernel)
        (checked grid16x2x2 block0506_3_0)
        (checked grid16x2x2 block0506_3_1))
      (branch_split (p := plan0506) (n := 2) (j := 1) (by decide +kernel)
        (checked grid16x2x2 block0506_3_2)
        (checked grid16x2x2 block0506_3_3)))
    (branch_split (p := plan0506) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0506) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0506) (n := 3) (j := 4) (by decide +kernel)
          (checked grid16x2x2 block0506_4_8)
          (checked grid16x2x2 block0506_4_9))
        (branch_split (p := plan0506) (n := 3) (j := 5) (by decide +kernel)
          (checked grid16x2x2 block0506_4_10)
          (checked grid16x2x2 block0506_4_11)))
      (branch_split (p := plan0506) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0506) (n := 3) (j := 6) (by decide +kernel)
          (checked grid16x2x2 block0506_4_12)
          (checked grid16x2x2 block0506_4_13))
        (branch_split (p := plan0506) (n := 3) (j := 7) (by decide +kernel)
          (checked grid16x2x2 block0506_4_14)
          (checked grid16x2x2 block0506_4_15)))))

theorem solved0507 : Job ⟨16,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0507) (branch_split (p := plan0507) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0507) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0507) (n := 2) (j := 0) (by decide +kernel)
        (checked grid16x2x2 block0507_3_0)
        (checked grid16x2x2 block0507_3_1))
      (branch_split (p := plan0507) (n := 2) (j := 1) (by decide +kernel)
        (checked grid16x2x2 block0507_3_2)
        (checked grid16x2x2 block0507_3_3)))
    (branch_split (p := plan0507) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0507) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0507) (n := 3) (j := 4) (by decide +kernel)
          (checked grid16x2x2 block0507_4_8)
          (checked grid16x2x2 block0507_4_9))
        (branch_split (p := plan0507) (n := 3) (j := 5) (by decide +kernel)
          (checked grid16x2x2 block0507_4_10)
          (checked grid16x2x2 block0507_4_11)))
      (branch_split (p := plan0507) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0507) (n := 3) (j := 6) (by decide +kernel)
          (checked grid16x2x2 block0507_4_12)
          (checked grid16x2x2 block0507_4_13))
        (branch_split (p := plan0507) (n := 3) (j := 7) (by decide +kernel)
          (checked grid16x2x2 block0507_4_14)
          (checked grid16x2x2 block0507_4_15)))))

theorem solved0169 : Job ⟨16,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0169) (checked grid16x2x2 block0169_0_0)

theorem solved0116 : Job ⟨16,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0116) (branch_split (p := plan0116) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0116_1_0)
    (branch_split (p := plan0116) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0116) (n := 2) (j := 2) (by decide +kernel)
        (checked grid16x2x2 block0116_3_4)
        (checked grid16x2x2 block0116_3_5))
      (checked grid16x2x2 block0116_2_3)))

theorem solved0500 : Job ⟨16,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan0500) (branch_split (p := plan0500) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0500) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0500) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0500) (n := 3) (j := 0) (by decide +kernel)
          (checked grid16x2x2 block0500_4_0)
          (checked grid16x2x2 block0500_4_1))
        (branch_split (p := plan0500) (n := 3) (j := 1) (by decide +kernel)
          (checked grid16x2x2 block0500_4_2)
          (checked grid16x2x2 block0500_4_3)))
      (branch_split (p := plan0500) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0500) (n := 3) (j := 2) (by decide +kernel)
          (checked grid16x2x2 block0500_4_4)
          (checked grid16x2x2 block0500_4_5))
        (branch_split (p := plan0500) (n := 3) (j := 3) (by decide +kernel)
          (checked grid16x2x2 block0500_4_6)
          (checked grid16x2x2 block0500_4_7))))
    (branch_split (p := plan0500) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0500) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0500) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0500) (n := 4) (j := 8) (by decide +kernel)
            (checked grid16x2x2 block0500_5_16)
            (checked grid16x2x2 block0500_5_17))
          (branch_split (p := plan0500) (n := 4) (j := 9) (by decide +kernel)
            (checked grid16x2x2 block0500_5_18)
            (checked grid16x2x2 block0500_5_19)))
        (branch_split (p := plan0500) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0500) (n := 4) (j := 10) (by decide +kernel)
            (checked grid16x2x2 block0500_5_20)
            (checked grid16x2x2 block0500_5_21))
          (branch_split (p := plan0500) (n := 4) (j := 11) (by decide +kernel)
            (checked grid16x2x2 block0500_5_22)
            (checked grid16x2x2 block0500_5_23))))
      (branch_split (p := plan0500) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0500) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0500) (n := 4) (j := 12) (by decide +kernel)
            (checked grid16x2x2 block0500_5_24)
            (checked grid16x2x2 block0500_5_25))
          (branch_split (p := plan0500) (n := 4) (j := 13) (by decide +kernel)
            (checked grid16x2x2 block0500_5_26)
            (checked grid16x2x2 block0500_5_27)))
        (branch_split (p := plan0500) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0500) (n := 4) (j := 14) (by decide +kernel)
            (checked grid16x2x2 block0500_5_28)
            (checked grid16x2x2 block0500_5_29))
          (branch_split (p := plan0500) (n := 4) (j := 15) (by decide +kernel)
            (checked grid16x2x2 block0500_5_30)
            (checked grid16x2x2 block0500_5_31))))))

theorem solved0501 : Job ⟨16,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0501) (branch_split (p := plan0501) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0501) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0501) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0501) (n := 3) (j := 0) (by decide +kernel)
          (checked grid16x2x2 block0501_4_0)
          (checked grid16x2x2 block0501_4_1))
        (branch_split (p := plan0501) (n := 3) (j := 1) (by decide +kernel)
          (checked grid16x2x2 block0501_4_2)
          (checked grid16x2x2 block0501_4_3)))
      (branch_split (p := plan0501) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0501) (n := 3) (j := 2) (by decide +kernel)
          (checked grid16x2x2 block0501_4_4)
          (checked grid16x2x2 block0501_4_5))
        (branch_split (p := plan0501) (n := 3) (j := 3) (by decide +kernel)
          (checked grid16x2x2 block0501_4_6)
          (checked grid16x2x2 block0501_4_7))))
    (branch_split (p := plan0501) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0501) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0501) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0501) (n := 4) (j := 8) (by decide +kernel)
            (checked grid16x2x2 block0501_5_16)
            (checked grid16x2x2 block0501_5_17))
          (branch_split (p := plan0501) (n := 4) (j := 9) (by decide +kernel)
            (checked grid16x2x2 block0501_5_18)
            (checked grid16x2x2 block0501_5_19)))
        (branch_split (p := plan0501) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0501) (n := 4) (j := 10) (by decide +kernel)
            (checked grid16x2x2 block0501_5_20)
            (checked grid16x2x2 block0501_5_21))
          (branch_split (p := plan0501) (n := 4) (j := 11) (by decide +kernel)
            (checked grid16x2x2 block0501_5_22)
            (checked grid16x2x2 block0501_5_23))))
      (branch_split (p := plan0501) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0501) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0501) (n := 4) (j := 12) (by decide +kernel)
            (checked grid16x2x2 block0501_5_24)
            (checked grid16x2x2 block0501_5_25))
          (branch_split (p := plan0501) (n := 4) (j := 13) (by decide +kernel)
            (checked grid16x2x2 block0501_5_26)
            (checked grid16x2x2 block0501_5_27)))
        (branch_split (p := plan0501) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0501) (n := 4) (j := 14) (by decide +kernel)
            (checked grid16x2x2 block0501_5_28)
            (checked grid16x2x2 block0501_5_29))
          (branch_split (p := plan0501) (n := 4) (j := 15) (by decide +kernel)
            (checked grid16x2x2 block0501_5_30)
            (checked grid16x2x2 block0501_5_31))))))

theorem solved0111 : Job ⟨16,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0111) (checked grid16x2x2 block0111_0_0)

theorem solved0172 : Job ⟨16,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0172) (branch_split (p := plan0172) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0172_1_0)
    (branch_split (p := plan0172) (n := 1) (j := 1) (by decide +kernel)
      (checked grid16x2x2 block0172_2_2)
      (checked grid16x2x2 block0172_2_3)))

theorem solved0502 : Job ⟨16,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan0502) (checked grid16x2x2 block0502_0_0)

theorem solved0503 : Job ⟨16,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0503) (checked grid16x2x2 block0503_0_0)

theorem solved0067 : Job ⟨16,2,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0067) (checked grid16x2x2 block0067_0_0)

theorem solved0381 : Job ⟨16,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0381) (branch_split (p := plan0381) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0381_1_0)
    (branch_split (p := plan0381) (n := 1) (j := 1) (by decide +kernel)
      (checked grid16x2x2 block0381_2_2)
      (checked grid16x2x2 block0381_2_3)))

theorem solved0508 : Job ⟨16,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan0508) (checked grid16x2x2 block0508_0_0)

theorem solved0509 : Job ⟨16,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0509) (checked grid16x2x2 block0509_0_0)

theorem solved0042 : Job ⟨16,2,2⟩ ⟨11,2,2⟩ :=
  branch_root (p := plan0042) (checked grid16x2x2 block0042_0_0)

theorem solved0594 : Job ⟨16,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan0594) (branch_split (p := plan0594) (n := 0) (j := 0) (by decide +kernel)
    (checked grid16x2x2 block0594_1_0)
    (branch_split (p := plan0594) (n := 1) (j := 1) (by decide +kernel)
      (checked grid16x2x2 block0594_2_2)
      (checked grid16x2x2 block0594_2_3)))

theorem solved0515 : Job ⟨16,2,2⟩ ⟨12,1,2⟩ :=
  branch_root (p := plan0515) (checked grid16x2x2 block0515_0_0)

theorem solved0516 : Job ⟨16,2,2⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0516) (checked grid16x2x2 block0516_0_0)

theorem solved0025 : Job ⟨16,2,2⟩ ⟨12,2,2⟩ :=
  branch_root (p := plan0025) (checked grid16x2x2 block0025_0_0)

theorem solved0979 : Job ⟨16,2,2⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan0979) (checked grid16x2x2 block0979_0_0)

theorem solved0519 : Job ⟨16,2,2⟩ ⟨13,1,2⟩ :=
  branch_root (p := plan0519) (checked grid16x2x2 block0519_0_0)

theorem solved0520 : Job ⟨16,2,2⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0520) (checked grid16x2x2 block0520_0_0)

theorem solved0014 : Job ⟨16,2,2⟩ ⟨13,2,2⟩ :=
  branch_root (p := plan0014) (checked grid16x2x2 block0014_0_0)

theorem solved1307 : Job ⟨16,2,2⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan1307) (checked grid16x2x2 block1307_0_0)

theorem solved0530 : Job ⟨16,2,2⟩ ⟨14,1,2⟩ :=
  branch_root (p := plan0530) (checked grid16x2x2 block0530_0_0)

theorem solved0531 : Job ⟨16,2,2⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0531) (checked grid16x2x2 block0531_0_0)

theorem solved1705 : Job ⟨16,2,2⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan1705) (checked grid16x2x2 block1705_0_0)

theorem solved0534 : Job ⟨16,2,2⟩ ⟨15,1,2⟩ :=
  branch_root (p := plan0534) (checked grid16x2x2 block0534_0_0)

theorem solved0535 : Job ⟨16,2,2⟩ ⟨15,2,1⟩ :=
  branch_root (p := plan0535) (checked grid16x2x2 block0535_0_0)

theorem solved2095 : Job ⟨16,2,2⟩ ⟨16,1,1⟩ :=
  branch_root (p := plan2095) (checked grid16x2x2 block2095_0_0)

theorem done16x2x2 : Done ⟨16,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨11,2,2⟩,⟨12,1,1⟩,⟨12,1,2⟩,⟨12,2,1⟩,⟨12,2,2⟩,⟨13,1,1⟩,⟨13,1,2⟩,⟨13,2,1⟩,⟨13,2,2⟩,⟨14,1,1⟩,⟨14,1,2⟩,⟨14,2,1⟩,⟨15,1,1⟩,⟨15,1,2⟩,⟨15,2,1⟩,⟨16,1,1⟩]) (by decide +kernel)
    (cons_job solved0541
    (cons_job solved0542
    (cons_job solved1688
    (cons_job solved0009
    (cons_job solved0532
    (cons_job solved0533
    (cons_job solved1303
    (cons_job solved0015
    (cons_job solved0528
    (cons_job solved0529
    (cons_job solved0967
    (cons_job solved0026
    (cons_job solved0517
    (cons_job solved0518
    (cons_job solved0590
    (cons_job solved0043
    (cons_job solved0513
    (cons_job solved0514
    (cons_job solved0377
    (cons_job solved0069
    (cons_job solved0506
    (cons_job solved0507
    (cons_job solved0169
    (cons_job solved0116
    (cons_job solved0500
    (cons_job solved0501
    (cons_job solved0111
    (cons_job solved0172
    (cons_job solved0502
    (cons_job solved0503
    (cons_job solved0067
    (cons_job solved0381
    (cons_job solved0508
    (cons_job solved0509
    (cons_job solved0042
    (cons_job solved0594
    (cons_job solved0515
    (cons_job solved0516
    (cons_job solved0025
    (cons_job solved0979
    (cons_job solved0519
    (cons_job solved0520
    (cons_job solved0014
    (cons_job solved1307
    (cons_job solved0530
    (cons_job solved0531
    (cons_job solved1705
    (cons_job solved0534
    (cons_job solved0535
    (cons_job solved2095
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
