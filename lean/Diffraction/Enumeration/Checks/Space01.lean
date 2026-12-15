import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0170
import Diffraction.Enumeration.Checks.Batch0171
import Diffraction.Enumeration.Checks.Batch0172
import Diffraction.Enumeration.Checks.Batch0173
import Diffraction.Enumeration.Checks.Batch0174
import Diffraction.Enumeration.Checks.Batch0175
import Diffraction.Enumeration.Checks.Batch0176
import Diffraction.Enumeration.Checks.Batch0177
import Diffraction.Enumeration.Checks.Batch0178
import Diffraction.Enumeration.Checks.Batch0179
import Diffraction.Enumeration.Checks.Batch0180
import Diffraction.Enumeration.Checks.Batch0181
import Diffraction.Enumeration.Checks.Batch0182
import Diffraction.Enumeration.Checks.Batch0183
import Diffraction.Enumeration.Checks.Batch0184
import Diffraction.Enumeration.Checks.Batch0185
import Diffraction.Enumeration.Checks.Batch0186
import Diffraction.Enumeration.Checks.Batch0187

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved1555 : Job ⟨4,5,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1555) (checked grid4x5x3 block1555_0_0)

theorem solved2356 : Job ⟨4,5,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2356) (checked grid4x5x3 block2356_0_0)

theorem solved0996 : Job ⟨4,5,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0996) (checked grid4x5x3 block0996_0_0)

theorem solved1347 : Job ⟨4,5,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1347) (checked grid4x5x3 block1347_0_0)

theorem solved1948 : Job ⟨4,5,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1948) (checked grid4x5x3 block1948_0_0)

theorem solved1516 : Job ⟨4,5,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1516) (checked grid4x5x3 block1516_0_0)

theorem solved1348 : Job ⟨4,5,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1348) (branch_split (p := plan1348) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x5x3 block1348_1_0)
    (checked grid4x5x3 block1348_1_1))

theorem solved1481 : Job ⟨4,5,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1481) (checked grid4x5x3 block1481_0_0)

theorem solved1978 : Job ⟨4,5,3⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1978) (checked grid4x5x3 block1978_0_0)

theorem solved1349 : Job ⟨4,5,3⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1349) (checked grid4x5x3 block1349_0_0)

theorem solved0969 : Job ⟨4,5,3⟩ ⟨3,4,3⟩ :=
  branch_root (p := plan0969) (checked grid4x5x3 block0969_0_0)

theorem solved2346 : Job ⟨4,5,3⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2346) (checked grid4x5x3 block2346_0_0)

theorem solved1534 : Job ⟨4,5,3⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan1534) (checked grid4x5x3 block1534_0_0)

theorem solved2235 : Job ⟨4,5,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2235) (checked grid4x5x3 block2235_0_0)

theorem solved2357 : Job ⟨4,5,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2357) (checked grid4x5x3 block2357_0_0)

theorem solved2498 : Job ⟨4,5,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2498) (checked grid4x5x3 block2498_0_0)

theorem solved2182 : Job ⟨4,5,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2182) (checked grid4x5x3 block2182_0_0)

theorem solved1979 : Job ⟨4,5,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1979) (checked grid4x5x3 block1979_0_0)

theorem solved1797 : Job ⟨4,5,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1797) (checked grid4x5x3 block1797_0_0)

theorem solved2151 : Job ⟨4,5,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2151) (checked grid4x5x3 block2151_0_0)

theorem solved1517 : Job ⟨4,5,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1517) (checked grid4x5x3 block1517_0_0)

theorem solved2183 : Job ⟨4,5,3⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2183) (checked grid4x5x3 block2183_0_0)

theorem solved0997 : Job ⟨4,5,3⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0997) (checked grid4x5x3 block0997_0_0)

theorem done4x5x3 : Done ⟨4,5,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,4,3⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩]) (by decide +kernel)
    (cons_job solved1555
    (cons_job solved2356
    (cons_job solved0996
    (cons_job solved1347
    (cons_job solved1948
    (cons_job solved1516
    (cons_job solved1348
    (cons_job solved1481
    (cons_job solved1978
    (cons_job solved1349
    (cons_job solved0969
    (cons_job solved2346
    (cons_job solved1534
    (cons_job solved2235
    (cons_job solved2357
    (cons_job solved2498
    (cons_job solved2182
    (cons_job solved1979
    (cons_job solved1797
    (cons_job solved2151
    (cons_job solved1517
    (cons_job solved2183
    (cons_job solved0997
    (nil_jobs _))))))))))))))))))))))))

theorem solved1011 : Job ⟨5,4,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1011) (checked grid5x4x3 block1011_0_0)

theorem solved2204 : Job ⟨5,4,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2204) (checked grid5x4x3 block2204_0_0)

theorem solved0602 : Job ⟨5,4,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0602) (branch_split (p := plan0602) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x4x3 block0602_1_0)
    (checked grid5x4x3 block0602_1_1))

theorem solved1130 : Job ⟨5,4,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1130) (branch_split (p := plan1130) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1130) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1130) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan1130) (n := 3) (j := 0) (by decide +kernel)
          (checked grid5x4x3 block1130_4_0)
          (checked grid5x4x3 block1130_4_1))
        (branch_split (p := plan1130) (n := 3) (j := 1) (by decide +kernel)
          (checked grid5x4x3 block1130_4_2)
          (checked grid5x4x3 block1130_4_3)))
      (branch_split (p := plan1130) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1130) (n := 3) (j := 2) (by decide +kernel)
          (checked grid5x4x3 block1130_4_4)
          (checked grid5x4x3 block1130_4_5))
        (branch_split (p := plan1130) (n := 3) (j := 3) (by decide +kernel)
          (checked grid5x4x3 block1130_4_6)
          (checked grid5x4x3 block1130_4_7))))
    (branch_split (p := plan1130) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1130) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1130) (n := 3) (j := 4) (by decide +kernel)
          (checked grid5x4x3 block1130_4_8)
          (checked grid5x4x3 block1130_4_9))
        (branch_split (p := plan1130) (n := 3) (j := 5) (by decide +kernel)
          (checked grid5x4x3 block1130_4_10)
          (checked grid5x4x3 block1130_4_11)))
      (branch_split (p := plan1130) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1130) (n := 3) (j := 6) (by decide +kernel)
          (checked grid5x4x3 block1130_4_12)
          (checked grid5x4x3 block1130_4_13))
        (branch_split (p := plan1130) (n := 3) (j := 7) (by decide +kernel)
          (checked grid5x4x3 block1130_4_14)
          (checked grid5x4x3 block1130_4_15)))))

theorem solved1826 : Job ⟨5,4,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1826) (checked grid5x4x3 block1826_0_0)

theorem solved1520 : Job ⟨5,4,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1520) (checked grid5x4x3 block1520_0_0)

theorem solved1359 : Job ⟨5,4,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1359) (branch_split (p := plan1359) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1359) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x4x3 block1359_2_0)
      (checked grid5x4x3 block1359_2_1))
    (branch_split (p := plan1359) (n := 1) (j := 1) (by decide +kernel)
      (checked grid5x4x3 block1359_2_2)
      (checked grid5x4x3 block1359_2_3)))

theorem solved1482 : Job ⟨5,4,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1482) (checked grid5x4x3 block1482_0_0)

theorem solved2253 : Job ⟨5,4,3⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2253) (checked grid5x4x3 block2253_0_0)

theorem solved1751 : Job ⟨5,4,3⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1751) (checked grid5x4x3 block1751_0_0)

theorem solved1116 : Job ⟨5,4,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1116) (checked grid5x4x3 block1116_0_0)

theorem solved1769 : Job ⟨5,4,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1769) (checked grid5x4x3 block1769_0_0)

theorem solved2254 : Job ⟨5,4,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2254) (checked grid5x4x3 block2254_0_0)

theorem solved1521 : Job ⟨5,4,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1521) (checked grid5x4x3 block1521_0_0)

theorem solved1360 : Job ⟨5,4,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1360) (branch_split (p := plan1360) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1360) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x4x3 block1360_2_0)
      (checked grid5x4x3 block1360_2_1))
    (branch_split (p := plan1360) (n := 1) (j := 1) (by decide +kernel)
      (checked grid5x4x3 block1360_2_2)
      (checked grid5x4x3 block1360_2_3)))

theorem solved1497 : Job ⟨5,4,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1497) (checked grid5x4x3 block1497_0_0)

theorem solved1840 : Job ⟨5,4,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1840) (checked grid5x4x3 block1840_0_0)

theorem solved1131 : Job ⟨5,4,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1131) (branch_split (p := plan1131) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x4x3 block1131_1_0)
    (checked grid5x4x3 block1131_1_1))

theorem solved0592 : Job ⟨5,4,3⟩ ⟨4,3,3⟩ :=
  branch_root (p := plan0592) (checked grid5x4x3 block0592_0_0)

theorem solved2188 : Job ⟨5,4,3⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2188) (checked grid5x4x3 block2188_0_0)

theorem solved1000 : Job ⟨5,4,3⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan1000) (checked grid5x4x3 block1000_0_0)

theorem solved2390 : Job ⟨5,4,3⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2390) (checked grid5x4x3 block2390_0_0)

theorem solved2337 : Job ⟨5,4,3⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2337) (checked grid5x4x3 block2337_0_0)

theorem solved2391 : Job ⟨5,4,3⟩ ⟨5,1,3⟩ :=
  branch_root (p := plan2391) (checked grid5x4x3 block2391_0_0)

theorem solved2255 : Job ⟨5,4,3⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2255) (checked grid5x4x3 block2255_0_0)

theorem solved1770 : Job ⟨5,4,3⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1770) (checked grid5x4x3 block1770_0_0)

theorem solved2205 : Job ⟨5,4,3⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2205) (checked grid5x4x3 block2205_0_0)

theorem solved1012 : Job ⟨5,4,3⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan1012) (checked grid5x4x3 block1012_0_0)

theorem done5x4x3 : Done ⟨5,4,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,1,3⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩]) (by decide +kernel)
    (cons_job solved1011
    (cons_job solved2204
    (cons_job solved0602
    (cons_job solved1130
    (cons_job solved1826
    (cons_job solved1520
    (cons_job solved1359
    (cons_job solved1482
    (cons_job solved2253
    (cons_job solved1751
    (cons_job solved1116
    (cons_job solved1769
    (cons_job solved2254
    (cons_job solved1521
    (cons_job solved1360
    (cons_job solved1497
    (cons_job solved1840
    (cons_job solved1131
    (cons_job solved0592
    (cons_job solved2188
    (cons_job solved1000
    (cons_job solved2390
    (cons_job solved2337
    (cons_job solved2391
    (cons_job solved2255
    (cons_job solved1770
    (cons_job solved2205
    (cons_job solved1012
    (nil_jobs _)))))))))))))))))))))))))))))

theorem solved1790 : Job ⟨5,6,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1790) (checked grid5x6x2 block1790_0_0)

theorem solved0371 : Job ⟨5,6,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0371) (branch_split (p := plan0371) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0371) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x6x2 block0371_2_0)
      (checked grid5x6x2 block0371_2_1))
    (branch_split (p := plan0371) (n := 1) (j := 1) (by decide +kernel)
      (checked grid5x6x2 block0371_2_2)
      (checked grid5x6x2 block0371_2_3)))

theorem solved1580 : Job ⟨5,6,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1580) (checked grid5x6x2 block1580_0_0)

theorem solved0721 : Job ⟨5,6,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0721) (branch_split (p := plan0721) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0721) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x6x2 block0721_2_0)
      (checked grid5x6x2 block0721_2_1))
    (checked grid5x6x2 block0721_1_1))

theorem solved1419 : Job ⟨5,6,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1419) (checked grid5x6x2 block1419_0_0)

theorem solved1218 : Job ⟨5,6,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1218) (branch_split (p := plan1218) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x6x2 block1218_1_0)
    (checked grid5x6x2 block1218_1_1))

theorem solved1296 : Job ⟨5,6,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1296) (checked grid5x6x2 block1296_0_0)

theorem solved1693 : Job ⟨5,6,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1693) (checked grid5x6x2 block1693_0_0)

theorem solved1188 : Job ⟨5,6,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan1188) (checked grid5x6x2 block1188_0_0)

theorem solved2207 : Job ⟨5,6,2⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2207) (checked grid5x6x2 block2207_0_0)

theorem solved1117 : Job ⟨5,6,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1117) (checked grid5x6x2 block1117_0_0)

theorem solved2217 : Job ⟨5,6,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2217) (checked grid5x6x2 block2217_0_0)

theorem solved1229 : Job ⟨5,6,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1229) (checked grid5x6x2 block1229_0_0)

theorem solved1682 : Job ⟨5,6,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1682) (checked grid5x6x2 block1682_0_0)

theorem solved1300 : Job ⟨5,6,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1300) (checked grid5x6x2 block1300_0_0)

theorem solved1190 : Job ⟨5,6,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1190) (checked grid5x6x2 block1190_0_0)

theorem solved1436 : Job ⟨5,6,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1436) (branch_split (p := plan1436) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x6x2 block1436_1_0)
    (checked grid5x6x2 block1436_1_1))

theorem solved0687 : Job ⟨5,6,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0687) (checked grid5x6x2 block0687_0_0)

theorem solved1582 : Job ⟨5,6,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1582) (checked grid5x6x2 block1582_0_0)

theorem solved0339 : Job ⟨5,6,2⟩ ⟨4,5,2⟩ :=
  branch_root (p := plan0339) (checked grid5x6x2 block0339_0_0)

theorem solved1782 : Job ⟨5,6,2⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1782) (checked grid5x6x2 block1782_0_0)

theorem solved2392 : Job ⟨5,6,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2392) (checked grid5x6x2 block2392_0_0)

theorem solved2492 : Job ⟨5,6,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2492) (checked grid5x6x2 block2492_0_0)

theorem solved2158 : Job ⟨5,6,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2158) (checked grid5x6x2 block2158_0_0)

theorem solved1879 : Job ⟨5,6,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1879) (checked grid5x6x2 block1879_0_0)

theorem solved1995 : Job ⟨5,6,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1995) (checked grid5x6x2 block1995_0_0)

theorem solved1031 : Job ⟨5,6,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan1031) (checked grid5x6x2 block1031_0_0)

theorem solved1771 : Job ⟨5,6,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1771) (checked grid5x6x2 block1771_0_0)

theorem solved1543 : Job ⟨5,6,2⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1543) (checked grid5x6x2 block1543_0_0)

theorem done5x6x2 : Done ⟨5,6,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,5,2⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨5,4,1⟩,⟨5,5,1⟩]) (by decide +kernel)
    (cons_job solved1790
    (cons_job solved0371
    (cons_job solved1580
    (cons_job solved0721
    (cons_job solved1419
    (cons_job solved1218
    (cons_job solved1296
    (cons_job solved1693
    (cons_job solved1188
    (cons_job solved2207
    (cons_job solved1117
    (cons_job solved2217
    (cons_job solved1229
    (cons_job solved1682
    (cons_job solved1300
    (cons_job solved1190
    (cons_job solved1436
    (cons_job solved0687
    (cons_job solved1582
    (cons_job solved0339
    (cons_job solved1782
    (cons_job solved2392
    (cons_job solved2492
    (cons_job solved2158
    (cons_job solved1879
    (cons_job solved1995
    (cons_job solved1031
    (cons_job solved1771
    (cons_job solved1543
    (nil_jobs _))))))))))))))))))))))))))))))

theorem solved1557 : Job ⟨6,5,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1557) (checked grid6x5x2 block1557_0_0)

theorem solved0251 : Job ⟨6,5,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0251) (branch_split (p := plan0251) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0251) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0251) (n := 2) (j := 0) (by decide +kernel)
        (checked grid6x5x2 block0251_3_0)
        (branch_split (p := plan0251) (n := 3) (j := 1) (by decide +kernel)
          (checked grid6x5x2 block0251_4_2)
          (branch_split (p := plan0251) (n := 4) (j := 3) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 6) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 12) (by decide +kernel)
              (branch_split (p := plan0251) (n := 7) (j := 24) (by decide +kernel)
              (checked grid6x5x2 block0251_8_48)
              (checked grid6x5x2 block0251_8_49))
              (checked grid6x5x2 block0251_7_25))
              (checked grid6x5x2 block0251_6_13))
            (branch_split (p := plan0251) (n := 5) (j := 7) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 14) (by decide +kernel)
              (checked grid6x5x2 block0251_7_28)
              (checked grid6x5x2 block0251_7_29))
              (checked grid6x5x2 block0251_6_15)))))
      (branch_split (p := plan0251) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x5x2 block0251_3_2)
        (branch_split (p := plan0251) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0251) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 12) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 24) (by decide +kernel)
              (checked grid6x5x2 block0251_7_48)
              (checked grid6x5x2 block0251_7_49))
              (checked grid6x5x2 block0251_6_25))
            (branch_split (p := plan0251) (n := 5) (j := 13) (by decide +kernel)
              (checked grid6x5x2 block0251_6_26)
              (checked grid6x5x2 block0251_6_27)))
          (checked grid6x5x2 block0251_4_7))))
    (branch_split (p := plan0251) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0251) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0251) (n := 3) (j := 4) (by decide +kernel)
          (checked grid6x5x2 block0251_4_8)
          (branch_split (p := plan0251) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 18) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 36) (by decide +kernel)
              (checked grid6x5x2 block0251_7_72)
              (checked grid6x5x2 block0251_7_73))
              (checked grid6x5x2 block0251_6_37))
            (branch_split (p := plan0251) (n := 5) (j := 19) (by decide +kernel)
              (checked grid6x5x2 block0251_6_38)
              (checked grid6x5x2 block0251_6_39))))
        (branch_split (p := plan0251) (n := 3) (j := 5) (by decide +kernel)
          (checked grid6x5x2 block0251_4_10)
          (branch_split (p := plan0251) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 22) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 44) (by decide +kernel)
              (checked grid6x5x2 block0251_7_88)
              (checked grid6x5x2 block0251_7_89))
              (checked grid6x5x2 block0251_6_45))
            (branch_split (p := plan0251) (n := 5) (j := 23) (by decide +kernel)
              (checked grid6x5x2 block0251_6_46)
              (checked grid6x5x2 block0251_6_47)))))
      (branch_split (p := plan0251) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0251) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0251) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 24) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 48) (by decide +kernel)
              (branch_split (p := plan0251) (n := 7) (j := 96) (by decide +kernel)
              (checked grid6x5x2 block0251_8_192)
              (checked grid6x5x2 block0251_8_193))
              (checked grid6x5x2 block0251_7_97))
              (branch_split (p := plan0251) (n := 6) (j := 49) (by decide +kernel)
              (checked grid6x5x2 block0251_7_98)
              (checked grid6x5x2 block0251_7_99)))
            (branch_split (p := plan0251) (n := 5) (j := 25) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 50) (by decide +kernel)
              (checked grid6x5x2 block0251_7_100)
              (checked grid6x5x2 block0251_7_101))
              (checked grid6x5x2 block0251_6_51)))
          (checked grid6x5x2 block0251_4_13))
        (branch_split (p := plan0251) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0251) (n := 4) (j := 14) (by decide +kernel)
            (branch_split (p := plan0251) (n := 5) (j := 28) (by decide +kernel)
              (branch_split (p := plan0251) (n := 6) (j := 56) (by decide +kernel)
              (checked grid6x5x2 block0251_7_112)
              (checked grid6x5x2 block0251_7_113))
              (checked grid6x5x2 block0251_6_57))
            (branch_split (p := plan0251) (n := 5) (j := 29) (by decide +kernel)
              (checked grid6x5x2 block0251_6_58)
              (checked grid6x5x2 block0251_6_59)))
          (checked grid6x5x2 block0251_4_15)))))

theorem solved1416 : Job ⟨6,5,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1416) (branch_split (p := plan1416) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x5x2 block1416_1_0)
    (branch_split (p := plan1416) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x5x2 block1416_2_2)
      (checked grid6x5x2 block1416_2_3)))

theorem solved0723 : Job ⟨6,5,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0723) (branch_split (p := plan0723) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0723) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x5x2 block0723_2_0)
      (checked grid6x5x2 block0723_2_1))
    (branch_split (p := plan0723) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x5x2 block0723_2_2)
      (branch_split (p := plan0723) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x5x2 block0723_3_6)
        (checked grid6x5x2 block0723_3_7))))

theorem solved1420 : Job ⟨6,5,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1420) (checked grid6x5x2 block1420_0_0)

theorem solved1464 : Job ⟨6,5,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1464) (checked grid6x5x2 block1464_0_0)

theorem solved1425 : Job ⟨6,5,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1425) (checked grid6x5x2 block1425_0_0)

theorem solved2174 : Job ⟨6,5,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2174) (checked grid6x5x2 block2174_0_0)

theorem solved1562 : Job ⟨6,5,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan1562) (checked grid6x5x2 block1562_0_0)

theorem solved0453 : Job ⟨6,5,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0453) (checked grid6x5x2 block0453_0_0)

theorem solved1871 : Job ⟨6,5,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1871) (checked grid6x5x2 block1871_0_0)

theorem solved0724 : Job ⟨6,5,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0724) (branch_split (p := plan0724) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0724) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x5x2 block0724_2_0)
      (checked grid6x5x2 block0724_2_1))
    (branch_split (p := plan0724) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0724) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x5x2 block0724_3_4)
        (checked grid6x5x2 block0724_3_5))
      (checked grid6x5x2 block0724_2_3)))

theorem solved1426 : Job ⟨6,5,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1426) (checked grid6x5x2 block1426_0_0)

theorem solved1081 : Job ⟨6,5,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1081) (branch_split (p := plan1081) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1081) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1081) (n := 2) (j := 0) (by decide +kernel)
        (checked grid6x5x2 block1081_3_0)
        (checked grid6x5x2 block1081_3_1))
      (checked grid6x5x2 block1081_2_1))
    (branch_split (p := plan1081) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1081) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x5x2 block1081_3_4)
        (checked grid6x5x2 block1081_3_5))
      (branch_split (p := plan1081) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x5x2 block1081_3_6)
        (checked grid6x5x2 block1081_3_7))))

theorem solved1075 : Job ⟨6,5,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1075) (checked grid6x5x2 block1075_0_0)

theorem solved1440 : Job ⟨6,5,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1440) (branch_split (p := plan1440) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x5x2 block1440_1_0)
    (branch_split (p := plan1440) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x5x2 block1440_2_2)
      (checked grid6x5x2 block1440_2_3)))

theorem solved0688 : Job ⟨6,5,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0688) (checked grid6x5x2 block0688_0_0)

theorem solved1865 : Job ⟨6,5,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1865) (checked grid6x5x2 block1865_0_0)

theorem solved1563 : Job ⟨6,5,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1563) (checked grid6x5x2 block1563_0_0)

theorem solved2193 : Job ⟨6,5,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2193) (checked grid6x5x2 block2193_0_0)

theorem solved1465 : Job ⟨6,5,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1465) (checked grid6x5x2 block1465_0_0)

theorem solved1441 : Job ⟨6,5,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1441) (checked grid6x5x2 block1441_0_0)

theorem solved1442 : Job ⟨6,5,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1442) (branch_split (p := plan1442) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x5x2 block1442_1_0)
    (checked grid6x5x2 block1442_1_1))

theorem solved0695 : Job ⟨6,5,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0695) (checked grid6x5x2 block0695_0_0)

theorem solved1427 : Job ⟨6,5,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1427) (branch_split (p := plan1427) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1427) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x5x2 block1427_2_0)
      (checked grid6x5x2 block1427_2_1))
    (branch_split (p := plan1427) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x5x2 block1427_2_2)
      (checked grid6x5x2 block1427_2_3)))

theorem solved0223 : Job ⟨6,5,2⟩ ⟨5,4,2⟩ :=
  branch_root (p := plan0223) (branch_split (p := plan0223) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x5x2 block0223_1_0)
    (checked grid6x5x2 block0223_1_1))

theorem solved1545 : Job ⟨6,5,2⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1545) (checked grid6x5x2 block1545_0_0)

theorem solved2433 : Job ⟨6,5,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2433) (checked grid6x5x2 block2433_0_0)

theorem solved2434 : Job ⟨6,5,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2434) (checked grid6x5x2 block2434_0_0)

theorem solved2194 : Job ⟨6,5,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2194) (checked grid6x5x2 block2194_0_0)

theorem solved1564 : Job ⟨6,5,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1564) (checked grid6x5x2 block1564_0_0)

theorem solved1872 : Job ⟨6,5,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1872) (checked grid6x5x2 block1872_0_0)

theorem solved1558 : Job ⟨6,5,2⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1558) (checked grid6x5x2 block1558_0_0)

theorem done6x5x2 : Done ⟨6,5,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨5,4,1⟩,⟨5,4,2⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,4,1⟩]) (by decide +kernel)
    (cons_job solved1557
    (cons_job solved0251
    (cons_job solved1416
    (cons_job solved0723
    (cons_job solved1420
    (cons_job solved1464
    (cons_job solved1425
    (cons_job solved2174
    (cons_job solved1562
    (cons_job solved0453
    (cons_job solved1871
    (cons_job solved0724
    (cons_job solved1426
    (cons_job solved1081
    (cons_job solved1075
    (cons_job solved1440
    (cons_job solved0688
    (cons_job solved1865
    (cons_job solved1563
    (cons_job solved2193
    (cons_job solved1465
    (cons_job solved1441
    (cons_job solved1442
    (cons_job solved0695
    (cons_job solved1427
    (cons_job solved0223
    (cons_job solved1545
    (cons_job solved2433
    (cons_job solved2434
    (cons_job solved2194
    (cons_job solved1564
    (cons_job solved1872
    (cons_job solved1558
    (nil_jobs _))))))))))))))))))))))))))))))))))

theorem solved1547 : Job ⟨7,4,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1547) (checked grid7x4x2 block1547_0_0)

theorem solved0372 : Job ⟨7,4,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0372) (branch_split (p := plan0372) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x4x2 block0372_1_0)
    (branch_split (p := plan0372) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x4x2 block0372_2_2)
      (checked grid7x4x2 block0372_2_3)))

theorem solved1581 : Job ⟨7,4,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1581) (checked grid7x4x2 block1581_0_0)

theorem solved1232 : Job ⟨7,4,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1232) (checked grid7x4x2 block1232_0_0)

theorem solved1677 : Job ⟨7,4,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1677) (checked grid7x4x2 block1677_0_0)

theorem solved2140 : Job ⟨7,4,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2140) (checked grid7x4x2 block2140_0_0)

theorem solved1878 : Job ⟨7,4,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1878) (checked grid7x4x2 block1878_0_0)

theorem solved0297 : Job ⟨7,4,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0297) (checked grid7x4x2 block0297_0_0)

theorem solved1775 : Job ⟨7,4,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1775) (checked grid7x4x2 block1775_0_0)

theorem solved0725 : Job ⟨7,4,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0725) (branch_split (p := plan0725) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x4x2 block0725_1_0)
    (branch_split (p := plan0725) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0725) (n := 2) (j := 2) (by decide +kernel)
        (checked grid7x4x2 block0725_3_4)
        (checked grid7x4x2 block0725_3_5))
      (branch_split (p := plan0725) (n := 2) (j := 3) (by decide +kernel)
        (checked grid7x4x2 block0725_3_6)
        (checked grid7x4x2 block0725_3_7))))

theorem solved1428 : Job ⟨7,4,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1428) (checked grid7x4x2 block1428_0_0)

theorem solved1301 : Job ⟨7,4,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1301) (checked grid7x4x2 block1301_0_0)

theorem solved1192 : Job ⟨7,4,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1192) (checked grid7x4x2 block1192_0_0)

theorem solved1987 : Job ⟨7,4,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1987) (checked grid7x4x2 block1987_0_0)

theorem solved1025 : Job ⟨7,4,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan1025) (checked grid7x4x2 block1025_0_0)

theorem solved1034 : Job ⟨7,4,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1034) (checked grid7x4x2 block1034_0_0)

theorem solved1998 : Job ⟨7,4,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1998) (checked grid7x4x2 block1998_0_0)

theorem solved1220 : Job ⟨7,4,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1220) (branch_split (p := plan1220) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x4x2 block1220_1_0)
    (branch_split (p := plan1220) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x4x2 block1220_2_2)
      (checked grid7x4x2 block1220_2_3)))

theorem solved1297 : Job ⟨7,4,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1297) (checked grid7x4x2 block1297_0_0)

theorem solved1443 : Job ⟨7,4,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1443) (branch_split (p := plan1443) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x4x2 block1443_1_0)
    (checked grid7x4x2 block1443_1_1))

theorem solved0697 : Job ⟨7,4,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0697) (checked grid7x4x2 block0697_0_0)

theorem solved1755 : Job ⟨7,4,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1755) (checked grid7x4x2 block1755_0_0)

theorem solved1880 : Job ⟨7,4,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1880) (checked grid7x4x2 block1880_0_0)

theorem solved2163 : Job ⟨7,4,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2163) (checked grid7x4x2 block2163_0_0)

theorem solved1698 : Job ⟨7,4,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1698) (checked grid7x4x2 block1698_0_0)

theorem solved1206 : Job ⟨7,4,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1206) (checked grid7x4x2 block1206_0_0)

theorem solved1583 : Job ⟨7,4,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1583) (branch_split (p := plan1583) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x4x2 block1583_1_0)
    (checked grid7x4x2 block1583_1_1))

theorem solved0350 : Job ⟨7,4,2⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0350) (checked grid7x4x2 block0350_0_0)

theorem solved1536 : Job ⟨7,4,2⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1536) (checked grid7x4x2 block1536_0_0)

theorem solved2494 : Job ⟨7,4,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2494) (checked grid7x4x2 block2494_0_0)

theorem solved2393 : Job ⟨7,4,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan2393) (checked grid7x4x2 block2393_0_0)

theorem solved2220 : Job ⟨7,4,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2220) (checked grid7x4x2 block2220_0_0)

theorem solved1794 : Job ⟨7,4,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1794) (checked grid7x4x2 block1794_0_0)

theorem done7x4x2 : Done ⟨7,4,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,3,1⟩]) (by decide +kernel)
    (cons_job solved1547
    (cons_job solved0372
    (cons_job solved1581
    (cons_job solved1232
    (cons_job solved1677
    (cons_job solved2140
    (cons_job solved1878
    (cons_job solved0297
    (cons_job solved1775
    (cons_job solved0725
    (cons_job solved1428
    (cons_job solved1301
    (cons_job solved1192
    (cons_job solved1987
    (cons_job solved1025
    (cons_job solved1034
    (cons_job solved1998
    (cons_job solved1220
    (cons_job solved1297
    (cons_job solved1443
    (cons_job solved0697
    (cons_job solved1755
    (cons_job solved1880
    (cons_job solved2163
    (cons_job solved1698
    (cons_job solved1206
    (cons_job solved1583
    (cons_job solved0350
    (cons_job solved1536
    (cons_job solved2494
    (cons_job solved2393
    (cons_job solved2220
    (cons_job solved1794
    (nil_jobs _))))))))))))))))))))))))))))))))))

theorem solved1003 : Job ⟨10,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1003) (checked grid10x3x2 block1003_0_0)

theorem solved0252 : Job ⟨10,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0252) (checked grid10x3x2 block0252_0_0)

theorem solved1417 : Job ⟨10,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1417) (branch_split (p := plan1417) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block1417_1_0)
    (checked grid10x3x2 block1417_1_1))

theorem solved1728 : Job ⟨10,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1728) (checked grid10x3x2 block1728_0_0)

theorem solved2000 : Job ⟨10,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2000) (checked grid10x3x2 block2000_0_0)

theorem solved0051 : Job ⟨10,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0051) (branch_split (p := plan0051) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block0051_1_0)
    (branch_split (p := plan0051) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0051) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x3x2 block0051_3_4)
        (branch_split (p := plan0051) (n := 3) (j := 5) (by decide +kernel)
          (checked grid10x3x2 block0051_4_10)
          (checked grid10x3x2 block0051_4_11)))
      (branch_split (p := plan0051) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0051) (n := 3) (j := 6) (by decide +kernel)
          (checked grid10x3x2 block0051_4_12)
          (checked grid10x3x2 block0051_4_13))
        (checked grid10x3x2 block0051_3_7))))

theorem solved1098 : Job ⟨10,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1098) (checked grid10x3x2 block1098_0_0)

theorem solved0365 : Job ⟨10,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0365) (checked grid10x3x2 block0365_0_0)

theorem solved1185 : Job ⟨10,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1185) (checked grid10x3x2 block1185_0_0)

theorem solved1590 : Job ⟨10,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1590) (checked grid10x3x2 block1590_0_0)

theorem solved1324 : Job ⟨10,3,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1324) (checked grid10x3x2 block1324_0_0)

theorem solved0124 : Job ⟨10,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0124) (checked grid10x3x2 block0124_0_0)

theorem solved1254 : Job ⟨10,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1254) (checked grid10x3x2 block1254_0_0)

theorem solved0527 : Job ⟨10,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0527) (branch_split (p := plan0527) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block0527_1_0)
    (branch_split (p := plan0527) (n := 1) (j := 1) (by decide +kernel)
      (checked grid10x3x2 block0527_2_2)
      (checked grid10x3x2 block0527_2_3)))

theorem solved0921 : Job ⟨10,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0921) (checked grid10x3x2 block0921_0_0)

theorem solved1455 : Job ⟨10,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1455) (checked grid10x3x2 block1455_0_0)

theorem solved0764 : Job ⟨10,3,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0764) (checked grid10x3x2 block0764_0_0)

theorem solved0296 : Job ⟨10,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0296) (checked grid10x3x2 block0296_0_0)

theorem solved1309 : Job ⟨10,3,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1309) (checked grid10x3x2 block1309_0_0)

theorem solved0707 : Job ⟨10,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0707) (branch_split (p := plan0707) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block0707_1_0)
    (branch_split (p := plan0707) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0707) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x3x2 block0707_3_4)
        (checked grid10x3x2 block0707_3_5))
      (branch_split (p := plan0707) (n := 2) (j := 3) (by decide +kernel)
        (checked grid10x3x2 block0707_3_6)
        (checked grid10x3x2 block0707_3_7))))

theorem solved0689 : Job ⟨10,3,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0689) (checked grid10x3x2 block0689_0_0)

theorem solved1305 : Job ⟨10,3,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1305) (checked grid10x3x2 block1305_0_0)

theorem solved0291 : Job ⟨10,3,2⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0291) (checked grid10x3x2 block0291_0_0)

theorem solved0769 : Job ⟨10,3,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0769) (checked grid10x3x2 block0769_0_0)

theorem solved1473 : Job ⟨10,3,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1473) (checked grid10x3x2 block1473_0_0)

theorem solved0935 : Job ⟨10,3,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0935) (branch_split (p := plan0935) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block0935_1_0)
    (branch_split (p := plan0935) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0935) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x3x2 block0935_3_4)
        (checked grid10x3x2 block0935_3_5))
      (branch_split (p := plan0935) (n := 2) (j := 3) (by decide +kernel)
        (checked grid10x3x2 block0935_3_6)
        (checked grid10x3x2 block0935_3_7))))

theorem solved0511 : Job ⟨10,3,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0511) (checked grid10x3x2 block0511_0_0)

theorem solved1241 : Job ⟨10,3,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1241) (checked grid10x3x2 block1241_0_0)

theorem solved0122 : Job ⟨10,3,2⟩ ⟨7,3,2⟩ :=
  branch_root (p := plan0122) (checked grid10x3x2 block0122_0_0)

theorem solved1331 : Job ⟨10,3,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1331) (checked grid10x3x2 block1331_0_0)

theorem solved1586 : Job ⟨10,3,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1586) (checked grid10x3x2 block1586_0_0)

theorem solved1195 : Job ⟨10,3,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1195) (branch_split (p := plan1195) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1195) (n := 1) (j := 0) (by decide +kernel)
      (checked grid10x3x2 block1195_2_0)
      (checked grid10x3x2 block1195_2_1))
    (branch_split (p := plan1195) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1195) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x3x2 block1195_3_4)
        (checked grid10x3x2 block1195_3_5))
      (branch_split (p := plan1195) (n := 2) (j := 3) (by decide +kernel)
        (checked grid10x3x2 block1195_3_6)
        (checked grid10x3x2 block1195_3_7))))

theorem solved0353 : Job ⟨10,3,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0353) (checked grid10x3x2 block0353_0_0)

theorem solved1094 : Job ⟨10,3,2⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1094) (checked grid10x3x2 block1094_0_0)

theorem solved2009 : Job ⟨10,3,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2009) (checked grid10x3x2 block2009_0_0)

theorem solved1709 : Job ⟨10,3,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1709) (checked grid10x3x2 block1709_0_0)

theorem solved1430 : Job ⟨10,3,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1430) (branch_split (p := plan1430) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x3x2 block1430_1_0)
    (branch_split (p := plan1430) (n := 1) (j := 1) (by decide +kernel)
      (checked grid10x3x2 block1430_2_2)
      (checked grid10x3x2 block1430_2_3)))

theorem solved0236 : Job ⟨10,3,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0236) (checked grid10x3x2 block0236_0_0)

theorem solved0992 : Job ⟨10,3,2⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0992) (checked grid10x3x2 block0992_0_0)

theorem solved2430 : Job ⟨10,3,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2430) (checked grid10x3x2 block2430_0_0)

theorem solved1801 : Job ⟨10,3,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1801) (checked grid10x3x2 block1801_0_0)

theorem done10x3x2 : Done ⟨10,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨7,3,1⟩,⟨7,3,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩]) (by decide +kernel)
    (cons_job solved1003
    (cons_job solved0252
    (cons_job solved1417
    (cons_job solved1728
    (cons_job solved2000
    (cons_job solved0051
    (cons_job solved1098
    (cons_job solved0365
    (cons_job solved1185
    (cons_job solved1590
    (cons_job solved1324
    (cons_job solved0124
    (cons_job solved1254
    (cons_job solved0527
    (cons_job solved0921
    (cons_job solved1455
    (cons_job solved0764
    (cons_job solved0296
    (cons_job solved1309
    (cons_job solved0707
    (cons_job solved0689
    (cons_job solved1305
    (cons_job solved0291
    (cons_job solved0769
    (cons_job solved1473
    (cons_job solved0935
    (cons_job solved0511
    (cons_job solved1241
    (cons_job solved0122
    (cons_job solved1331
    (cons_job solved1586
    (cons_job solved1195
    (cons_job solved0353
    (cons_job solved1094
    (cons_job solved2009
    (cons_job solved1709
    (cons_job solved1430
    (cons_job solved0236
    (cons_job solved0992
    (cons_job solved2430
    (cons_job solved1801
    (nil_jobs _))))))))))))))))))))))))))))))))))))))))))

theorem solved0977 : Job ⟨14,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0977) (checked grid14x2x2 block0977_0_0)

theorem solved0978 : Job ⟨14,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0978) (checked grid14x2x2 block0978_0_0)

theorem solved1946 : Job ⟨14,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1946) (checked grid14x2x2 block1946_0_0)

theorem solved0035 : Job ⟨14,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0035) (checked grid14x2x2 block0035_0_0)

theorem solved0963 : Job ⟨14,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0963) (checked grid14x2x2 block0963_0_0)

theorem solved0964 : Job ⟨14,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0964) (checked grid14x2x2 block0964_0_0)

theorem solved1592 : Job ⟨14,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1592) (checked grid14x2x2 block1592_0_0)

theorem solved0063 : Job ⟨14,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0063) (checked grid14x2x2 block0063_0_0)

theorem solved0957 : Job ⟨14,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan0957) (checked grid14x2x2 block0957_0_0)

theorem solved0958 : Job ⟨14,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0958) (checked grid14x2x2 block0958_0_0)

theorem solved1244 : Job ⟨14,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1244) (checked grid14x2x2 block1244_0_0)

theorem solved0093 : Job ⟨14,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0093) (checked grid14x2x2 block0093_0_0)

theorem solved0945 : Job ⟨14,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan0945) (checked grid14x2x2 block0945_0_0)

theorem solved0946 : Job ⟨14,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0946) (checked grid14x2x2 block0946_0_0)

theorem solved0807 : Job ⟨14,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0807) (checked grid14x2x2 block0807_0_0)

theorem solved0164 : Job ⟨14,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0164) (checked grid14x2x2 block0164_0_0)

theorem solved0938 : Job ⟨14,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan0938) (branch_split (p := plan0938) (n := 0) (j := 0) (by decide +kernel)
    (checked grid14x2x2 block0938_1_0)
    (checked grid14x2x2 block0938_1_1))

theorem solved0939 : Job ⟨14,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0939) (branch_split (p := plan0939) (n := 0) (j := 0) (by decide +kernel)
    (checked grid14x2x2 block0939_1_0)
    (checked grid14x2x2 block0939_1_1))

theorem solved0552 : Job ⟨14,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0552) (checked grid14x2x2 block0552_0_0)

theorem solved0289 : Job ⟨14,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0289) (checked grid14x2x2 block0289_0_0)

theorem solved0923 : Job ⟨14,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan0923) (branch_split (p := plan0923) (n := 0) (j := 0) (by decide +kernel)
    (checked grid14x2x2 block0923_1_0)
    (branch_split (p := plan0923) (n := 1) (j := 1) (by decide +kernel)
      (checked grid14x2x2 block0923_2_2)
      (checked grid14x2x2 block0923_2_3)))

theorem solved0924 : Job ⟨14,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0924) (branch_split (p := plan0924) (n := 0) (j := 0) (by decide +kernel)
    (checked grid14x2x2 block0924_1_0)
    (branch_split (p := plan0924) (n := 1) (j := 1) (by decide +kernel)
      (checked grid14x2x2 block0924_2_2)
      (checked grid14x2x2 block0924_2_3)))

theorem solved0287 : Job ⟨14,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0287) (checked grid14x2x2 block0287_0_0)

theorem solved0555 : Job ⟨14,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0555) (checked grid14x2x2 block0555_0_0)

theorem solved0925 : Job ⟨14,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan0925) (checked grid14x2x2 block0925_0_0)

theorem solved0926 : Job ⟨14,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0926) (checked grid14x2x2 block0926_0_0)

theorem solved0163 : Job ⟨14,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0163) (checked grid14x2x2 block0163_0_0)

theorem solved0810 : Job ⟨14,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0810) (checked grid14x2x2 block0810_0_0)

theorem solved0940 : Job ⟨14,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan0940) (checked grid14x2x2 block0940_0_0)

theorem solved0941 : Job ⟨14,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0941) (checked grid14x2x2 block0941_0_0)

theorem solved0092 : Job ⟨14,2,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0092) (checked grid14x2x2 block0092_0_0)

theorem solved1255 : Job ⟨14,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan1255) (checked grid14x2x2 block1255_0_0)

theorem solved0947 : Job ⟨14,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan0947) (checked grid14x2x2 block0947_0_0)

theorem solved0948 : Job ⟨14,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0948) (checked grid14x2x2 block0948_0_0)

theorem solved0062 : Job ⟨14,2,2⟩ ⟨11,2,2⟩ :=
  branch_root (p := plan0062) (checked grid14x2x2 block0062_0_0)

theorem solved1596 : Job ⟨14,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan1596) (checked grid14x2x2 block1596_0_0)

theorem solved0959 : Job ⟨14,2,2⟩ ⟨12,1,2⟩ :=
  branch_root (p := plan0959) (checked grid14x2x2 block0959_0_0)

theorem solved0960 : Job ⟨14,2,2⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0960) (checked grid14x2x2 block0960_0_0)

theorem solved1965 : Job ⟨14,2,2⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan1965) (checked grid14x2x2 block1965_0_0)

theorem solved0965 : Job ⟨14,2,2⟩ ⟨13,1,2⟩ :=
  branch_root (p := plan0965) (checked grid14x2x2 block0965_0_0)

theorem solved0966 : Job ⟨14,2,2⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0966) (checked grid14x2x2 block0966_0_0)

theorem solved2283 : Job ⟨14,2,2⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan2283) (checked grid14x2x2 block2283_0_0)

theorem done14x2x2 : Done ⟨14,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨11,2,2⟩,⟨12,1,1⟩,⟨12,1,2⟩,⟨12,2,1⟩,⟨13,1,1⟩,⟨13,1,2⟩,⟨13,2,1⟩,⟨14,1,1⟩]) (by decide +kernel)
    (cons_job solved0977
    (cons_job solved0978
    (cons_job solved1946
    (cons_job solved0035
    (cons_job solved0963
    (cons_job solved0964
    (cons_job solved1592
    (cons_job solved0063
    (cons_job solved0957
    (cons_job solved0958
    (cons_job solved1244
    (cons_job solved0093
    (cons_job solved0945
    (cons_job solved0946
    (cons_job solved0807
    (cons_job solved0164
    (cons_job solved0938
    (cons_job solved0939
    (cons_job solved0552
    (cons_job solved0289
    (cons_job solved0923
    (cons_job solved0924
    (cons_job solved0287
    (cons_job solved0555
    (cons_job solved0925
    (cons_job solved0926
    (cons_job solved0163
    (cons_job solved0810
    (cons_job solved0940
    (cons_job solved0941
    (cons_job solved0092
    (cons_job solved1255
    (cons_job solved0947
    (cons_job solved0948
    (cons_job solved0062
    (cons_job solved1596
    (cons_job solved0959
    (cons_job solved0960
    (cons_job solved1965
    (cons_job solved0965
    (cons_job solved0966
    (cons_job solved2283
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))))))

theorem solved0735 : Job ⟨15,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0735) (checked grid15x2x2 block0735_0_0)

theorem solved0736 : Job ⟨15,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0736) (checked grid15x2x2 block0736_0_0)

theorem solved1823 : Job ⟨15,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1823) (checked grid15x2x2 block1823_0_0)

theorem solved0020 : Job ⟨15,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0020) (checked grid15x2x2 block0020_0_0)

theorem solved0729 : Job ⟨15,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0729) (checked grid15x2x2 block0729_0_0)

theorem solved0730 : Job ⟨15,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0730) (checked grid15x2x2 block0730_0_0)

theorem solved1479 : Job ⟨15,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1479) (checked grid15x2x2 block1479_0_0)

theorem solved0031 : Job ⟨15,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0031) (checked grid15x2x2 block0031_0_0)

theorem solved0713 : Job ⟨15,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan0713) (checked grid15x2x2 block0713_0_0)

theorem solved0714 : Job ⟨15,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0714) (checked grid15x2x2 block0714_0_0)

theorem solved1089 : Job ⟨15,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1089) (checked grid15x2x2 block1089_0_0)

theorem solved0050 : Job ⟨15,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0050) (branch_split (p := plan0050) (n := 0) (j := 0) (by decide +kernel)
    (checked grid15x2x2 block0050_1_0)
    (branch_split (p := plan0050) (n := 1) (j := 1) (by decide +kernel)
      (checked grid15x2x2 block0050_2_2)
      (checked grid15x2x2 block0050_2_3)))

theorem solved0708 : Job ⟨15,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan0708) (checked grid15x2x2 block0708_0_0)

theorem solved0709 : Job ⟨15,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0709) (checked grid15x2x2 block0709_0_0)

theorem solved0741 : Job ⟨15,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0741) (checked grid15x2x2 block0741_0_0)

theorem solved0085 : Job ⟨15,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0085) (checked grid15x2x2 block0085_0_0)

theorem solved0700 : Job ⟨15,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan0700) (branch_split (p := plan0700) (n := 0) (j := 0) (by decide +kernel)
    (checked grid15x2x2 block0700_1_0)
    (branch_split (p := plan0700) (n := 1) (j := 1) (by decide +kernel)
      (checked grid15x2x2 block0700_2_2)
      (checked grid15x2x2 block0700_2_3)))

theorem solved0701 : Job ⟨15,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0701) (branch_split (p := plan0701) (n := 0) (j := 0) (by decide +kernel)
    (checked grid15x2x2 block0701_1_0)
    (branch_split (p := plan0701) (n := 1) (j := 1) (by decide +kernel)
      (checked grid15x2x2 block0701_2_2)
      (checked grid15x2x2 block0701_2_3)))

theorem solved0438 : Job ⟨15,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0438) (checked grid15x2x2 block0438_0_0)

theorem solved0134 : Job ⟨15,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0134) (checked grid15x2x2 block0134_0_0)

theorem solved0691 : Job ⟨15,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan0691) (branch_split (p := plan0691) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0691) (n := 1) (j := 0) (by decide +kernel)
      (checked grid15x2x2 block0691_2_0)
      (checked grid15x2x2 block0691_2_1))
    (branch_split (p := plan0691) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0691) (n := 2) (j := 2) (by decide +kernel)
        (checked grid15x2x2 block0691_3_4)
        (checked grid15x2x2 block0691_3_5))
      (branch_split (p := plan0691) (n := 2) (j := 3) (by decide +kernel)
        (checked grid15x2x2 block0691_3_6)
        (checked grid15x2x2 block0691_3_7))))

theorem solved0692 : Job ⟨15,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0692) (branch_split (p := plan0692) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0692) (n := 1) (j := 0) (by decide +kernel)
      (checked grid15x2x2 block0692_2_0)
      (checked grid15x2x2 block0692_2_1))
    (branch_split (p := plan0692) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0692) (n := 2) (j := 2) (by decide +kernel)
        (checked grid15x2x2 block0692_3_4)
        (checked grid15x2x2 block0692_3_5))
      (branch_split (p := plan0692) (n := 2) (j := 3) (by decide +kernel)
        (checked grid15x2x2 block0692_3_6)
        (checked grid15x2x2 block0692_3_7))))

theorem solved0264 : Job ⟨15,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0264) (checked grid15x2x2 block0264_0_0)

theorem solved0266 : Job ⟨15,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0266) (checked grid15x2x2 block0266_0_0)

theorem solved0685 : Job ⟨15,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan0685) (checked grid15x2x2 block0685_0_0)

theorem solved0686 : Job ⟨15,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0686) (checked grid15x2x2 block0686_0_0)

theorem solved0133 : Job ⟨15,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0133) (checked grid15x2x2 block0133_0_0)

theorem solved0442 : Job ⟨15,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0442) (checked grid15x2x2 block0442_0_0)

theorem solved0693 : Job ⟨15,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan0693) (checked grid15x2x2 block0693_0_0)

theorem solved0694 : Job ⟨15,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0694) (checked grid15x2x2 block0694_0_0)

theorem solved0083 : Job ⟨15,2,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0083) (checked grid15x2x2 block0083_0_0)

theorem solved0745 : Job ⟨15,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0745) (checked grid15x2x2 block0745_0_0)

theorem solved0702 : Job ⟨15,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan0702) (checked grid15x2x2 block0702_0_0)

theorem solved0703 : Job ⟨15,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0703) (checked grid15x2x2 block0703_0_0)

theorem solved0049 : Job ⟨15,2,2⟩ ⟨11,2,2⟩ :=
  branch_root (p := plan0049) (checked grid15x2x2 block0049_0_0)

theorem solved1092 : Job ⟨15,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan1092) (checked grid15x2x2 block1092_0_0)

theorem solved0710 : Job ⟨15,2,2⟩ ⟨12,1,2⟩ :=
  branch_root (p := plan0710) (checked grid15x2x2 block0710_0_0)

theorem solved0711 : Job ⟨15,2,2⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0711) (checked grid15x2x2 block0711_0_0)

theorem solved0030 : Job ⟨15,2,2⟩ ⟨12,2,2⟩ :=
  branch_root (p := plan0030) (checked grid15x2x2 block0030_0_0)

theorem solved1494 : Job ⟨15,2,2⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan1494) (checked grid15x2x2 block1494_0_0)

theorem solved0715 : Job ⟨15,2,2⟩ ⟨13,1,2⟩ :=
  branch_root (p := plan0715) (checked grid15x2x2 block0715_0_0)

theorem solved0716 : Job ⟨15,2,2⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0716) (checked grid15x2x2 block0716_0_0)

theorem solved1831 : Job ⟨15,2,2⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan1831) (checked grid15x2x2 block1831_0_0)

theorem solved0731 : Job ⟨15,2,2⟩ ⟨14,1,2⟩ :=
  branch_root (p := plan0731) (checked grid15x2x2 block0731_0_0)

theorem solved0732 : Job ⟨15,2,2⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0732) (checked grid15x2x2 block0732_0_0)

theorem solved2234 : Job ⟨15,2,2⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan2234) (checked grid15x2x2 block2234_0_0)

theorem done15x2x2 : Done ⟨15,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨11,2,2⟩,⟨12,1,1⟩,⟨12,1,2⟩,⟨12,2,1⟩,⟨12,2,2⟩,⟨13,1,1⟩,⟨13,1,2⟩,⟨13,2,1⟩,⟨14,1,1⟩,⟨14,1,2⟩,⟨14,2,1⟩,⟨15,1,1⟩]) (by decide +kernel)
    (cons_job solved0735
    (cons_job solved0736
    (cons_job solved1823
    (cons_job solved0020
    (cons_job solved0729
    (cons_job solved0730
    (cons_job solved1479
    (cons_job solved0031
    (cons_job solved0713
    (cons_job solved0714
    (cons_job solved1089
    (cons_job solved0050
    (cons_job solved0708
    (cons_job solved0709
    (cons_job solved0741
    (cons_job solved0085
    (cons_job solved0700
    (cons_job solved0701
    (cons_job solved0438
    (cons_job solved0134
    (cons_job solved0691
    (cons_job solved0692
    (cons_job solved0264
    (cons_job solved0266
    (cons_job solved0685
    (cons_job solved0686
    (cons_job solved0133
    (cons_job solved0442
    (cons_job solved0693
    (cons_job solved0694
    (cons_job solved0083
    (cons_job solved0745
    (cons_job solved0702
    (cons_job solved0703
    (cons_job solved0049
    (cons_job solved1092
    (cons_job solved0710
    (cons_job solved0711
    (cons_job solved0030
    (cons_job solved1494
    (cons_job solved0715
    (cons_job solved0716
    (cons_job solved1831
    (cons_job solved0731
    (cons_job solved0732
    (cons_job solved2234
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
