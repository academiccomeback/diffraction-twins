import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0315
import Diffraction.Enumeration.Checks.Batch0316
import Diffraction.Enumeration.Checks.Batch0317
import Diffraction.Enumeration.Checks.Batch0318
import Diffraction.Enumeration.Checks.Batch0319
import Diffraction.Enumeration.Checks.Batch0320
import Diffraction.Enumeration.Checks.Batch0321
import Diffraction.Enumeration.Checks.Batch0322

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved1021 : Job ⟨4,6,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1021) (checked grid4x6x3 block1021_0_0)

theorem solved2214 : Job ⟨4,6,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2214) (checked grid4x6x3 block2214_0_0)

theorem solved0385 : Job ⟨4,6,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0385) (branch_split (p := plan0385) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x6x3 block0385_1_0)
    (checked grid4x6x3 block0385_1_1))

theorem solved0832 : Job ⟨4,6,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan0832) (checked grid4x6x3 block0832_0_0)

theorem solved1690 : Job ⟨4,6,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1690) (checked grid4x6x3 block1690_0_0)

theorem solved0746 : Job ⟨4,6,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0746) (checked grid4x6x3 block0746_0_0)

theorem solved0833 : Job ⟨4,6,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan0833) (branch_split (p := plan0833) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0833) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0833) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0833) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 0) (by decide +kernel)
            (checked grid4x6x3 block0833_5_0)
            (branch_split (p := plan0833) (n := 5) (j := 1) (by decide +kernel)
              (checked grid4x6x3 block0833_6_2)
              (checked grid4x6x3 block0833_6_3)))
          (branch_split (p := plan0833) (n := 4) (j := 1) (by decide +kernel)
            (checked grid4x6x3 block0833_5_2)
            (checked grid4x6x3 block0833_5_3)))
        (branch_split (p := plan0833) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 2) (by decide +kernel)
            (checked grid4x6x3 block0833_5_4)
            (checked grid4x6x3 block0833_5_5))
          (branch_split (p := plan0833) (n := 4) (j := 3) (by decide +kernel)
            (checked grid4x6x3 block0833_5_6)
            (checked grid4x6x3 block0833_5_7))))
      (branch_split (p := plan0833) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0833) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 4) (by decide +kernel)
            (checked grid4x6x3 block0833_5_8)
            (checked grid4x6x3 block0833_5_9))
          (branch_split (p := plan0833) (n := 4) (j := 5) (by decide +kernel)
            (branch_split (p := plan0833) (n := 5) (j := 10) (by decide +kernel)
              (checked grid4x6x3 block0833_6_20)
              (checked grid4x6x3 block0833_6_21))
            (checked grid4x6x3 block0833_5_11)))
        (branch_split (p := plan0833) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0833) (n := 5) (j := 12) (by decide +kernel)
              (checked grid4x6x3 block0833_6_24)
              (checked grid4x6x3 block0833_6_25))
            (checked grid4x6x3 block0833_5_13))
          (branch_split (p := plan0833) (n := 4) (j := 7) (by decide +kernel)
            (checked grid4x6x3 block0833_5_14)
            (checked grid4x6x3 block0833_5_15)))))
    (branch_split (p := plan0833) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0833) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0833) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 8) (by decide +kernel)
            (checked grid4x6x3 block0833_5_16)
            (checked grid4x6x3 block0833_5_17))
          (branch_split (p := plan0833) (n := 4) (j := 9) (by decide +kernel)
            (checked grid4x6x3 block0833_5_18)
            (checked grid4x6x3 block0833_5_19)))
        (branch_split (p := plan0833) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0833) (n := 5) (j := 20) (by decide +kernel)
              (checked grid4x6x3 block0833_6_40)
              (checked grid4x6x3 block0833_6_41))
            (checked grid4x6x3 block0833_5_21))
          (branch_split (p := plan0833) (n := 4) (j := 11) (by decide +kernel)
            (checked grid4x6x3 block0833_5_22)
            (checked grid4x6x3 block0833_5_23))))
      (branch_split (p := plan0833) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0833) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 12) (by decide +kernel)
            (checked grid4x6x3 block0833_5_24)
            (checked grid4x6x3 block0833_5_25))
          (branch_split (p := plan0833) (n := 4) (j := 13) (by decide +kernel)
            (checked grid4x6x3 block0833_5_26)
            (checked grid4x6x3 block0833_5_27)))
        (branch_split (p := plan0833) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0833) (n := 4) (j := 14) (by decide +kernel)
            (checked grid4x6x3 block0833_5_28)
            (checked grid4x6x3 block0833_5_29))
          (branch_split (p := plan0833) (n := 4) (j := 15) (by decide +kernel)
            (checked grid4x6x3 block0833_5_30)
            (checked grid4x6x3 block0833_5_31))))))

theorem solved1217 : Job ⟨4,6,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1217) (checked grid4x6x3 block1217_0_0)

theorem solved1246 : Job ⟨4,6,3⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1246) (checked grid4x6x3 block1246_0_0)

theorem solved0834 : Job ⟨4,6,3⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan0834) (branch_split (p := plan0834) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0834) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0834) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0834) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 0) (by decide +kernel)
            (checked grid4x6x3 block0834_5_0)
            (checked grid4x6x3 block0834_5_1))
          (branch_split (p := plan0834) (n := 4) (j := 1) (by decide +kernel)
            (checked grid4x6x3 block0834_5_2)
            (checked grid4x6x3 block0834_5_3)))
        (branch_split (p := plan0834) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 2) (by decide +kernel)
            (checked grid4x6x3 block0834_5_4)
            (checked grid4x6x3 block0834_5_5))
          (checked grid4x6x3 block0834_4_3)))
      (branch_split (p := plan0834) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0834) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 4) (by decide +kernel)
            (checked grid4x6x3 block0834_5_8)
            (checked grid4x6x3 block0834_5_9))
          (branch_split (p := plan0834) (n := 4) (j := 5) (by decide +kernel)
            (checked grid4x6x3 block0834_5_10)
            (checked grid4x6x3 block0834_5_11)))
        (branch_split (p := plan0834) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 6) (by decide +kernel)
            (checked grid4x6x3 block0834_5_12)
            (checked grid4x6x3 block0834_5_13))
          (checked grid4x6x3 block0834_4_7))))
    (branch_split (p := plan0834) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0834) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0834) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 8) (by decide +kernel)
            (checked grid4x6x3 block0834_5_16)
            (checked grid4x6x3 block0834_5_17))
          (branch_split (p := plan0834) (n := 4) (j := 9) (by decide +kernel)
            (checked grid4x6x3 block0834_5_18)
            (checked grid4x6x3 block0834_5_19)))
        (branch_split (p := plan0834) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0834) (n := 4) (j := 10) (by decide +kernel)
            (checked grid4x6x3 block0834_5_20)
            (checked grid4x6x3 block0834_5_21))
          (checked grid4x6x3 block0834_4_11)))
      (branch_split (p := plan0834) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0834) (n := 3) (j := 6) (by decide +kernel)
          (checked grid4x6x3 block0834_4_12)
          (checked grid4x6x3 block0834_4_13))
        (branch_split (p := plan0834) (n := 3) (j := 7) (by decide +kernel)
          (checked grid4x6x3 block0834_4_14)
          (branch_split (p := plan0834) (n := 4) (j := 15) (by decide +kernel)
            (checked grid4x6x3 block0834_5_30)
            (checked grid4x6x3 block0834_5_31))))))

theorem solved0719 : Job ⟨4,6,3⟩ ⟨3,4,3⟩ :=
  branch_root (p := plan0719) (checked grid4x6x3 block0719_0_0)

theorem solved1716 : Job ⟨4,6,3⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1716) (checked grid4x6x3 block1716_0_0)

theorem solved0835 : Job ⟨4,6,3⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan0835) (branch_split (p := plan0835) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x6x3 block0835_1_0)
    (checked grid4x6x3 block0835_1_1))

theorem solved0370 : Job ⟨4,6,3⟩ ⟨3,5,3⟩ :=
  branch_root (p := plan0370) (checked grid4x6x3 block0370_0_0)

theorem solved2203 : Job ⟨4,6,3⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2203) (checked grid4x6x3 block2203_0_0)

theorem solved1010 : Job ⟨4,6,3⟩ ⟨3,6,2⟩ :=
  branch_root (p := plan1010) (checked grid4x6x3 block1010_0_0)

theorem solved1887 : Job ⟨4,6,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1887) (checked grid4x6x3 block1887_0_0)

theorem solved2215 : Job ⟨4,6,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2215) (checked grid4x6x3 block2215_0_0)

theorem solved2424 : Job ⟨4,6,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2424) (checked grid4x6x3 block2424_0_0)

theorem solved1856 : Job ⟨4,6,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1856) (checked grid4x6x3 block1856_0_0)

theorem solved1717 : Job ⟨4,6,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1717) (checked grid4x6x3 block1717_0_0)

theorem solved1625 : Job ⟨4,6,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1625) (checked grid4x6x3 block1625_0_0)

theorem solved1837 : Job ⟨4,6,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1837) (checked grid4x6x3 block1837_0_0)

theorem solved1247 : Job ⟨4,6,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1247) (checked grid4x6x3 block1247_0_0)

theorem solved0614 : Job ⟨4,6,3⟩ ⟨4,3,3⟩ :=
  branch_root (p := plan0614) (checked grid4x6x3 block0614_0_0)

theorem solved1838 : Job ⟨4,6,3⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1838) (checked grid4x6x3 block1838_0_0)

theorem solved0747 : Job ⟨4,6,3⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0747) (checked grid4x6x3 block0747_0_0)

theorem solved1857 : Job ⟨4,6,3⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1857) (checked grid4x6x3 block1857_0_0)

theorem solved0386 : Job ⟨4,6,3⟩ ⟨4,5,2⟩ :=
  branch_root (p := plan0386) (checked grid4x6x3 block0386_0_0)

theorem done4x6x3 : Done ⟨4,6,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,4,3⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,5,3⟩,⟨3,6,1⟩,⟨3,6,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,5,2⟩]) (by decide +kernel)
    (cons_job solved1021
    (cons_job solved2214
    (cons_job solved0385
    (cons_job solved0832
    (cons_job solved1690
    (cons_job solved0746
    (cons_job solved0833
    (cons_job solved1217
    (cons_job solved1246
    (cons_job solved0834
    (cons_job solved0719
    (cons_job solved1716
    (cons_job solved0835
    (cons_job solved0370
    (cons_job solved2203
    (cons_job solved1010
    (cons_job solved1887
    (cons_job solved2215
    (cons_job solved2424
    (cons_job solved1856
    (cons_job solved1717
    (cons_job solved1625
    (cons_job solved1837
    (cons_job solved1247
    (cons_job solved0614
    (cons_job solved1838
    (cons_job solved0747
    (cons_job solved1857
    (cons_job solved0386
    (nil_jobs _))))))))))))))))))))))))))))))

theorem solved1798 : Job ⟨4,9,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1798) (checked grid4x9x2 block1798_0_0)

theorem solved0250 : Job ⟨4,9,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0250) (branch_split (p := plan0250) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x9x2 block0250_1_0)
    (checked grid4x9x2 block0250_1_1))

theorem solved1415 : Job ⟨4,9,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1415) (branch_split (p := plan1415) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x9x2 block1415_1_0)
    (branch_split (p := plan1415) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block1415_2_2)
      (checked grid4x9x2 block1415_2_3)))

theorem solved0363 : Job ⟨4,9,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0363) (branch_split (p := plan0363) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0363) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x9x2 block0363_2_0)
      (checked grid4x9x2 block0363_2_1))
    (checked grid4x9x2 block0363_1_1))

theorem solved1179 : Job ⟨4,9,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1179) (branch_split (p := plan1179) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x9x2 block1179_1_0)
    (branch_split (p := plan1179) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block1179_2_2)
      (checked grid4x9x2 block1179_2_3)))

theorem solved0521 : Job ⟨4,9,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0521) (branch_split (p := plan0521) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0521) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0521) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0521) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0521) (n := 4) (j := 0) (by decide +kernel)
            (checked grid4x9x2 block0521_5_0)
            (checked grid4x9x2 block0521_5_1))
          (checked grid4x9x2 block0521_4_1))
        (branch_split (p := plan0521) (n := 3) (j := 1) (by decide +kernel)
          (checked grid4x9x2 block0521_4_2)
          (checked grid4x9x2 block0521_4_3)))
      (branch_split (p := plan0521) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0521) (n := 3) (j := 2) (by decide +kernel)
          (checked grid4x9x2 block0521_4_4)
          (checked grid4x9x2 block0521_4_5))
        (branch_split (p := plan0521) (n := 3) (j := 3) (by decide +kernel)
          (checked grid4x9x2 block0521_4_6)
          (checked grid4x9x2 block0521_4_7))))
    (branch_split (p := plan0521) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0521) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x9x2 block0521_3_4)
        (checked grid4x9x2 block0521_3_5))
      (checked grid4x9x2 block0521_2_3)))

theorem solved0904 : Job ⟨4,9,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan0904) (branch_split (p := plan0904) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0904) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x9x2 block0904_2_0)
      (branch_split (p := plan0904) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x9x2 block0904_3_2)
        (checked grid4x9x2 block0904_3_3)))
    (branch_split (p := plan0904) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0904) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x9x2 block0904_3_4)
        (checked grid4x9x2 block0904_3_5))
      (branch_split (p := plan0904) (n := 2) (j := 3) (by decide +kernel)
        (checked grid4x9x2 block0904_3_6)
        (checked grid4x9x2 block0904_3_7))))

theorem solved0704 : Job ⟨4,9,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan0704) (branch_split (p := plan0704) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0704) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0704) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0704) (n := 3) (j := 0) (by decide +kernel)
          (checked grid4x9x2 block0704_4_0)
          (checked grid4x9x2 block0704_4_1))
        (checked grid4x9x2 block0704_3_1))
      (branch_split (p := plan0704) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0704) (n := 3) (j := 2) (by decide +kernel)
          (checked grid4x9x2 block0704_4_4)
          (checked grid4x9x2 block0704_4_5))
        (checked grid4x9x2 block0704_3_3)))
    (branch_split (p := plan0704) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block0704_2_2)
      (checked grid4x9x2 block0704_2_3)))

theorem solved0676 : Job ⟨4,9,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan0676) (branch_split (p := plan0676) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x9x2 block0676_1_0)
    (branch_split (p := plan0676) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block0676_2_2)
      (checked grid4x9x2 block0676_2_3)))

theorem solved0927 : Job ⟨4,9,2⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan0927) (branch_split (p := plan0927) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0927) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0927) (n := 2) (j := 0) (by decide +kernel)
        (checked grid4x9x2 block0927_3_0)
        (checked grid4x9x2 block0927_3_1))
      (branch_split (p := plan0927) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0927) (n := 3) (j := 2) (by decide +kernel)
          (checked grid4x9x2 block0927_4_4)
          (checked grid4x9x2 block0927_4_5))
        (checked grid4x9x2 block0927_3_3)))
    (branch_split (p := plan0927) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0927) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x9x2 block0927_3_4)
        (checked grid4x9x2 block0927_3_5))
      (checked grid4x9x2 block0927_2_3)))

theorem solved0492 : Job ⟨4,9,2⟩ ⟨3,6,2⟩ :=
  branch_root (p := plan0492) (branch_split (p := plan0492) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0492) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x9x2 block0492_2_0)
      (branch_split (p := plan0492) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x9x2 block0492_3_2)
        (checked grid4x9x2 block0492_3_3)))
    (branch_split (p := plan0492) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0492) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x9x2 block0492_3_4)
        (checked grid4x9x2 block0492_3_5))
      (checked grid4x9x2 block0492_2_3)))

theorem solved1189 : Job ⟨4,9,2⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1189) (branch_split (p := plan1189) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1189) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x9x2 block1189_2_0)
      (branch_split (p := plan1189) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x9x2 block1189_3_2)
        (checked grid4x9x2 block1189_3_3)))
    (branch_split (p := plan1189) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block1189_2_2)
      (checked grid4x9x2 block1189_2_3)))

theorem solved0330 : Job ⟨4,9,2⟩ ⟨3,7,2⟩ :=
  branch_root (p := plan0330) (branch_split (p := plan0330) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x9x2 block0330_1_0)
    (branch_split (p := plan0330) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x9x2 block0330_2_2)
      (checked grid4x9x2 block0330_2_3)))

theorem solved1423 : Job ⟨4,9,2⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1423) (branch_split (p := plan1423) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1423) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x9x2 block1423_2_0)
      (checked grid4x9x2 block1423_2_1))
    (checked grid4x9x2 block1423_1_1))

theorem solved0207 : Job ⟨4,9,2⟩ ⟨3,8,2⟩ :=
  branch_root (p := plan0207) (checked grid4x9x2 block0207_0_0)

theorem solved1789 : Job ⟨4,9,2⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan1789) (checked grid4x9x2 block1789_0_0)

theorem solved1888 : Job ⟨4,9,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1888) (checked grid4x9x2 block1888_0_0)

theorem solved2425 : Job ⟨4,9,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2425) (checked grid4x9x2 block2425_0_0)

theorem solved1719 : Job ⟨4,9,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1719) (checked grid4x9x2 block1719_0_0)

theorem solved2005 : Job ⟨4,9,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2005) (checked grid4x9x2 block2005_0_0)

theorem solved1589 : Job ⟨4,9,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1589) (checked grid4x9x2 block1589_0_0)

theorem solved1327 : Job ⟨4,9,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1327) (checked grid4x9x2 block1327_0_0)

theorem solved1462 : Job ⟨4,9,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1462) (checked grid4x9x2 block1462_0_0)

theorem solved0766 : Job ⟨4,9,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0766) (checked grid4x9x2 block0766_0_0)

theorem solved1308 : Job ⟨4,9,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1308) (checked grid4x9x2 block1308_0_0)

theorem solved0295 : Job ⟨4,9,2⟩ ⟨4,5,2⟩ :=
  branch_root (p := plan0295) (checked grid4x9x2 block0295_0_0)

theorem solved1248 : Job ⟨4,9,2⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1248) (checked grid4x9x2 block1248_0_0)

theorem solved0123 : Job ⟨4,9,2⟩ ⟨4,6,2⟩ :=
  branch_root (p := plan0123) (checked grid4x9x2 block0123_0_0)

theorem solved1096 : Job ⟨4,9,2⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1096) (checked grid4x9x2 block1096_0_0)

theorem solved0998 : Job ⟨4,9,2⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0998) (checked grid4x9x2 block0998_0_0)

theorem done4x9x2 : Done ⟨4,9,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨3,6,2⟩,⟨3,7,1⟩,⟨3,7,2⟩,⟨3,8,1⟩,⟨3,8,2⟩,⟨3,9,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,5,2⟩,⟨4,6,1⟩,⟨4,6,2⟩,⟨4,7,1⟩,⟨4,8,1⟩]) (by decide +kernel)
    (cons_job solved1798
    (cons_job solved0250
    (cons_job solved1415
    (cons_job solved0363
    (cons_job solved1179
    (cons_job solved0521
    (cons_job solved0904
    (cons_job solved0704
    (cons_job solved0676
    (cons_job solved0927
    (cons_job solved0492
    (cons_job solved1189
    (cons_job solved0330
    (cons_job solved1423
    (cons_job solved0207
    (cons_job solved1789
    (cons_job solved1888
    (cons_job solved2425
    (cons_job solved1719
    (cons_job solved2005
    (cons_job solved1589
    (cons_job solved1327
    (cons_job solved1462
    (cons_job solved0766
    (cons_job solved1308
    (cons_job solved0295
    (cons_job solved1248
    (cons_job solved0123
    (cons_job solved1096
    (cons_job solved0998
    (nil_jobs _)))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
