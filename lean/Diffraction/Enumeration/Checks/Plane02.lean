import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0048
import Diffraction.Enumeration.Checks.Batch0049
import Diffraction.Enumeration.Checks.Batch0050
import Diffraction.Enumeration.Checks.Batch0051
import Diffraction.Enumeration.Checks.Batch0052
import Diffraction.Enumeration.Checks.Batch0053
import Diffraction.Enumeration.Checks.Batch0054
import Diffraction.Enumeration.Checks.Batch0055
import Diffraction.Enumeration.Checks.Batch0056
import Diffraction.Enumeration.Checks.Batch0057
import Diffraction.Enumeration.Checks.Batch0058
import Diffraction.Enumeration.Checks.Batch0059
import Diffraction.Enumeration.Checks.Batch0060
import Diffraction.Enumeration.Checks.Batch0061
import Diffraction.Enumeration.Checks.Batch0062
import Diffraction.Enumeration.Checks.Batch0063
import Diffraction.Enumeration.Checks.Batch0064
import Diffraction.Enumeration.Checks.Batch0065
import Diffraction.Enumeration.Checks.Batch0066

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved0836 : Job ⟨4,13,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0836) (checked grid4x13x1 block0836_0_0)

theorem solved0837 : Job ⟨4,13,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0837) (checked grid4x13x1 block0837_0_0)

theorem solved0838 : Job ⟨4,13,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0838) (checked grid4x13x1 block0838_0_0)

theorem solved0839 : Job ⟨4,13,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan0839) (checked grid4x13x1 block0839_0_0)

theorem solved0840 : Job ⟨4,13,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan0840) (branch_split (p := plan0840) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0840) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x13x1 block0840_2_0)
      (branch_split (p := plan0840) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x13x1 block0840_3_2)
        (checked grid4x13x1 block0840_3_3)))
    (branch_split (p := plan0840) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0840) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x13x1 block0840_3_4)
        (checked grid4x13x1 block0840_3_5))
      (checked grid4x13x1 block0840_2_3)))

theorem solved0841 : Job ⟨4,13,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan0841) (branch_split (p := plan0841) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0841) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x13x1 block0841_2_0)
      (branch_split (p := plan0841) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x13x1 block0841_3_2)
        (branch_split (p := plan0841) (n := 3) (j := 3) (by decide +kernel)
          (checked grid4x13x1 block0841_4_6)
          (checked grid4x13x1 block0841_4_7))))
    (branch_split (p := plan0841) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0841) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x13x1 block0841_3_4)
        (branch_split (p := plan0841) (n := 3) (j := 5) (by decide +kernel)
          (checked grid4x13x1 block0841_4_10)
          (checked grid4x13x1 block0841_4_11)))
      (branch_split (p := plan0841) (n := 2) (j := 3) (by decide +kernel)
        (checked grid4x13x1 block0841_3_6)
        (branch_split (p := plan0841) (n := 3) (j := 7) (by decide +kernel)
          (checked grid4x13x1 block0841_4_14)
          (checked grid4x13x1 block0841_4_15)))))

theorem solved0842 : Job ⟨4,13,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan0842) (branch_split (p := plan0842) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0842) (n := 1) (j := 0) (by decide +kernel)
      (checked grid4x13x1 block0842_2_0)
      (branch_split (p := plan0842) (n := 2) (j := 1) (by decide +kernel)
        (checked grid4x13x1 block0842_3_2)
        (branch_split (p := plan0842) (n := 3) (j := 3) (by decide +kernel)
          (checked grid4x13x1 block0842_4_6)
          (checked grid4x13x1 block0842_4_7))))
    (branch_split (p := plan0842) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0842) (n := 2) (j := 2) (by decide +kernel)
        (checked grid4x13x1 block0842_3_4)
        (branch_split (p := plan0842) (n := 3) (j := 5) (by decide +kernel)
          (checked grid4x13x1 block0842_4_10)
          (checked grid4x13x1 block0842_4_11)))
      (branch_split (p := plan0842) (n := 2) (j := 3) (by decide +kernel)
        (checked grid4x13x1 block0842_3_6)
        (checked grid4x13x1 block0842_3_7))))

theorem solved0843 : Job ⟨4,13,1⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan0843) (branch_split (p := plan0843) (n := 0) (j := 0) (by decide +kernel)
    (checked grid4x13x1 block0843_1_0)
    (branch_split (p := plan0843) (n := 1) (j := 1) (by decide +kernel)
      (checked grid4x13x1 block0843_2_2)
      (checked grid4x13x1 block0843_2_3)))

theorem solved0844 : Job ⟨4,13,1⟩ ⟨3,10,1⟩ :=
  branch_root (p := plan0844) (checked grid4x13x1 block0844_0_0)

theorem solved0845 : Job ⟨4,13,1⟩ ⟨3,11,1⟩ :=
  branch_root (p := plan0845) (checked grid4x13x1 block0845_0_0)

theorem solved0846 : Job ⟨4,13,1⟩ ⟨3,12,1⟩ :=
  branch_root (p := plan0846) (checked grid4x13x1 block0846_0_0)

theorem solved2396 : Job ⟨4,13,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2396) (checked grid4x13x1 block2396_0_0)

theorem solved2133 : Job ⟨4,13,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2133) (checked grid4x13x1 block2133_0_0)

theorem solved1950 : Job ⟨4,13,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1950) (checked grid4x13x1 block1950_0_0)

theorem solved1720 : Job ⟨4,13,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1720) (checked grid4x13x1 block1720_0_0)

theorem solved1496 : Job ⟨4,13,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1496) (checked grid4x13x1 block1496_0_0)

theorem solved1249 : Job ⟨4,13,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1249) (checked grid4x13x1 block1249_0_0)

theorem solved0982 : Job ⟨4,13,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan0982) (checked grid4x13x1 block0982_0_0)

theorem solved0748 : Job ⟨4,13,1⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0748) (checked grid4x13x1 block0748_0_0)

theorem solved0554 : Job ⟨4,13,1⟩ ⟨4,9,1⟩ :=
  branch_root (p := plan0554) (checked grid4x13x1 block0554_0_0)

theorem solved0387 : Job ⟨4,13,1⟩ ⟨4,10,1⟩ :=
  branch_root (p := plan0387) (checked grid4x13x1 block0387_0_0)

theorem done4x13x1 : Done ⟨4,13,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨3,9,1⟩,⟨3,10,1⟩,⟨3,11,1⟩,⟨3,12,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩,⟨4,9,1⟩,⟨4,10,1⟩]) (by decide +kernel)
    (cons_job solved0836
    (cons_job solved0837
    (cons_job solved0838
    (cons_job solved0839
    (cons_job solved0840
    (cons_job solved0841
    (cons_job solved0842
    (cons_job solved0843
    (cons_job solved0844
    (cons_job solved0845
    (cons_job solved0846
    (cons_job solved2396
    (cons_job solved2133
    (cons_job solved1950
    (cons_job solved1720
    (cons_job solved1496
    (cons_job solved1249
    (cons_job solved0982
    (cons_job solved0748
    (cons_job solved0554
    (cons_job solved0387
    (nil_jobs _))))))))))))))))))))))

theorem solved0569 : Job ⟨5,10,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0569) (checked grid5x10x1 block0569_0_0)

theorem solved0618 : Job ⟨5,10,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0618) (branch_split (p := plan0618) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x10x1 block0618_1_0)
    (checked grid5x10x1 block0618_1_1))

theorem solved0774 : Job ⟨5,10,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0774) (branch_split (p := plan0774) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0774) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x10x1 block0774_2_0)
      (branch_split (p := plan0774) (n := 2) (j := 1) (by decide +kernel)
        (checked grid5x10x1 block0774_3_2)
        (checked grid5x10x1 block0774_3_3)))
    (branch_split (p := plan0774) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0774) (n := 2) (j := 2) (by decide +kernel)
        (checked grid5x10x1 block0774_3_4)
        (checked grid5x10x1 block0774_3_5))
      (checked grid5x10x1 block0774_2_3)))

theorem solved0849 : Job ⟨5,10,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan0849) (branch_split (p := plan0849) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0849) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0849) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0849) (n := 3) (j := 0) (by decide +kernel)
          (checked grid5x10x1 block0849_4_0)
          (checked grid5x10x1 block0849_4_1))
        (branch_split (p := plan0849) (n := 3) (j := 1) (by decide +kernel)
          (checked grid5x10x1 block0849_4_2)
          (checked grid5x10x1 block0849_4_3)))
      (branch_split (p := plan0849) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0849) (n := 3) (j := 2) (by decide +kernel)
          (checked grid5x10x1 block0849_4_4)
          (branch_split (p := plan0849) (n := 4) (j := 5) (by decide +kernel)
            (checked grid5x10x1 block0849_5_10)
            (checked grid5x10x1 block0849_5_11)))
        (branch_split (p := plan0849) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0849) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0849) (n := 5) (j := 12) (by decide +kernel)
              (checked grid5x10x1 block0849_6_24)
              (checked grid5x10x1 block0849_6_25))
            (checked grid5x10x1 block0849_5_13))
          (checked grid5x10x1 block0849_4_7))))
    (branch_split (p := plan0849) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0849) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0849) (n := 3) (j := 4) (by decide +kernel)
          (checked grid5x10x1 block0849_4_8)
          (branch_split (p := plan0849) (n := 4) (j := 9) (by decide +kernel)
            (checked grid5x10x1 block0849_5_18)
            (checked grid5x10x1 block0849_5_19)))
        (branch_split (p := plan0849) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0849) (n := 4) (j := 10) (by decide +kernel)
            (checked grid5x10x1 block0849_5_20)
            (checked grid5x10x1 block0849_5_21))
          (checked grid5x10x1 block0849_4_11)))
      (branch_split (p := plan0849) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0849) (n := 3) (j := 6) (by decide +kernel)
          (checked grid5x10x1 block0849_4_12)
          (checked grid5x10x1 block0849_4_13))
        (branch_split (p := plan0849) (n := 3) (j := 7) (by decide +kernel)
          (checked grid5x10x1 block0849_4_14)
          (checked grid5x10x1 block0849_4_15)))))

theorem solved1042 : Job ⟨5,10,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1042) (branch_split (p := plan1042) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1042) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1042) (n := 2) (j := 0) (by decide +kernel)
        (checked grid5x10x1 block1042_3_0)
        (checked grid5x10x1 block1042_3_1))
      (branch_split (p := plan1042) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan1042) (n := 3) (j := 2) (by decide +kernel)
          (checked grid5x10x1 block1042_4_4)
          (checked grid5x10x1 block1042_4_5))
        (branch_split (p := plan1042) (n := 3) (j := 3) (by decide +kernel)
          (checked grid5x10x1 block1042_4_6)
          (checked grid5x10x1 block1042_4_7))))
    (branch_split (p := plan1042) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1042) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1042) (n := 3) (j := 4) (by decide +kernel)
          (checked grid5x10x1 block1042_4_8)
          (checked grid5x10x1 block1042_4_9))
        (branch_split (p := plan1042) (n := 3) (j := 5) (by decide +kernel)
          (checked grid5x10x1 block1042_4_10)
          (checked grid5x10x1 block1042_4_11)))
      (branch_split (p := plan1042) (n := 2) (j := 3) (by decide +kernel)
        (checked grid5x10x1 block1042_3_6)
        (branch_split (p := plan1042) (n := 3) (j := 7) (by decide +kernel)
          (checked grid5x10x1 block1042_4_14)
          (checked grid5x10x1 block1042_4_15)))))

theorem solved1134 : Job ⟨5,10,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1134) (branch_split (p := plan1134) (n := 0) (j := 0) (by decide +kernel)
    (checked grid5x10x1 block1134_1_0)
    (branch_split (p := plan1134) (n := 1) (j := 1) (by decide +kernel)
      (checked grid5x10x1 block1134_2_2)
      (checked grid5x10x1 block1134_2_3)))

theorem solved1282 : Job ⟨5,10,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1282) (checked grid5x10x1 block1282_0_0)

theorem solved1365 : Job ⟨5,10,1⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan1365) (checked grid5x10x1 block1365_0_0)

theorem solved1629 : Job ⟨5,10,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1629) (checked grid5x10x1 block1629_0_0)

theorem solved1366 : Job ⟨5,10,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1366) (checked grid5x10x1 block1366_0_0)

theorem solved1283 : Job ⟨5,10,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1283) (checked grid5x10x1 block1283_0_0)

theorem solved1135 : Job ⟨5,10,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1135) (checked grid5x10x1 block1135_0_0)

theorem solved1043 : Job ⟨5,10,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1043) (branch_split (p := plan1043) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1043) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x10x1 block1043_2_0)
      (branch_split (p := plan1043) (n := 2) (j := 1) (by decide +kernel)
        (checked grid5x10x1 block1043_3_2)
        (branch_split (p := plan1043) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan1043) (n := 4) (j := 6) (by decide +kernel)
            (checked grid5x10x1 block1043_5_12)
            (checked grid5x10x1 block1043_5_13))
          (checked grid5x10x1 block1043_4_7))))
    (branch_split (p := plan1043) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1043) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1043) (n := 3) (j := 4) (by decide +kernel)
          (checked grid5x10x1 block1043_4_8)
          (branch_split (p := plan1043) (n := 4) (j := 9) (by decide +kernel)
            (checked grid5x10x1 block1043_5_18)
            (checked grid5x10x1 block1043_5_19)))
        (branch_split (p := plan1043) (n := 3) (j := 5) (by decide +kernel)
          (checked grid5x10x1 block1043_4_10)
          (checked grid5x10x1 block1043_4_11)))
      (checked grid5x10x1 block1043_2_3)))

theorem solved0850 : Job ⟨5,10,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan0850) (branch_split (p := plan0850) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0850) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x10x1 block0850_2_0)
      (branch_split (p := plan0850) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0850) (n := 3) (j := 2) (by decide +kernel)
          (checked grid5x10x1 block0850_4_4)
          (branch_split (p := plan0850) (n := 4) (j := 5) (by decide +kernel)
            (checked grid5x10x1 block0850_5_10)
            (checked grid5x10x1 block0850_5_11)))
        (branch_split (p := plan0850) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0850) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0850) (n := 5) (j := 12) (by decide +kernel)
              (checked grid5x10x1 block0850_6_24)
              (checked grid5x10x1 block0850_6_25))
            (checked grid5x10x1 block0850_5_13))
          (checked grid5x10x1 block0850_4_7))))
    (branch_split (p := plan0850) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0850) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0850) (n := 3) (j := 4) (by decide +kernel)
          (checked grid5x10x1 block0850_4_8)
          (branch_split (p := plan0850) (n := 4) (j := 9) (by decide +kernel)
            (checked grid5x10x1 block0850_5_18)
            (checked grid5x10x1 block0850_5_19)))
        (branch_split (p := plan0850) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0850) (n := 4) (j := 10) (by decide +kernel)
            (checked grid5x10x1 block0850_5_20)
            (checked grid5x10x1 block0850_5_21))
          (checked grid5x10x1 block0850_4_11)))
      (branch_split (p := plan0850) (n := 2) (j := 3) (by decide +kernel)
        (checked grid5x10x1 block0850_3_6)
        (branch_split (p := plan0850) (n := 3) (j := 7) (by decide +kernel)
          (checked grid5x10x1 block0850_4_14)
          (checked grid5x10x1 block0850_4_15)))))

theorem solved0775 : Job ⟨5,10,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan0775) (branch_split (p := plan0775) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0775) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x10x1 block0775_2_0)
      (branch_split (p := plan0775) (n := 2) (j := 1) (by decide +kernel)
        (checked grid5x10x1 block0775_3_2)
        (checked grid5x10x1 block0775_3_3)))
    (branch_split (p := plan0775) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0775) (n := 2) (j := 2) (by decide +kernel)
        (checked grid5x10x1 block0775_3_4)
        (checked grid5x10x1 block0775_3_5))
      (checked grid5x10x1 block0775_2_3)))

theorem solved0619 : Job ⟨5,10,1⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0619) (branch_split (p := plan0619) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0619) (n := 1) (j := 0) (by decide +kernel)
      (checked grid5x10x1 block0619_2_0)
      (branch_split (p := plan0619) (n := 2) (j := 1) (by decide +kernel)
        (checked grid5x10x1 block0619_3_2)
        (checked grid5x10x1 block0619_3_3)))
    (branch_split (p := plan0619) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0619) (n := 2) (j := 2) (by decide +kernel)
        (checked grid5x10x1 block0619_3_4)
        (checked grid5x10x1 block0619_3_5))
      (checked grid5x10x1 block0619_2_3)))

theorem solved0570 : Job ⟨5,10,1⟩ ⟨4,9,1⟩ :=
  branch_root (p := plan0570) (checked grid5x10x1 block0570_0_0)

theorem solved2506 : Job ⟨5,10,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2506) (checked grid5x10x1 block2506_0_0)

theorem solved2256 : Job ⟨5,10,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2256) (checked grid5x10x1 block2256_0_0)

theorem solved1996 : Job ⟨5,10,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1996) (checked grid5x10x1 block1996_0_0)

theorem solved1607 : Job ⟨5,10,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1607) (checked grid5x10x1 block1607_0_0)

theorem solved1265 : Job ⟨5,10,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1265) (checked grid5x10x1 block1265_0_0)

theorem solved0815 : Job ⟨5,10,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan0815) (checked grid5x10x1 block0815_0_0)

theorem solved0562 : Job ⟨5,10,1⟩ ⟨5,7,1⟩ :=
  branch_root (p := plan0562) (checked grid5x10x1 block0562_0_0)

theorem done5x10x1 : Done ⟨5,10,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨3,9,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩,⟨4,9,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨5,7,1⟩]) (by decide +kernel)
    (cons_job solved0569
    (cons_job solved0618
    (cons_job solved0774
    (cons_job solved0849
    (cons_job solved1042
    (cons_job solved1134
    (cons_job solved1282
    (cons_job solved1365
    (cons_job solved1629
    (cons_job solved1366
    (cons_job solved1283
    (cons_job solved1135
    (cons_job solved1043
    (cons_job solved0850
    (cons_job solved0775
    (cons_job solved0619
    (cons_job solved0570
    (cons_job solved2506
    (cons_job solved2256
    (cons_job solved1996
    (cons_job solved1607
    (cons_job solved1265
    (cons_job solved0815
    (cons_job solved0562
    (nil_jobs _)))))))))))))))))))))))))

theorem solved0302 : Job ⟨7,7,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0302) (branch_split (p := plan0302) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0302) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0302) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0302) (n := 3) (j := 0) (by decide +kernel)
          (checked grid7x7x1 block0302_4_0)
          (checked grid7x7x1 block0302_4_1))
        (branch_split (p := plan0302) (n := 3) (j := 1) (by decide +kernel)
          (checked grid7x7x1 block0302_4_2)
          (branch_split (p := plan0302) (n := 4) (j := 3) (by decide +kernel)
            (checked grid7x7x1 block0302_5_6)
            (checked grid7x7x1 block0302_5_7))))
      (branch_split (p := plan0302) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0302) (n := 3) (j := 2) (by decide +kernel)
          (checked grid7x7x1 block0302_4_4)
          (checked grid7x7x1 block0302_4_5))
        (branch_split (p := plan0302) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0302) (n := 4) (j := 6) (by decide +kernel)
            (checked grid7x7x1 block0302_5_12)
            (checked grid7x7x1 block0302_5_13))
          (checked grid7x7x1 block0302_4_7))))
    (branch_split (p := plan0302) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0302) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0302) (n := 3) (j := 4) (by decide +kernel)
          (checked grid7x7x1 block0302_4_8)
          (branch_split (p := plan0302) (n := 4) (j := 9) (by decide +kernel)
            (checked grid7x7x1 block0302_5_18)
            (checked grid7x7x1 block0302_5_19)))
        (branch_split (p := plan0302) (n := 3) (j := 5) (by decide +kernel)
          (checked grid7x7x1 block0302_4_10)
          (checked grid7x7x1 block0302_4_11)))
      (branch_split (p := plan0302) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0302) (n := 3) (j := 6) (by decide +kernel)
          (checked grid7x7x1 block0302_4_12)
          (checked grid7x7x1 block0302_4_13))
        (branch_split (p := plan0302) (n := 3) (j := 7) (by decide +kernel)
          (checked grid7x7x1 block0302_4_14)
          (checked grid7x7x1 block0302_4_15)))))

theorem solved0573 : Job ⟨7,7,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0573) (branch_split (p := plan0573) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0573) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0573) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0573) (n := 3) (j := 0) (by decide +kernel)
          (checked grid7x7x1 block0573_4_0)
          (checked grid7x7x1 block0573_4_1))
        (branch_split (p := plan0573) (n := 3) (j := 1) (by decide +kernel)
          (checked grid7x7x1 block0573_4_2)
          (checked grid7x7x1 block0573_4_3)))
      (branch_split (p := plan0573) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0573) (n := 3) (j := 2) (by decide +kernel)
          (checked grid7x7x1 block0573_4_4)
          (checked grid7x7x1 block0573_4_5))
        (branch_split (p := plan0573) (n := 3) (j := 3) (by decide +kernel)
          (checked grid7x7x1 block0573_4_6)
          (checked grid7x7x1 block0573_4_7))))
    (branch_split (p := plan0573) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0573) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0573) (n := 3) (j := 4) (by decide +kernel)
          (checked grid7x7x1 block0573_4_8)
          (checked grid7x7x1 block0573_4_9))
        (branch_split (p := plan0573) (n := 3) (j := 5) (by decide +kernel)
          (checked grid7x7x1 block0573_4_10)
          (checked grid7x7x1 block0573_4_11)))
      (branch_split (p := plan0573) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0573) (n := 3) (j := 6) (by decide +kernel)
          (checked grid7x7x1 block0573_4_12)
          (checked grid7x7x1 block0573_4_13))
        (branch_split (p := plan0573) (n := 3) (j := 7) (by decide +kernel)
          (checked grid7x7x1 block0573_4_14)
          (checked grid7x7x1 block0573_4_15)))))

theorem solved0865 : Job ⟨7,7,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0865) (branch_split (p := plan0865) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0865) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x7x1 block0865_2_0)
      (checked grid7x7x1 block0865_2_1))
    (branch_split (p := plan0865) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block0865_2_2)
      (checked grid7x7x1 block0865_2_3)))

theorem solved1286 : Job ⟨7,7,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1286) (checked grid7x7x1 block1286_0_0)

theorem solved1652 : Job ⟨7,7,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1652) (checked grid7x7x1 block1652_0_0)

theorem solved2083 : Job ⟨7,7,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan2083) (checked grid7x7x1 block2083_0_0)

theorem solved0616 : Job ⟨7,7,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0616) (checked grid7x7x1 block0616_0_0)

theorem solved0635 : Job ⟨7,7,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0635) (branch_split (p := plan0635) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0635) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0635) (n := 2) (j := 0) (by decide +kernel)
        (checked grid7x7x1 block0635_3_0)
        (checked grid7x7x1 block0635_3_1))
      (branch_split (p := plan0635) (n := 2) (j := 1) (by decide +kernel)
        (checked grid7x7x1 block0635_3_2)
        (checked grid7x7x1 block0635_3_3)))
    (branch_split (p := plan0635) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0635) (n := 2) (j := 2) (by decide +kernel)
        (checked grid7x7x1 block0635_3_4)
        (checked grid7x7x1 block0635_3_5))
      (checked grid7x7x1 block0635_2_3)))

private theorem part0780_0_0 : Branch ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 0 0 :=
  (branch_split (p := plan0780) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0780) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0780) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0780) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 0) (by decide +kernel)
            (checked grid7x7x1 block0780_5_0)
            (branch_split (p := plan0780) (n := 5) (j := 1) (by decide +kernel)
              (checked grid7x7x1 block0780_6_2)
              (checked grid7x7x1 block0780_6_3)))
          (branch_split (p := plan0780) (n := 4) (j := 1) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 2) (by decide +kernel)
              (checked grid7x7x1 block0780_6_4)
              (checked grid7x7x1 block0780_6_5))
            (branch_split (p := plan0780) (n := 5) (j := 3) (by decide +kernel)
              (checked grid7x7x1 block0780_6_6)
              (checked grid7x7x1 block0780_6_7))))
        (branch_split (p := plan0780) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 2) (by decide +kernel)
            (checked grid7x7x1 block0780_5_4)
            (branch_split (p := plan0780) (n := 5) (j := 5) (by decide +kernel)
              (checked grid7x7x1 block0780_6_10)
              (checked grid7x7x1 block0780_6_11)))
          (branch_split (p := plan0780) (n := 4) (j := 3) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 6) (by decide +kernel)
              (checked grid7x7x1 block0780_6_12)
              (checked grid7x7x1 block0780_6_13))
            (checked grid7x7x1 block0780_5_7))))
      (branch_split (p := plan0780) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0780) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 4) (by decide +kernel)
            (checked grid7x7x1 block0780_5_8)
            (branch_split (p := plan0780) (n := 5) (j := 9) (by decide +kernel)
              (checked grid7x7x1 block0780_6_18)
              (checked grid7x7x1 block0780_6_19)))
          (branch_split (p := plan0780) (n := 4) (j := 5) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 10) (by decide +kernel)
              (checked grid7x7x1 block0780_6_20)
              (checked grid7x7x1 block0780_6_21))
            (branch_split (p := plan0780) (n := 5) (j := 11) (by decide +kernel)
              (checked grid7x7x1 block0780_6_22)
              (checked grid7x7x1 block0780_6_23))))
        (branch_split (p := plan0780) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 12) (by decide +kernel)
              (checked grid7x7x1 block0780_6_24)
              (checked grid7x7x1 block0780_6_25))
            (branch_split (p := plan0780) (n := 5) (j := 13) (by decide +kernel)
              (branch_split (p := plan0780) (n := 6) (j := 26) (by decide +kernel)
              (checked grid7x7x1 block0780_7_52)
              (checked grid7x7x1 block0780_7_53))
              (checked grid7x7x1 block0780_6_27)))
          (branch_split (p := plan0780) (n := 4) (j := 7) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 14) (by decide +kernel)
              (checked grid7x7x1 block0780_6_28)
              (checked grid7x7x1 block0780_6_29))
            (branch_split (p := plan0780) (n := 5) (j := 15) (by decide +kernel)
              (checked grid7x7x1 block0780_6_30)
              (checked grid7x7x1 block0780_6_31))))))
    (branch_split (p := plan0780) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0780) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0780) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 8) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 16) (by decide +kernel)
              (checked grid7x7x1 block0780_6_32)
              (checked grid7x7x1 block0780_6_33))
            (branch_split (p := plan0780) (n := 5) (j := 17) (by decide +kernel)
              (checked grid7x7x1 block0780_6_34)
              (checked grid7x7x1 block0780_6_35)))
          (branch_split (p := plan0780) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 18) (by decide +kernel)
              (checked grid7x7x1 block0780_6_36)
              (branch_split (p := plan0780) (n := 6) (j := 37) (by decide +kernel)
              (checked grid7x7x1 block0780_7_74)
              (checked grid7x7x1 block0780_7_75)))
            (branch_split (p := plan0780) (n := 5) (j := 19) (by decide +kernel)
              (checked grid7x7x1 block0780_6_38)
              (checked grid7x7x1 block0780_6_39))))
        (branch_split (p := plan0780) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 20) (by decide +kernel)
              (checked grid7x7x1 block0780_6_40)
              (branch_split (p := plan0780) (n := 6) (j := 41) (by decide +kernel)
              (checked grid7x7x1 block0780_7_82)
              (checked grid7x7x1 block0780_7_83)))
            (branch_split (p := plan0780) (n := 5) (j := 21) (by decide +kernel)
              (branch_split (p := plan0780) (n := 6) (j := 42) (by decide +kernel)
              (checked grid7x7x1 block0780_7_84)
              (checked grid7x7x1 block0780_7_85))
              (checked grid7x7x1 block0780_6_43)))
          (branch_split (p := plan0780) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 22) (by decide +kernel)
              (checked grid7x7x1 block0780_6_44)
              (checked grid7x7x1 block0780_6_45))
            (branch_split (p := plan0780) (n := 5) (j := 23) (by decide +kernel)
              (checked grid7x7x1 block0780_6_46)
              (checked grid7x7x1 block0780_6_47)))))
      (branch_split (p := plan0780) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0780) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 24) (by decide +kernel)
              (checked grid7x7x1 block0780_6_48)
              (checked grid7x7x1 block0780_6_49))
            (checked grid7x7x1 block0780_5_25))
          (branch_split (p := plan0780) (n := 4) (j := 13) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 26) (by decide +kernel)
              (checked grid7x7x1 block0780_6_52)
              (checked grid7x7x1 block0780_6_53))
            (branch_split (p := plan0780) (n := 5) (j := 27) (by decide +kernel)
              (checked grid7x7x1 block0780_6_54)
              (checked grid7x7x1 block0780_6_55))))
        (branch_split (p := plan0780) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0780) (n := 4) (j := 14) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 28) (by decide +kernel)
              (checked grid7x7x1 block0780_6_56)
              (checked grid7x7x1 block0780_6_57))
            (branch_split (p := plan0780) (n := 5) (j := 29) (by decide +kernel)
              (checked grid7x7x1 block0780_6_58)
              (checked grid7x7x1 block0780_6_59)))
          (branch_split (p := plan0780) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0780) (n := 5) (j := 30) (by decide +kernel)
              (branch_split (p := plan0780) (n := 6) (j := 60) (by decide +kernel)
              (checked grid7x7x1 block0780_7_120)
              (checked grid7x7x1 block0780_7_121))
              (branch_split (p := plan0780) (n := 6) (j := 61) (by decide +kernel)
              (checked grid7x7x1 block0780_7_122)
              (checked grid7x7x1 block0780_7_123)))
            (branch_split (p := plan0780) (n := 5) (j := 31) (by decide +kernel)
              (branch_split (p := plan0780) (n := 6) (j := 62) (by decide +kernel)
              (checked grid7x7x1 block0780_7_124)
              (checked grid7x7x1 block0780_7_125))
              (checked grid7x7x1 block0780_6_63)))))))

theorem solved0780 : Job ⟨7,7,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0780) part0780_0_0

theorem solved0866 : Job ⟨7,7,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan0866) (branch_split (p := plan0866) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0866) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0866) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0866) (n := 3) (j := 0) (by decide +kernel)
          (checked grid7x7x1 block0866_4_0)
          (branch_split (p := plan0866) (n := 4) (j := 1) (by decide +kernel)
            (checked grid7x7x1 block0866_5_2)
            (checked grid7x7x1 block0866_5_3)))
        (branch_split (p := plan0866) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 2) (by decide +kernel)
            (checked grid7x7x1 block0866_5_4)
            (checked grid7x7x1 block0866_5_5))
          (branch_split (p := plan0866) (n := 4) (j := 3) (by decide +kernel)
            (checked grid7x7x1 block0866_5_6)
            (checked grid7x7x1 block0866_5_7))))
      (branch_split (p := plan0866) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0866) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 4) (by decide +kernel)
            (checked grid7x7x1 block0866_5_8)
            (checked grid7x7x1 block0866_5_9))
          (branch_split (p := plan0866) (n := 4) (j := 5) (by decide +kernel)
            (checked grid7x7x1 block0866_5_10)
            (checked grid7x7x1 block0866_5_11)))
        (branch_split (p := plan0866) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0866) (n := 5) (j := 12) (by decide +kernel)
              (checked grid7x7x1 block0866_6_24)
              (checked grid7x7x1 block0866_6_25))
            (branch_split (p := plan0866) (n := 5) (j := 13) (by decide +kernel)
              (checked grid7x7x1 block0866_6_26)
              (checked grid7x7x1 block0866_6_27)))
          (branch_split (p := plan0866) (n := 4) (j := 7) (by decide +kernel)
            (branch_split (p := plan0866) (n := 5) (j := 14) (by decide +kernel)
              (checked grid7x7x1 block0866_6_28)
              (checked grid7x7x1 block0866_6_29))
            (checked grid7x7x1 block0866_5_15)))))
    (branch_split (p := plan0866) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0866) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0866) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 8) (by decide +kernel)
            (checked grid7x7x1 block0866_5_16)
            (checked grid7x7x1 block0866_5_17))
          (branch_split (p := plan0866) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0866) (n := 5) (j := 18) (by decide +kernel)
              (checked grid7x7x1 block0866_6_36)
              (checked grid7x7x1 block0866_6_37))
            (checked grid7x7x1 block0866_5_19)))
        (branch_split (p := plan0866) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 10) (by decide +kernel)
            (checked grid7x7x1 block0866_5_20)
            (checked grid7x7x1 block0866_5_21))
          (branch_split (p := plan0866) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0866) (n := 5) (j := 22) (by decide +kernel)
              (checked grid7x7x1 block0866_6_44)
              (checked grid7x7x1 block0866_6_45))
            (checked grid7x7x1 block0866_5_23))))
      (branch_split (p := plan0866) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0866) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 12) (by decide +kernel)
            (checked grid7x7x1 block0866_5_24)
            (checked grid7x7x1 block0866_5_25))
          (branch_split (p := plan0866) (n := 4) (j := 13) (by decide +kernel)
            (checked grid7x7x1 block0866_5_26)
            (checked grid7x7x1 block0866_5_27)))
        (branch_split (p := plan0866) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0866) (n := 4) (j := 14) (by decide +kernel)
            (checked grid7x7x1 block0866_5_28)
            (checked grid7x7x1 block0866_5_29))
          (branch_split (p := plan0866) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0866) (n := 5) (j := 30) (by decide +kernel)
              (checked grid7x7x1 block0866_6_60)
              (checked grid7x7x1 block0866_6_61))
            (checked grid7x7x1 block0866_5_31))))))

theorem solved1052 : Job ⟨7,7,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1052) (branch_split (p := plan1052) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1052) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan1052) (n := 2) (j := 0) (by decide +kernel)
        (checked grid7x7x1 block1052_3_0)
        (checked grid7x7x1 block1052_3_1))
      (branch_split (p := plan1052) (n := 2) (j := 1) (by decide +kernel)
        (checked grid7x7x1 block1052_3_2)
        (branch_split (p := plan1052) (n := 3) (j := 3) (by decide +kernel)
          (checked grid7x7x1 block1052_4_6)
          (checked grid7x7x1 block1052_4_7))))
    (branch_split (p := plan1052) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1052) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan1052) (n := 3) (j := 4) (by decide +kernel)
          (checked grid7x7x1 block1052_4_8)
          (checked grid7x7x1 block1052_4_9))
        (branch_split (p := plan1052) (n := 3) (j := 5) (by decide +kernel)
          (checked grid7x7x1 block1052_4_10)
          (checked grid7x7x1 block1052_4_11)))
      (branch_split (p := plan1052) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan1052) (n := 3) (j := 6) (by decide +kernel)
          (checked grid7x7x1 block1052_4_12)
          (checked grid7x7x1 block1052_4_13))
        (branch_split (p := plan1052) (n := 3) (j := 7) (by decide +kernel)
          (checked grid7x7x1 block1052_4_14)
          (checked grid7x7x1 block1052_4_15)))))

theorem solved1148 : Job ⟨7,7,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1148) (checked grid7x7x1 block1148_0_0)

theorem solved1337 : Job ⟨7,7,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1337) (checked grid7x7x1 block1337_0_0)

theorem solved1341 : Job ⟨7,7,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1341) (checked grid7x7x1 block1341_0_0)

theorem solved1149 : Job ⟨7,7,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1149) (branch_split (p := plan1149) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1149) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x7x1 block1149_2_0)
      (checked grid7x7x1 block1149_2_1))
    (branch_split (p := plan1149) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block1149_2_2)
      (checked grid7x7x1 block1149_2_3)))

theorem solved1053 : Job ⟨7,7,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1053) (branch_split (p := plan1053) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1053) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x7x1 block1053_2_0)
      (branch_split (p := plan1053) (n := 2) (j := 1) (by decide +kernel)
        (checked grid7x7x1 block1053_3_2)
        (checked grid7x7x1 block1053_3_3)))
    (branch_split (p := plan1053) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1053) (n := 2) (j := 2) (by decide +kernel)
        (checked grid7x7x1 block1053_3_4)
        (checked grid7x7x1 block1053_3_5))
      (branch_split (p := plan1053) (n := 2) (j := 3) (by decide +kernel)
        (checked grid7x7x1 block1053_3_6)
        (checked grid7x7x1 block1053_3_7))))

theorem solved0867 : Job ⟨7,7,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan0867) (branch_split (p := plan0867) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0867) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x7x1 block0867_2_0)
      (checked grid7x7x1 block0867_2_1))
    (branch_split (p := plan0867) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block0867_2_2)
      (branch_split (p := plan0867) (n := 2) (j := 3) (by decide +kernel)
        (checked grid7x7x1 block0867_3_6)
        (checked grid7x7x1 block0867_3_7))))

theorem solved0781 : Job ⟨7,7,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan0781) (branch_split (p := plan0781) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0781) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x7x1 block0781_2_0)
      (checked grid7x7x1 block0781_2_1))
    (branch_split (p := plan0781) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block0781_2_2)
      (checked grid7x7x1 block0781_2_3)))

theorem solved0636 : Job ⟨7,7,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan0636) (branch_split (p := plan0636) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x7x1 block0636_1_0)
    (branch_split (p := plan0636) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block0636_2_2)
      (checked grid7x7x1 block0636_2_3)))

theorem solved2090 : Job ⟨7,7,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2090) (checked grid7x7x1 block2090_0_0)

theorem solved1653 : Job ⟨7,7,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1653) (checked grid7x7x1 block1653_0_0)

theorem solved1287 : Job ⟨7,7,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1287) (checked grid7x7x1 block1287_0_0)

theorem solved0868 : Job ⟨7,7,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0868) (checked grid7x7x1 block0868_0_0)

theorem solved0574 : Job ⟨7,7,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0574) (branch_split (p := plan0574) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x7x1 block0574_1_0)
    (branch_split (p := plan0574) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x7x1 block0574_2_2)
      (checked grid7x7x1 block0574_2_3)))

theorem solved0303 : Job ⟨7,7,1⟩ ⟨6,6,1⟩ :=
  branch_root (p := plan0303) (checked grid7x7x1 block0303_0_0)

theorem solved2528 : Job ⟨7,7,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2528) (checked grid7x7x1 block2528_0_0)

theorem solved2221 : Job ⟨7,7,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2221) (checked grid7x7x1 block2221_0_0)

theorem solved1620 : Job ⟨7,7,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1620) (checked grid7x7x1 block1620_0_0)

theorem solved1027 : Job ⟨7,7,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan1027) (checked grid7x7x1 block1027_0_0)

theorem done7x7x1 : Done ⟨7,7,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨6,6,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩]) (by decide +kernel)
    (cons_job solved0302
    (cons_job solved0573
    (cons_job solved0865
    (cons_job solved1286
    (cons_job solved1652
    (cons_job solved2083
    (cons_job solved0616
    (cons_job solved0635
    (cons_job solved0780
    (cons_job solved0866
    (cons_job solved1052
    (cons_job solved1148
    (cons_job solved1337
    (cons_job solved1341
    (cons_job solved1149
    (cons_job solved1053
    (cons_job solved0867
    (cons_job solved0781
    (cons_job solved0636
    (cons_job solved2090
    (cons_job solved1653
    (cons_job solved1287
    (cons_job solved0868
    (cons_job solved0574
    (cons_job solved0303
    (cons_job solved2528
    (cons_job solved2221
    (cons_job solved1620
    (cons_job solved1027
    (nil_jobs _))))))))))))))))))))))))))))))

theorem solved0186 : Job ⟨10,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0186) (checked grid10x5x1 block0186_0_0)

theorem solved0645 : Job ⟨10,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0645) (checked grid10x5x1 block0645_0_0)

theorem solved1402 : Job ⟨10,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1402) (checked grid10x5x1 block1402_0_0)

theorem solved2179 : Job ⟨10,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2179) (checked grid10x5x1 block2179_0_0)

theorem solved0165 : Job ⟨10,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0165) (checked grid10x5x1 block0165_0_0)

theorem solved0308 : Job ⟨10,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0308) (checked grid10x5x1 block0308_0_0)

theorem solved0646 : Job ⟨10,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0646) (checked grid10x5x1 block0646_0_0)

theorem solved1158 : Job ⟨10,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1158) (checked grid10x5x1 block1158_0_0)

theorem solved1760 : Job ⟨10,5,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1760) (checked grid10x5x1 block1760_0_0)

theorem solved0401 : Job ⟨10,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0401) (checked grid10x5x1 block0401_0_0)

theorem solved0471 : Job ⟨10,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0471) (branch_split (p := plan0471) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0471) (n := 1) (j := 0) (by decide +kernel)
      (checked grid10x5x1 block0471_2_0)
      (branch_split (p := plan0471) (n := 2) (j := 1) (by decide +kernel)
        (checked grid10x5x1 block0471_3_2)
        (checked grid10x5x1 block0471_3_3)))
    (branch_split (p := plan0471) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0471) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x5x1 block0471_3_4)
        (checked grid10x5x1 block0471_3_5))
      (branch_split (p := plan0471) (n := 2) (j := 3) (by decide +kernel)
        (checked grid10x5x1 block0471_3_6)
        (branch_split (p := plan0471) (n := 3) (j := 7) (by decide +kernel)
          (checked grid10x5x1 block0471_4_14)
          (checked grid10x5x1 block0471_4_15)))))

theorem solved0647 : Job ⟨10,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0647) (branch_split (p := plan0647) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x5x1 block0647_1_0)
    (branch_split (p := plan0647) (n := 1) (j := 1) (by decide +kernel)
      (checked grid10x5x1 block0647_2_2)
      (checked grid10x5x1 block0647_2_3)))

theorem solved0879 : Job ⟨10,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan0879) (branch_split (p := plan0879) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x5x1 block0879_1_0)
    (checked grid10x5x1 block0879_1_1))

theorem solved1268 : Job ⟨10,5,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1268) (checked grid10x5x1 block1268_0_0)

theorem solved0770 : Job ⟨10,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0770) (checked grid10x5x1 block0770_0_0)

theorem solved0648 : Job ⟨10,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0648) (branch_split (p := plan0648) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0648) (n := 1) (j := 0) (by decide +kernel)
      (checked grid10x5x1 block0648_2_0)
      (branch_split (p := plan0648) (n := 2) (j := 1) (by decide +kernel)
        (checked grid10x5x1 block0648_3_2)
        (checked grid10x5x1 block0648_3_3)))
    (branch_split (p := plan0648) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0648) (n := 2) (j := 2) (by decide +kernel)
        (checked grid10x5x1 block0648_3_4)
        (checked grid10x5x1 block0648_3_5))
      (branch_split (p := plan0648) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0648) (n := 3) (j := 6) (by decide +kernel)
          (checked grid10x5x1 block0648_4_12)
          (checked grid10x5x1 block0648_4_13))
        (branch_split (p := plan0648) (n := 3) (j := 7) (by decide +kernel)
          (checked grid10x5x1 block0648_4_14)
          (branch_split (p := plan0648) (n := 4) (j := 15) (by decide +kernel)
            (checked grid10x5x1 block0648_5_30)
            (checked grid10x5x1 block0648_5_31))))))

theorem solved0649 : Job ⟨10,5,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0649) (branch_split (p := plan0649) (n := 0) (j := 0) (by decide +kernel)
    (checked grid10x5x1 block0649_1_0)
    (branch_split (p := plan0649) (n := 1) (j := 1) (by decide +kernel)
      (checked grid10x5x1 block0649_2_2)
      (checked grid10x5x1 block0649_2_3)))

theorem solved0650 : Job ⟨10,5,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0650) (checked grid10x5x1 block0650_0_0)

theorem solved0765 : Job ⟨10,5,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0765) (checked grid10x5x1 block0765_0_0)

theorem solved1276 : Job ⟨10,5,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1276) (checked grid10x5x1 block1276_0_0)

theorem solved0880 : Job ⟨10,5,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0880) (checked grid10x5x1 block0880_0_0)

theorem solved0651 : Job ⟨10,5,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0651) (checked grid10x5x1 block0651_0_0)

theorem solved0472 : Job ⟨10,5,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0472) (checked grid10x5x1 block0472_0_0)

theorem solved0396 : Job ⟨10,5,1⟩ ⟨7,5,1⟩ :=
  branch_root (p := plan0396) (checked grid10x5x1 block0396_0_0)

theorem solved1780 : Job ⟨10,5,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1780) (checked grid10x5x1 block1780_0_0)

theorem solved1159 : Job ⟨10,5,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1159) (checked grid10x5x1 block1159_0_0)

theorem solved0652 : Job ⟨10,5,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0652) (checked grid10x5x1 block0652_0_0)

theorem solved0309 : Job ⟨10,5,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0309) (checked grid10x5x1 block0309_0_0)

theorem solved2200 : Job ⟨10,5,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2200) (checked grid10x5x1 block2200_0_0)

theorem solved1403 : Job ⟨10,5,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1403) (checked grid10x5x1 block1403_0_0)

theorem solved0653 : Job ⟨10,5,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0653) (checked grid10x5x1 block0653_0_0)

theorem solved0187 : Job ⟨10,5,1⟩ ⟨9,4,1⟩ :=
  branch_root (p := plan0187) (checked grid10x5x1 block0187_0_0)

theorem solved2504 : Job ⟨10,5,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2504) (checked grid10x5x1 block2504_0_0)

theorem solved1802 : Job ⟨10,5,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1802) (checked grid10x5x1 block1802_0_0)

theorem done10x5x1 : Done ⟨10,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨7,5,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨9,4,1⟩,⟨10,1,1⟩,⟨10,2,1⟩]) (by decide +kernel)
    (cons_job solved0186
    (cons_job solved0645
    (cons_job solved1402
    (cons_job solved2179
    (cons_job solved0165
    (cons_job solved0308
    (cons_job solved0646
    (cons_job solved1158
    (cons_job solved1760
    (cons_job solved0401
    (cons_job solved0471
    (cons_job solved0647
    (cons_job solved0879
    (cons_job solved1268
    (cons_job solved0770
    (cons_job solved0648
    (cons_job solved0649
    (cons_job solved0650
    (cons_job solved0765
    (cons_job solved1276
    (cons_job solved0880
    (cons_job solved0651
    (cons_job solved0472
    (cons_job solved0396
    (cons_job solved1780
    (cons_job solved1159
    (cons_job solved0652
    (cons_job solved0309
    (cons_job solved2200
    (cons_job solved1403
    (cons_job solved0653
    (cons_job solved0187
    (cons_job solved2504
    (cons_job solved1802
    (nil_jobs _)))))))))))))))))))))))))))))))))))

theorem solved0166 : Job ⟨13,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0166) (checked grid13x4x1 block0166_0_0)

theorem solved0887 : Job ⟨13,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0887) (checked grid13x4x1 block0887_0_0)

theorem solved2052 : Job ⟨13,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2052) (checked grid13x4x1 block2052_0_0)

theorem solved0071 : Job ⟨13,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0071) (checked grid13x4x1 block0071_0_0)

theorem solved0190 : Job ⟨13,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0190) (checked grid13x4x1 block0190_0_0)

theorem solved0790 : Job ⟨13,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0790) (checked grid13x4x1 block0790_0_0)

theorem solved1734 : Job ⟨13,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1734) (checked grid13x4x1 block1734_0_0)

theorem solved0121 : Job ⟨13,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0121) (checked grid13x4x1 block0121_0_0)

theorem solved0280 : Job ⟨13,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0280) (checked grid13x4x1 block0280_0_0)

theorem solved0660 : Job ⟨13,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0660) (checked grid13x4x1 block0660_0_0)

theorem solved1313 : Job ⟨13,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1313) (checked grid13x4x1 block1313_0_0)

theorem solved0178 : Job ⟨13,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0178) (checked grid13x4x1 block0178_0_0)

theorem solved0314 : Job ⟨13,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0314) (branch_split (p := plan0314) (n := 0) (j := 0) (by decide +kernel)
    (checked grid13x4x1 block0314_1_0)
    (checked grid13x4x1 block0314_1_1))

theorem solved0583 : Job ⟨13,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0583) (checked grid13x4x1 block0583_0_0)

theorem solved0987 : Job ⟨13,4,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0987) (checked grid13x4x1 block0987_0_0)

theorem solved0395 : Job ⟨13,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0395) (checked grid13x4x1 block0395_0_0)

theorem solved0424 : Job ⟨13,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0424) (branch_split (p := plan0424) (n := 0) (j := 0) (by decide +kernel)
    (checked grid13x4x1 block0424_1_0)
    (branch_split (p := plan0424) (n := 1) (j := 1) (by decide +kernel)
      (checked grid13x4x1 block0424_2_2)
      (branch_split (p := plan0424) (n := 2) (j := 3) (by decide +kernel)
        (checked grid13x4x1 block0424_3_6)
        (checked grid13x4x1 block0424_3_7))))

theorem solved0477 : Job ⟨13,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0477) (checked grid13x4x1 block0477_0_0)

theorem solved0599 : Job ⟨13,4,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0599) (checked grid13x4x1 block0599_0_0)

theorem solved0606 : Job ⟨13,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0606) (checked grid13x4x1 block0606_0_0)

theorem solved0478 : Job ⟨13,4,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0478) (branch_split (p := plan0478) (n := 0) (j := 0) (by decide +kernel)
    (checked grid13x4x1 block0478_1_0)
    (checked grid13x4x1 block0478_1_1))

theorem solved0425 : Job ⟨13,4,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0425) (checked grid13x4x1 block0425_0_0)

theorem solved0392 : Job ⟨13,4,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0392) (checked grid13x4x1 block0392_0_0)

theorem solved0995 : Job ⟨13,4,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0995) (checked grid13x4x1 block0995_0_0)

theorem solved0584 : Job ⟨13,4,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0584) (checked grid13x4x1 block0584_0_0)

theorem solved0315 : Job ⟨13,4,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0315) (checked grid13x4x1 block0315_0_0)

theorem solved0175 : Job ⟨13,4,1⟩ ⟨9,4,1⟩ :=
  branch_root (p := plan0175) (checked grid13x4x1 block0175_0_0)

theorem solved1317 : Job ⟨13,4,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1317) (checked grid13x4x1 block1317_0_0)

theorem solved0661 : Job ⟨13,4,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0661) (checked grid13x4x1 block0661_0_0)

theorem solved0281 : Job ⟨13,4,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0281) (checked grid13x4x1 block0281_0_0)

theorem solved0119 : Job ⟨13,4,1⟩ ⟨10,4,1⟩ :=
  branch_root (p := plan0119) (checked grid13x4x1 block0119_0_0)

theorem solved1745 : Job ⟨13,4,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan1745) (checked grid13x4x1 block1745_0_0)

theorem solved0791 : Job ⟨13,4,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0791) (checked grid13x4x1 block0791_0_0)

theorem solved0191 : Job ⟨13,4,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0191) (checked grid13x4x1 block0191_0_0)

theorem solved2058 : Job ⟨13,4,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan2058) (checked grid13x4x1 block2058_0_0)

theorem solved0888 : Job ⟨13,4,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0888) (checked grid13x4x1 block0888_0_0)

theorem solved0167 : Job ⟨13,4,1⟩ ⟨12,3,1⟩ :=
  branch_root (p := plan0167) (checked grid13x4x1 block0167_0_0)

theorem solved2395 : Job ⟨13,4,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan2395) (checked grid13x4x1 block2395_0_0)

theorem done13x4x1 : Done ⟨13,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨9,4,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨10,4,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨12,3,1⟩,⟨13,1,1⟩]) (by decide +kernel)
    (cons_job solved0166
    (cons_job solved0887
    (cons_job solved2052
    (cons_job solved0071
    (cons_job solved0190
    (cons_job solved0790
    (cons_job solved1734
    (cons_job solved0121
    (cons_job solved0280
    (cons_job solved0660
    (cons_job solved1313
    (cons_job solved0178
    (cons_job solved0314
    (cons_job solved0583
    (cons_job solved0987
    (cons_job solved0395
    (cons_job solved0424
    (cons_job solved0477
    (cons_job solved0599
    (cons_job solved0606
    (cons_job solved0478
    (cons_job solved0425
    (cons_job solved0392
    (cons_job solved0995
    (cons_job solved0584
    (cons_job solved0315
    (cons_job solved0175
    (cons_job solved1317
    (cons_job solved0661
    (cons_job solved0281
    (cons_job solved0119
    (cons_job solved1745
    (cons_job solved0791
    (cons_job solved0191
    (cons_job solved2058
    (cons_job solved0888
    (cons_job solved0167
    (cons_job solved2395
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))

theorem solved0316 : Job ⟨17,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0316) (checked grid17x3x1 block0316_0_0)

theorem solved1820 : Job ⟨17,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1820) (checked grid17x3x1 block1820_0_0)

theorem solved0048 : Job ⟨17,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0048) (checked grid17x3x1 block0048_0_0)

theorem solved0317 : Job ⟨17,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0317) (checked grid17x3x1 block0317_0_0)

theorem solved1585 : Job ⟨17,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1585) (checked grid17x3x1 block1585_0_0)

theorem solved0068 : Job ⟨17,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0068) (checked grid17x3x1 block0068_0_0)

theorem solved0318 : Job ⟨17,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0318) (checked grid17x3x1 block0318_0_0)

theorem solved1299 : Job ⟨17,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1299) (checked grid17x3x1 block1299_0_0)

theorem solved0091 : Job ⟨17,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0091) (checked grid17x3x1 block0091_0_0)

theorem solved0319 : Job ⟨17,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0319) (checked grid17x3x1 block0319_0_0)

theorem solved1084 : Job ⟨17,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1084) (checked grid17x3x1 block1084_0_0)

theorem solved0132 : Job ⟨17,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0132) (checked grid17x3x1 block0132_0_0)

theorem solved0320 : Job ⟨17,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0320) (checked grid17x3x1 block0320_0_0)

theorem solved0801 : Job ⟨17,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0801) (checked grid17x3x1 block0801_0_0)

theorem solved0170 : Job ⟨17,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0170) (checked grid17x3x1 block0170_0_0)

theorem solved0321 : Job ⟨17,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0321) (checked grid17x3x1 block0321_0_0)

theorem solved0588 : Job ⟨17,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0588) (checked grid17x3x1 block0588_0_0)

theorem solved0285 : Job ⟨17,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0285) (checked grid17x3x1 block0285_0_0)

theorem solved0322 : Job ⟨17,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0322) (checked grid17x3x1 block0322_0_0)

theorem solved0434 : Job ⟨17,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0434) (checked grid17x3x1 block0434_0_0)

theorem solved0436 : Job ⟨17,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0436) (checked grid17x3x1 block0436_0_0)

theorem solved0323 : Job ⟨17,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0323) (checked grid17x3x1 block0323_0_0)

theorem solved0283 : Job ⟨17,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0283) (checked grid17x3x1 block0283_0_0)

theorem solved0591 : Job ⟨17,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0591) (checked grid17x3x1 block0591_0_0)

theorem solved0324 : Job ⟨17,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0324) (checked grid17x3x1 block0324_0_0)

theorem solved0168 : Job ⟨17,3,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0168) (checked grid17x3x1 block0168_0_0)

theorem solved0803 : Job ⟨17,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan0803) (checked grid17x3x1 block0803_0_0)

theorem solved0325 : Job ⟨17,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0325) (checked grid17x3x1 block0325_0_0)

theorem solved0130 : Job ⟨17,3,1⟩ ⟨12,3,1⟩ :=
  branch_root (p := plan0130) (checked grid17x3x1 block0130_0_0)

theorem solved1088 : Job ⟨17,3,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan1088) (checked grid17x3x1 block1088_0_0)

theorem solved0326 : Job ⟨17,3,1⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0326) (checked grid17x3x1 block0326_0_0)

theorem solved0089 : Job ⟨17,3,1⟩ ⟨13,3,1⟩ :=
  branch_root (p := plan0089) (checked grid17x3x1 block0089_0_0)

theorem solved1304 : Job ⟨17,3,1⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan1304) (checked grid17x3x1 block1304_0_0)

theorem solved0327 : Job ⟨17,3,1⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0327) (checked grid17x3x1 block0327_0_0)

theorem solved0066 : Job ⟨17,3,1⟩ ⟨14,3,1⟩ :=
  branch_root (p := plan0066) (checked grid17x3x1 block0066_0_0)

theorem solved1588 : Job ⟨17,3,1⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan1588) (checked grid17x3x1 block1588_0_0)

theorem solved0328 : Job ⟨17,3,1⟩ ⟨15,2,1⟩ :=
  branch_root (p := plan0328) (checked grid17x3x1 block0328_0_0)

theorem solved1822 : Job ⟨17,3,1⟩ ⟨16,1,1⟩ :=
  branch_root (p := plan1822) (checked grid17x3x1 block1822_0_0)

theorem solved0329 : Job ⟨17,3,1⟩ ⟨16,2,1⟩ :=
  branch_root (p := plan0329) (checked grid17x3x1 block0329_0_0)

theorem done17x3x1 : Done ⟨17,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨12,3,1⟩,⟨13,1,1⟩,⟨13,2,1⟩,⟨13,3,1⟩,⟨14,1,1⟩,⟨14,2,1⟩,⟨14,3,1⟩,⟨15,1,1⟩,⟨15,2,1⟩,⟨16,1,1⟩,⟨16,2,1⟩]) (by decide +kernel)
    (cons_job solved0316
    (cons_job solved1820
    (cons_job solved0048
    (cons_job solved0317
    (cons_job solved1585
    (cons_job solved0068
    (cons_job solved0318
    (cons_job solved1299
    (cons_job solved0091
    (cons_job solved0319
    (cons_job solved1084
    (cons_job solved0132
    (cons_job solved0320
    (cons_job solved0801
    (cons_job solved0170
    (cons_job solved0321
    (cons_job solved0588
    (cons_job solved0285
    (cons_job solved0322
    (cons_job solved0434
    (cons_job solved0436
    (cons_job solved0323
    (cons_job solved0283
    (cons_job solved0591
    (cons_job solved0324
    (cons_job solved0168
    (cons_job solved0803
    (cons_job solved0325
    (cons_job solved0130
    (cons_job solved1088
    (cons_job solved0326
    (cons_job solved0089
    (cons_job solved1304
    (cons_job solved0327
    (cons_job solved0066
    (cons_job solved1588
    (cons_job solved0328
    (cons_job solved1822
    (cons_job solved0329
    (nil_jobs _))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
