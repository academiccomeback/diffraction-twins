import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0103
import Diffraction.Enumeration.Checks.Batch0104
import Diffraction.Enumeration.Checks.Batch0105
import Diffraction.Enumeration.Checks.Batch0106
import Diffraction.Enumeration.Checks.Batch0107
import Diffraction.Enumeration.Checks.Batch0108
import Diffraction.Enumeration.Checks.Batch0109
import Diffraction.Enumeration.Checks.Batch0110
import Diffraction.Enumeration.Checks.Batch0111
import Diffraction.Enumeration.Checks.Batch0112
import Diffraction.Enumeration.Checks.Batch0113
import Diffraction.Enumeration.Checks.Batch0114
import Diffraction.Enumeration.Checks.Batch0115

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved0127 : Job ⟨9,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0127) (branch_split (p := plan0127) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0127) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0127) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0127_3_0)
        (branch_split (p := plan0127) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0127_4_2)
          (checked grid9x6x1 block0127_4_3)))
      (branch_split (p := plan0127) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0127_3_2)
        (branch_split (p := plan0127) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0127) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0127_5_12)
            (branch_split (p := plan0127) (n := 5) (j := 13) (by decide +kernel)
              (checked grid9x6x1 block0127_6_26)
              (checked grid9x6x1 block0127_6_27)))
          (branch_split (p := plan0127) (n := 4) (j := 7) (by decide +kernel)
            (checked grid9x6x1 block0127_5_14)
            (checked grid9x6x1 block0127_5_15)))))
    (branch_split (p := plan0127) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0127) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0127) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0127_4_8)
          (branch_split (p := plan0127) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0127_5_18)
            (checked grid9x6x1 block0127_5_19)))
        (branch_split (p := plan0127) (n := 3) (j := 5) (by decide +kernel)
          (checked grid9x6x1 block0127_4_10)
          (branch_split (p := plan0127) (n := 4) (j := 11) (by decide +kernel)
            (checked grid9x6x1 block0127_5_22)
            (checked grid9x6x1 block0127_5_23))))
      (branch_split (p := plan0127) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0127) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0127_4_12)
          (branch_split (p := plan0127) (n := 4) (j := 13) (by decide +kernel)
            (checked grid9x6x1 block0127_5_26)
            (checked grid9x6x1 block0127_5_27)))
        (branch_split (p := plan0127) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0127) (n := 4) (j := 14) (by decide +kernel)
            (checked grid9x6x1 block0127_5_28)
            (checked grid9x6x1 block0127_5_29))
          (branch_split (p := plan0127) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0127_5_30)
            (branch_split (p := plan0127) (n := 5) (j := 31) (by decide +kernel)
              (branch_split (p := plan0127) (n := 6) (j := 62) (by decide +kernel)
              (checked grid9x6x1 block0127_7_124)
              (checked grid9x6x1 block0127_7_125))
              (checked grid9x6x1 block0127_6_63)))))))

theorem solved0306 : Job ⟨9,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0306) (branch_split (p := plan0306) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x6x1 block0306_1_0)
    (checked grid9x6x1 block0306_1_1))

theorem solved0784 : Job ⟨9,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan0784) (checked grid9x6x1 block0784_0_0)

theorem solved1398 : Job ⟨9,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1398) (checked grid9x6x1 block1398_0_0)

theorem solved2071 : Job ⟨9,6,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2071) (checked grid9x6x1 block2071_0_0)

theorem solved0141 : Job ⟨9,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0141) (checked grid9x6x1 block0141_0_0)

theorem solved0184 : Job ⟨9,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0184) (branch_split (p := plan0184) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0184) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0184) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0184) (n := 3) (j := 0) (by decide +kernel)
          (checked grid9x6x1 block0184_4_0)
          (checked grid9x6x1 block0184_4_1))
        (branch_split (p := plan0184) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0184_4_2)
          (checked grid9x6x1 block0184_4_3)))
      (branch_split (p := plan0184) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0184_3_2)
        (branch_split (p := plan0184) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0184) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0184_5_12)
            (checked grid9x6x1 block0184_5_13))
          (checked grid9x6x1 block0184_4_7))))
    (branch_split (p := plan0184) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0184) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0184) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0184_4_8)
          (branch_split (p := plan0184) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0184_5_18)
            (checked grid9x6x1 block0184_5_19)))
        (branch_split (p := plan0184) (n := 3) (j := 5) (by decide +kernel)
          (checked grid9x6x1 block0184_4_10)
          (checked grid9x6x1 block0184_4_11)))
      (branch_split (p := plan0184) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0184) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0184_4_12)
          (checked grid9x6x1 block0184_4_13))
        (branch_split (p := plan0184) (n := 3) (j := 7) (by decide +kernel)
          (checked grid9x6x1 block0184_4_14)
          (branch_split (p := plan0184) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0184_5_30)
            (checked grid9x6x1 block0184_5_31))))))

theorem solved0410 : Job ⟨9,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0410) (branch_split (p := plan0410) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0410) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0410) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0410_3_0)
        (branch_split (p := plan0410) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0410_4_2)
          (checked grid9x6x1 block0410_4_3)))
      (branch_split (p := plan0410) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0410_3_2)
        (branch_split (p := plan0410) (n := 3) (j := 3) (by decide +kernel)
          (checked grid9x6x1 block0410_4_6)
          (checked grid9x6x1 block0410_4_7))))
    (branch_split (p := plan0410) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0410) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0410) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0410_4_8)
          (checked grid9x6x1 block0410_4_9))
        (branch_split (p := plan0410) (n := 3) (j := 5) (by decide +kernel)
          (checked grid9x6x1 block0410_4_10)
          (checked grid9x6x1 block0410_4_11)))
      (branch_split (p := plan0410) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0410) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0410_4_12)
          (checked grid9x6x1 block0410_4_13))
        (branch_split (p := plan0410) (n := 3) (j := 7) (by decide +kernel)
          (checked grid9x6x1 block0410_4_14)
          (branch_split (p := plan0410) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0410_5_30)
            (checked grid9x6x1 block0410_5_31))))))

theorem solved0641 : Job ⟨9,6,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan0641) (branch_split (p := plan0641) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0641) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0641) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0641_3_0)
        (checked grid9x6x1 block0641_3_1))
      (branch_split (p := plan0641) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0641_3_2)
        (checked grid9x6x1 block0641_3_3)))
    (branch_split (p := plan0641) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0641) (n := 2) (j := 2) (by decide +kernel)
        (checked grid9x6x1 block0641_3_4)
        (checked grid9x6x1 block0641_3_5))
      (branch_split (p := plan0641) (n := 2) (j := 3) (by decide +kernel)
        (checked grid9x6x1 block0641_3_6)
        (branch_split (p := plan0641) (n := 3) (j := 7) (by decide +kernel)
          (checked grid9x6x1 block0641_4_14)
          (checked grid9x6x1 block0641_4_15)))))

theorem solved1062 : Job ⟨9,6,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1062) (branch_split (p := plan1062) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x6x1 block1062_1_0)
    (checked grid9x6x1 block1062_1_1))

theorem solved1540 : Job ⟨9,6,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1540) (checked grid9x6x1 block1540_0_0)

theorem solved0404 : Job ⟨9,6,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0404) (checked grid9x6x1 block0404_0_0)

theorem solved0411 : Job ⟨9,6,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0411) (branch_split (p := plan0411) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0411) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0411) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0411) (n := 3) (j := 0) (by decide +kernel)
          (checked grid9x6x1 block0411_4_0)
          (branch_split (p := plan0411) (n := 4) (j := 1) (by decide +kernel)
            (checked grid9x6x1 block0411_5_2)
            (checked grid9x6x1 block0411_5_3)))
        (branch_split (p := plan0411) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 2) (by decide +kernel)
            (checked grid9x6x1 block0411_5_4)
            (checked grid9x6x1 block0411_5_5))
          (branch_split (p := plan0411) (n := 4) (j := 3) (by decide +kernel)
            (checked grid9x6x1 block0411_5_6)
            (checked grid9x6x1 block0411_5_7))))
      (branch_split (p := plan0411) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0411) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 4) (by decide +kernel)
            (checked grid9x6x1 block0411_5_8)
            (checked grid9x6x1 block0411_5_9))
          (branch_split (p := plan0411) (n := 4) (j := 5) (by decide +kernel)
            (checked grid9x6x1 block0411_5_10)
            (branch_split (p := plan0411) (n := 5) (j := 11) (by decide +kernel)
              (checked grid9x6x1 block0411_6_22)
              (checked grid9x6x1 block0411_6_23))))
        (branch_split (p := plan0411) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0411_5_12)
            (branch_split (p := plan0411) (n := 5) (j := 13) (by decide +kernel)
              (checked grid9x6x1 block0411_6_26)
              (checked grid9x6x1 block0411_6_27)))
          (branch_split (p := plan0411) (n := 4) (j := 7) (by decide +kernel)
            (checked grid9x6x1 block0411_5_14)
            (branch_split (p := plan0411) (n := 5) (j := 15) (by decide +kernel)
              (checked grid9x6x1 block0411_6_30)
              (checked grid9x6x1 block0411_6_31))))))
    (branch_split (p := plan0411) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0411) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0411) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 8) (by decide +kernel)
            (checked grid9x6x1 block0411_5_16)
            (checked grid9x6x1 block0411_5_17))
          (branch_split (p := plan0411) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0411_5_18)
            (branch_split (p := plan0411) (n := 5) (j := 19) (by decide +kernel)
              (checked grid9x6x1 block0411_6_38)
              (checked grid9x6x1 block0411_6_39))))
        (branch_split (p := plan0411) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 10) (by decide +kernel)
            (checked grid9x6x1 block0411_5_20)
            (branch_split (p := plan0411) (n := 5) (j := 21) (by decide +kernel)
              (checked grid9x6x1 block0411_6_42)
              (checked grid9x6x1 block0411_6_43)))
          (branch_split (p := plan0411) (n := 4) (j := 11) (by decide +kernel)
            (checked grid9x6x1 block0411_5_22)
            (branch_split (p := plan0411) (n := 5) (j := 23) (by decide +kernel)
              (checked grid9x6x1 block0411_6_46)
              (checked grid9x6x1 block0411_6_47)))))
      (branch_split (p := plan0411) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0411) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 12) (by decide +kernel)
            (checked grid9x6x1 block0411_5_24)
            (checked grid9x6x1 block0411_5_25))
          (branch_split (p := plan0411) (n := 4) (j := 13) (by decide +kernel)
            (checked grid9x6x1 block0411_5_26)
            (branch_split (p := plan0411) (n := 5) (j := 27) (by decide +kernel)
              (checked grid9x6x1 block0411_6_54)
              (checked grid9x6x1 block0411_6_55))))
        (branch_split (p := plan0411) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0411) (n := 4) (j := 14) (by decide +kernel)
            (checked grid9x6x1 block0411_5_28)
            (branch_split (p := plan0411) (n := 5) (j := 29) (by decide +kernel)
              (checked grid9x6x1 block0411_6_58)
              (checked grid9x6x1 block0411_6_59)))
          (branch_split (p := plan0411) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0411) (n := 5) (j := 30) (by decide +kernel)
              (checked grid9x6x1 block0411_6_60)
              (branch_split (p := plan0411) (n := 6) (j := 61) (by decide +kernel)
              (checked grid9x6x1 block0411_7_122)
              (checked grid9x6x1 block0411_7_123)))
            (branch_split (p := plan0411) (n := 5) (j := 31) (by decide +kernel)
              (branch_split (p := plan0411) (n := 6) (j := 62) (by decide +kernel)
              (checked grid9x6x1 block0411_7_124)
              (checked grid9x6x1 block0411_7_125))
              (branch_split (p := plan0411) (n := 6) (j := 63) (by decide +kernel)
              (checked grid9x6x1 block0411_7_126)
              (checked grid9x6x1 block0411_7_127))))))))

theorem solved0469 : Job ⟨9,6,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0469) (branch_split (p := plan0469) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0469) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0469) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0469) (n := 3) (j := 0) (by decide +kernel)
          (checked grid9x6x1 block0469_4_0)
          (checked grid9x6x1 block0469_4_1))
        (branch_split (p := plan0469) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0469_4_2)
          (branch_split (p := plan0469) (n := 4) (j := 3) (by decide +kernel)
            (checked grid9x6x1 block0469_5_6)
            (checked grid9x6x1 block0469_5_7))))
      (branch_split (p := plan0469) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0469) (n := 3) (j := 2) (by decide +kernel)
          (checked grid9x6x1 block0469_4_4)
          (branch_split (p := plan0469) (n := 4) (j := 5) (by decide +kernel)
            (checked grid9x6x1 block0469_5_10)
            (checked grid9x6x1 block0469_5_11)))
        (branch_split (p := plan0469) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0469) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0469_5_12)
            (branch_split (p := plan0469) (n := 5) (j := 13) (by decide +kernel)
              (checked grid9x6x1 block0469_6_26)
              (checked grid9x6x1 block0469_6_27)))
          (branch_split (p := plan0469) (n := 4) (j := 7) (by decide +kernel)
            (checked grid9x6x1 block0469_5_14)
            (branch_split (p := plan0469) (n := 5) (j := 15) (by decide +kernel)
              (checked grid9x6x1 block0469_6_30)
              (checked grid9x6x1 block0469_6_31))))))
    (branch_split (p := plan0469) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0469) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0469) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0469_4_8)
          (branch_split (p := plan0469) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0469_5_18)
            (checked grid9x6x1 block0469_5_19)))
        (branch_split (p := plan0469) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0469) (n := 4) (j := 10) (by decide +kernel)
            (checked grid9x6x1 block0469_5_20)
            (checked grid9x6x1 block0469_5_21))
          (branch_split (p := plan0469) (n := 4) (j := 11) (by decide +kernel)
            (checked grid9x6x1 block0469_5_22)
            (checked grid9x6x1 block0469_5_23))))
      (branch_split (p := plan0469) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0469) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0469) (n := 4) (j := 12) (by decide +kernel)
            (checked grid9x6x1 block0469_5_24)
            (checked grid9x6x1 block0469_5_25))
          (branch_split (p := plan0469) (n := 4) (j := 13) (by decide +kernel)
            (checked grid9x6x1 block0469_5_26)
            (checked grid9x6x1 block0469_5_27)))
        (branch_split (p := plan0469) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0469) (n := 4) (j := 14) (by decide +kernel)
            (checked grid9x6x1 block0469_5_28)
            (branch_split (p := plan0469) (n := 5) (j := 29) (by decide +kernel)
              (checked grid9x6x1 block0469_6_58)
              (checked grid9x6x1 block0469_6_59)))
          (branch_split (p := plan0469) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0469) (n := 5) (j := 30) (by decide +kernel)
              (checked grid9x6x1 block0469_6_60)
              (checked grid9x6x1 block0469_6_61))
            (branch_split (p := plan0469) (n := 5) (j := 31) (by decide +kernel)
              (checked grid9x6x1 block0469_6_62)
              (checked grid9x6x1 block0469_6_63)))))))

theorem solved0577 : Job ⟨9,6,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan0577) (branch_split (p := plan0577) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0577) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0577) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0577_3_0)
        (checked grid9x6x1 block0577_3_1))
      (branch_split (p := plan0577) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0577_3_2)
        (branch_split (p := plan0577) (n := 3) (j := 3) (by decide +kernel)
          (checked grid9x6x1 block0577_4_6)
          (checked grid9x6x1 block0577_4_7))))
    (branch_split (p := plan0577) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0577) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0577) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0577_4_8)
          (checked grid9x6x1 block0577_4_9))
        (checked grid9x6x1 block0577_3_5))
      (branch_split (p := plan0577) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0577) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0577_4_12)
          (checked grid9x6x1 block0577_4_13))
        (branch_split (p := plan0577) (n := 3) (j := 7) (by decide +kernel)
          (checked grid9x6x1 block0577_4_14)
          (branch_split (p := plan0577) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0577_5_30)
            (checked grid9x6x1 block0577_5_31))))))

theorem solved0642 : Job ⟨9,6,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan0642) (branch_split (p := plan0642) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0642) (n := 1) (j := 0) (by decide +kernel)
      (checked grid9x6x1 block0642_2_0)
      (checked grid9x6x1 block0642_2_1))
    (branch_split (p := plan0642) (n := 1) (j := 1) (by decide +kernel)
      (checked grid9x6x1 block0642_2_2)
      (branch_split (p := plan0642) (n := 2) (j := 3) (by decide +kernel)
        (checked grid9x6x1 block0642_3_6)
        (checked grid9x6x1 block0642_3_7))))

theorem solved0821 : Job ⟨9,6,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan0821) (checked grid9x6x1 block0821_0_0)

theorem solved0829 : Job ⟨9,6,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0829) (checked grid9x6x1 block0829_0_0)

theorem solved0643 : Job ⟨9,6,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0643) (branch_split (p := plan0643) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0643) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0643) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0643_3_0)
        (branch_split (p := plan0643) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0643_4_2)
          (branch_split (p := plan0643) (n := 4) (j := 3) (by decide +kernel)
            (checked grid9x6x1 block0643_5_6)
            (checked grid9x6x1 block0643_5_7))))
      (branch_split (p := plan0643) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0643) (n := 3) (j := 2) (by decide +kernel)
          (checked grid9x6x1 block0643_4_4)
          (branch_split (p := plan0643) (n := 4) (j := 5) (by decide +kernel)
            (checked grid9x6x1 block0643_5_10)
            (checked grid9x6x1 block0643_5_11)))
        (branch_split (p := plan0643) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0643) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0643_5_12)
            (checked grid9x6x1 block0643_5_13))
          (branch_split (p := plan0643) (n := 4) (j := 7) (by decide +kernel)
            (checked grid9x6x1 block0643_5_14)
            (branch_split (p := plan0643) (n := 5) (j := 15) (by decide +kernel)
              (checked grid9x6x1 block0643_6_30)
              (checked grid9x6x1 block0643_6_31))))))
    (branch_split (p := plan0643) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0643) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0643) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0643_4_8)
          (branch_split (p := plan0643) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0643_5_18)
            (checked grid9x6x1 block0643_5_19)))
        (branch_split (p := plan0643) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0643) (n := 4) (j := 10) (by decide +kernel)
            (checked grid9x6x1 block0643_5_20)
            (checked grid9x6x1 block0643_5_21))
          (branch_split (p := plan0643) (n := 4) (j := 11) (by decide +kernel)
            (checked grid9x6x1 block0643_5_22)
            (branch_split (p := plan0643) (n := 5) (j := 23) (by decide +kernel)
              (checked grid9x6x1 block0643_6_46)
              (checked grid9x6x1 block0643_6_47)))))
      (branch_split (p := plan0643) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0643) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0643) (n := 4) (j := 12) (by decide +kernel)
            (checked grid9x6x1 block0643_5_24)
            (checked grid9x6x1 block0643_5_25))
          (branch_split (p := plan0643) (n := 4) (j := 13) (by decide +kernel)
            (checked grid9x6x1 block0643_5_26)
            (branch_split (p := plan0643) (n := 5) (j := 27) (by decide +kernel)
              (checked grid9x6x1 block0643_6_54)
              (checked grid9x6x1 block0643_6_55))))
        (branch_split (p := plan0643) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0643) (n := 4) (j := 14) (by decide +kernel)
            (checked grid9x6x1 block0643_5_28)
            (branch_split (p := plan0643) (n := 5) (j := 29) (by decide +kernel)
              (checked grid9x6x1 block0643_6_58)
              (checked grid9x6x1 block0643_6_59)))
          (branch_split (p := plan0643) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0643_5_30)
            (branch_split (p := plan0643) (n := 5) (j := 31) (by decide +kernel)
              (checked grid9x6x1 block0643_6_62)
              (checked grid9x6x1 block0643_6_63)))))))

theorem solved0578 : Job ⟨9,6,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0578) (branch_split (p := plan0578) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0578) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0578) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0578_3_0)
        (branch_split (p := plan0578) (n := 3) (j := 1) (by decide +kernel)
          (checked grid9x6x1 block0578_4_2)
          (checked grid9x6x1 block0578_4_3)))
      (branch_split (p := plan0578) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0578) (n := 3) (j := 2) (by decide +kernel)
          (checked grid9x6x1 block0578_4_4)
          (branch_split (p := plan0578) (n := 4) (j := 5) (by decide +kernel)
            (checked grid9x6x1 block0578_5_10)
            (checked grid9x6x1 block0578_5_11)))
        (branch_split (p := plan0578) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0578) (n := 4) (j := 6) (by decide +kernel)
            (checked grid9x6x1 block0578_5_12)
            (checked grid9x6x1 block0578_5_13))
          (branch_split (p := plan0578) (n := 4) (j := 7) (by decide +kernel)
            (checked grid9x6x1 block0578_5_14)
            (branch_split (p := plan0578) (n := 5) (j := 15) (by decide +kernel)
              (checked grid9x6x1 block0578_6_30)
              (checked grid9x6x1 block0578_6_31))))))
    (branch_split (p := plan0578) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0578) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0578) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0578_4_8)
          (branch_split (p := plan0578) (n := 4) (j := 9) (by decide +kernel)
            (checked grid9x6x1 block0578_5_18)
            (checked grid9x6x1 block0578_5_19)))
        (branch_split (p := plan0578) (n := 3) (j := 5) (by decide +kernel)
          (checked grid9x6x1 block0578_4_10)
          (branch_split (p := plan0578) (n := 4) (j := 11) (by decide +kernel)
            (checked grid9x6x1 block0578_5_22)
            (branch_split (p := plan0578) (n := 5) (j := 23) (by decide +kernel)
              (checked grid9x6x1 block0578_6_46)
              (checked grid9x6x1 block0578_6_47)))))
      (branch_split (p := plan0578) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0578) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0578) (n := 4) (j := 12) (by decide +kernel)
            (checked grid9x6x1 block0578_5_24)
            (checked grid9x6x1 block0578_5_25))
          (branch_split (p := plan0578) (n := 4) (j := 13) (by decide +kernel)
            (checked grid9x6x1 block0578_5_26)
            (branch_split (p := plan0578) (n := 5) (j := 27) (by decide +kernel)
              (checked grid9x6x1 block0578_6_54)
              (checked grid9x6x1 block0578_6_55))))
        (branch_split (p := plan0578) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0578) (n := 4) (j := 14) (by decide +kernel)
            (checked grid9x6x1 block0578_5_28)
            (branch_split (p := plan0578) (n := 5) (j := 29) (by decide +kernel)
              (checked grid9x6x1 block0578_6_58)
              (checked grid9x6x1 block0578_6_59)))
          (branch_split (p := plan0578) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0578_5_30)
            (branch_split (p := plan0578) (n := 5) (j := 31) (by decide +kernel)
              (checked grid9x6x1 block0578_6_62)
              (checked grid9x6x1 block0578_6_63)))))))

theorem solved0470 : Job ⟨9,6,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0470) (branch_split (p := plan0470) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0470) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0470) (n := 2) (j := 0) (by decide +kernel)
        (checked grid9x6x1 block0470_3_0)
        (checked grid9x6x1 block0470_3_1))
      (branch_split (p := plan0470) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0470_3_2)
        (branch_split (p := plan0470) (n := 3) (j := 3) (by decide +kernel)
          (checked grid9x6x1 block0470_4_6)
          (checked grid9x6x1 block0470_4_7))))
    (branch_split (p := plan0470) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0470) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0470) (n := 3) (j := 4) (by decide +kernel)
          (checked grid9x6x1 block0470_4_8)
          (checked grid9x6x1 block0470_4_9))
        (branch_split (p := plan0470) (n := 3) (j := 5) (by decide +kernel)
          (checked grid9x6x1 block0470_4_10)
          (checked grid9x6x1 block0470_4_11)))
      (branch_split (p := plan0470) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0470) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0470_4_12)
          (checked grid9x6x1 block0470_4_13))
        (branch_split (p := plan0470) (n := 3) (j := 7) (by decide +kernel)
          (checked grid9x6x1 block0470_4_14)
          (branch_split (p := plan0470) (n := 4) (j := 15) (by decide +kernel)
            (checked grid9x6x1 block0470_5_30)
            (checked grid9x6x1 block0470_5_31))))))

theorem solved0412 : Job ⟨9,6,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0412) (branch_split (p := plan0412) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0412) (n := 1) (j := 0) (by decide +kernel)
      (checked grid9x6x1 block0412_2_0)
      (checked grid9x6x1 block0412_2_1))
    (branch_split (p := plan0412) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0412) (n := 2) (j := 2) (by decide +kernel)
        (checked grid9x6x1 block0412_3_4)
        (checked grid9x6x1 block0412_3_5))
      (branch_split (p := plan0412) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0412) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0412_4_12)
          (checked grid9x6x1 block0412_4_13))
        (checked grid9x6x1 block0412_3_7))))

theorem solved0400 : Job ⟨9,6,1⟩ ⟨6,6,1⟩ :=
  branch_root (p := plan0400) (checked grid9x6x1 block0400_0_0)

theorem solved1554 : Job ⟨9,6,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1554) (checked grid9x6x1 block1554_0_0)

theorem solved1063 : Job ⟨9,6,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1063) (checked grid9x6x1 block1063_0_0)

theorem solved0644 : Job ⟨9,6,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0644) (branch_split (p := plan0644) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x6x1 block0644_1_0)
    (checked grid9x6x1 block0644_1_1))

theorem solved0413 : Job ⟨9,6,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0413) (branch_split (p := plan0413) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0413) (n := 1) (j := 0) (by decide +kernel)
      (checked grid9x6x1 block0413_2_0)
      (checked grid9x6x1 block0413_2_1))
    (branch_split (p := plan0413) (n := 1) (j := 1) (by decide +kernel)
      (checked grid9x6x1 block0413_2_2)
      (checked grid9x6x1 block0413_2_3)))

theorem solved0185 : Job ⟨9,6,1⟩ ⟨7,5,1⟩ :=
  branch_root (p := plan0185) (branch_split (p := plan0185) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0185) (n := 1) (j := 0) (by decide +kernel)
      (checked grid9x6x1 block0185_2_0)
      (branch_split (p := plan0185) (n := 2) (j := 1) (by decide +kernel)
        (checked grid9x6x1 block0185_3_2)
        (branch_split (p := plan0185) (n := 3) (j := 3) (by decide +kernel)
          (checked grid9x6x1 block0185_4_6)
          (checked grid9x6x1 block0185_4_7))))
    (branch_split (p := plan0185) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0185) (n := 2) (j := 2) (by decide +kernel)
        (checked grid9x6x1 block0185_3_4)
        (checked grid9x6x1 block0185_3_5))
      (branch_split (p := plan0185) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0185) (n := 3) (j := 6) (by decide +kernel)
          (checked grid9x6x1 block0185_4_12)
          (checked grid9x6x1 block0185_4_13))
        (checked grid9x6x1 block0185_3_7))))

theorem solved2080 : Job ⟨9,6,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2080) (checked grid9x6x1 block2080_0_0)

theorem solved1399 : Job ⟨9,6,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1399) (checked grid9x6x1 block1399_0_0)

theorem solved0785 : Job ⟨9,6,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0785) (checked grid9x6x1 block0785_0_0)

theorem solved0307 : Job ⟨9,6,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0307) (branch_split (p := plan0307) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x6x1 block0307_1_0)
    (checked grid9x6x1 block0307_1_1))

theorem solved0128 : Job ⟨9,6,1⟩ ⟨8,5,1⟩ :=
  branch_root (p := plan0128) (branch_split (p := plan0128) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x6x1 block0128_1_0)
    (branch_split (p := plan0128) (n := 1) (j := 1) (by decide +kernel)
      (checked grid9x6x1 block0128_2_2)
      (checked grid9x6x1 block0128_2_3)))

theorem solved2496 : Job ⟨9,6,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2496) (checked grid9x6x1 block2496_0_0)

theorem solved1881 : Job ⟨9,6,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1881) (checked grid9x6x1 block1881_0_0)

theorem solved1036 : Job ⟨9,6,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan1036) (checked grid9x6x1 block1036_0_0)

theorem done9x6x1 : Done ⟨9,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨6,6,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨7,5,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨8,5,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩]) (by decide +kernel)
    (cons_job solved0127
    (cons_job solved0306
    (cons_job solved0784
    (cons_job solved1398
    (cons_job solved2071
    (cons_job solved0141
    (cons_job solved0184
    (cons_job solved0410
    (cons_job solved0641
    (cons_job solved1062
    (cons_job solved1540
    (cons_job solved0404
    (cons_job solved0411
    (cons_job solved0469
    (cons_job solved0577
    (cons_job solved0642
    (cons_job solved0821
    (cons_job solved0829
    (cons_job solved0643
    (cons_job solved0578
    (cons_job solved0470
    (cons_job solved0412
    (cons_job solved0400
    (cons_job solved1554
    (cons_job solved1063
    (cons_job solved0644
    (cons_job solved0413
    (cons_job solved0185
    (cons_job solved2080
    (cons_job solved1399
    (cons_job solved0785
    (cons_job solved0307
    (cons_job solved0128
    (cons_job solved2496
    (cons_job solved1881
    (cons_job solved1036
    (nil_jobs _)))))))))))))))))))))))))))))))))))))

theorem solved0192 : Job ⟨18,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0192) (checked grid18x3x1 block0192_0_0)

theorem solved1678 : Job ⟨18,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1678) (checked grid18x3x1 block1678_0_0)

theorem solved0029 : Job ⟨18,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0029) (checked grid18x3x1 block0029_0_0)

theorem solved0193 : Job ⟨18,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0193) (checked grid18x3x1 block0193_0_0)

theorem solved1433 : Job ⟨18,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1433) (checked grid18x3x1 block1433_0_0)

theorem solved0041 : Job ⟨18,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0041) (checked grid18x3x1 block0041_0_0)

theorem solved0194 : Job ⟨18,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0194) (checked grid18x3x1 block0194_0_0)

theorem solved1203 : Job ⟨18,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1203) (checked grid18x3x1 block1203_0_0)

theorem solved0060 : Job ⟨18,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0060) (checked grid18x3x1 block0060_0_0)

theorem solved0195 : Job ⟨18,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0195) (checked grid18x3x1 block0195_0_0)

theorem solved0949 : Job ⟨18,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0949) (checked grid18x3x1 block0949_0_0)

theorem solved0082 : Job ⟨18,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0082) (checked grid18x3x1 block0082_0_0)

theorem solved0196 : Job ⟨18,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0196) (checked grid18x3x1 block0196_0_0)

theorem solved0718 : Job ⟨18,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0718) (checked grid18x3x1 block0718_0_0)

theorem solved0110 : Job ⟨18,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0110) (checked grid18x3x1 block0110_0_0)

theorem solved0197 : Job ⟨18,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0197) (checked grid18x3x1 block0197_0_0)

theorem solved0536 : Job ⟨18,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0536) (checked grid18x3x1 block0536_0_0)

theorem solved0159 : Job ⟨18,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0159) (checked grid18x3x1 block0159_0_0)

theorem solved0198 : Job ⟨18,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0198) (checked grid18x3x1 block0198_0_0)

theorem solved0375 : Job ⟨18,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0375) (checked grid18x3x1 block0375_0_0)

theorem solved0260 : Job ⟨18,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan0260) (checked grid18x3x1 block0260_0_0)

theorem solved0199 : Job ⟨18,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0199) (checked grid18x3x1 block0199_0_0)

theorem solved0256 : Job ⟨18,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0256) (checked grid18x3x1 block0256_0_0)

theorem solved0376 : Job ⟨18,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan0376) (checked grid18x3x1 block0376_0_0)

theorem solved0200 : Job ⟨18,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0200) (checked grid18x3x1 block0200_0_0)

theorem solved0157 : Job ⟨18,3,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0157) (checked grid18x3x1 block0157_0_0)

theorem solved0544 : Job ⟨18,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan0544) (checked grid18x3x1 block0544_0_0)

theorem solved0201 : Job ⟨18,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0201) (checked grid18x3x1 block0201_0_0)

theorem solved0107 : Job ⟨18,3,1⟩ ⟨12,3,1⟩ :=
  branch_root (p := plan0107) (checked grid18x3x1 block0107_0_0)

theorem solved0734 : Job ⟨18,3,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan0734) (checked grid18x3x1 block0734_0_0)

theorem solved0202 : Job ⟨18,3,1⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0202) (checked grid18x3x1 block0202_0_0)

theorem solved0080 : Job ⟨18,3,1⟩ ⟨13,3,1⟩ :=
  branch_root (p := plan0080) (checked grid18x3x1 block0080_0_0)

theorem solved0961 : Job ⟨18,3,1⟩ ⟨14,1,1⟩ :=
  branch_root (p := plan0961) (checked grid18x3x1 block0961_0_0)

theorem solved0203 : Job ⟨18,3,1⟩ ⟨14,2,1⟩ :=
  branch_root (p := plan0203) (checked grid18x3x1 block0203_0_0)

theorem solved0058 : Job ⟨18,3,1⟩ ⟨14,3,1⟩ :=
  branch_root (p := plan0058) (checked grid18x3x1 block0058_0_0)

theorem solved1216 : Job ⟨18,3,1⟩ ⟨15,1,1⟩ :=
  branch_root (p := plan1216) (checked grid18x3x1 block1216_0_0)

theorem solved0204 : Job ⟨18,3,1⟩ ⟨15,2,1⟩ :=
  branch_root (p := plan0204) (checked grid18x3x1 block0204_0_0)

theorem solved0040 : Job ⟨18,3,1⟩ ⟨15,3,1⟩ :=
  branch_root (p := plan0040) (checked grid18x3x1 block0040_0_0)

theorem solved1454 : Job ⟨18,3,1⟩ ⟨16,1,1⟩ :=
  branch_root (p := plan1454) (checked grid18x3x1 block1454_0_0)

theorem solved0205 : Job ⟨18,3,1⟩ ⟨16,2,1⟩ :=
  branch_root (p := plan0205) (checked grid18x3x1 block0205_0_0)

theorem solved1685 : Job ⟨18,3,1⟩ ⟨17,1,1⟩ :=
  branch_root (p := plan1685) (checked grid18x3x1 block1685_0_0)

theorem solved0206 : Job ⟨18,3,1⟩ ⟨17,2,1⟩ :=
  branch_root (p := plan0206) (checked grid18x3x1 block0206_0_0)

theorem done18x3x1 : Done ⟨18,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨12,3,1⟩,⟨13,1,1⟩,⟨13,2,1⟩,⟨13,3,1⟩,⟨14,1,1⟩,⟨14,2,1⟩,⟨14,3,1⟩,⟨15,1,1⟩,⟨15,2,1⟩,⟨15,3,1⟩,⟨16,1,1⟩,⟨16,2,1⟩,⟨17,1,1⟩,⟨17,2,1⟩]) (by decide +kernel)
    (cons_job solved0192
    (cons_job solved1678
    (cons_job solved0029
    (cons_job solved0193
    (cons_job solved1433
    (cons_job solved0041
    (cons_job solved0194
    (cons_job solved1203
    (cons_job solved0060
    (cons_job solved0195
    (cons_job solved0949
    (cons_job solved0082
    (cons_job solved0196
    (cons_job solved0718
    (cons_job solved0110
    (cons_job solved0197
    (cons_job solved0536
    (cons_job solved0159
    (cons_job solved0198
    (cons_job solved0375
    (cons_job solved0260
    (cons_job solved0199
    (cons_job solved0256
    (cons_job solved0376
    (cons_job solved0200
    (cons_job solved0157
    (cons_job solved0544
    (cons_job solved0201
    (cons_job solved0107
    (cons_job solved0734
    (cons_job solved0202
    (cons_job solved0080
    (cons_job solved0961
    (cons_job solved0203
    (cons_job solved0058
    (cons_job solved1216
    (cons_job solved0204
    (cons_job solved0040
    (cons_job solved1454
    (cons_job solved0205
    (cons_job solved1685
    (cons_job solved0206
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
