import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0136
import Diffraction.Enumeration.Checks.Batch0137
import Diffraction.Enumeration.Checks.Batch0138
import Diffraction.Enumeration.Checks.Batch0139
import Diffraction.Enumeration.Checks.Batch0140
import Diffraction.Enumeration.Checks.Batch0141
import Diffraction.Enumeration.Checks.Batch0142

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved0096 : Job ⟨11,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0096) (branch_split (p := plan0096) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0096_1_0)
    (branch_split (p := plan0096) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0096_2_2)
      (checked grid11x5x1 block0096_2_3)))

theorem solved0414 : Job ⟨11,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan0414) (checked grid11x5x1 block0414_0_0)

theorem solved1162 : Job ⟨11,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1162) (checked grid11x5x1 block1162_0_0)

theorem solved2060 : Job ⟨11,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2060) (checked grid11x5x1 block2060_0_0)

theorem solved0072 : Job ⟨11,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0072) (checked grid11x5x1 block0072_0_0)

theorem solved0145 : Job ⟨11,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0145) (branch_split (p := plan0145) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0145_1_0)
    (branch_split (p := plan0145) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0145_2_2)
      (checked grid11x5x1 block0145_2_3)))

theorem solved0415 : Job ⟨11,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan0415) (checked grid11x5x1 block0415_0_0)

theorem solved0883 : Job ⟨11,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan0883) (checked grid11x5x1 block0883_0_0)

theorem solved1605 : Job ⟨11,5,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1605) (checked grid11x5x1 block1605_0_0)

theorem solved0139 : Job ⟨11,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0139) (checked grid11x5x1 block0139_0_0)

theorem solved0188 : Job ⟨11,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0188) (branch_split (p := plan0188) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0188) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0188) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x5x1 block0188_3_0)
        (branch_split (p := plan0188) (n := 3) (j := 1) (by decide +kernel)
          (checked grid11x5x1 block0188_4_2)
          (branch_split (p := plan0188) (n := 4) (j := 3) (by decide +kernel)
            (checked grid11x5x1 block0188_5_6)
            (checked grid11x5x1 block0188_5_7))))
      (branch_split (p := plan0188) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x5x1 block0188_3_2)
        (branch_split (p := plan0188) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x5x1 block0188_4_6)
          (branch_split (p := plan0188) (n := 4) (j := 7) (by decide +kernel)
            (checked grid11x5x1 block0188_5_14)
            (checked grid11x5x1 block0188_5_15)))))
    (branch_split (p := plan0188) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0188) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0188) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x5x1 block0188_4_8)
          (checked grid11x5x1 block0188_4_9))
        (branch_split (p := plan0188) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x5x1 block0188_4_10)
          (branch_split (p := plan0188) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x5x1 block0188_5_22)
            (checked grid11x5x1 block0188_5_23))))
      (branch_split (p := plan0188) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0188) (n := 3) (j := 6) (by decide +kernel)
          (checked grid11x5x1 block0188_4_12)
          (branch_split (p := plan0188) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x5x1 block0188_5_26)
            (checked grid11x5x1 block0188_5_27)))
        (branch_split (p := plan0188) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0188) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x5x1 block0188_5_28)
            (checked grid11x5x1 block0188_5_29))
          (branch_split (p := plan0188) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x5x1 block0188_5_30)
            (branch_split (p := plan0188) (n := 5) (j := 31) (by decide +kernel)
              (checked grid11x5x1 block0188_6_62)
              (checked grid11x5x1 block0188_6_63)))))))

theorem solved0416 : Job ⟨11,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan0416) (branch_split (p := plan0416) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0416) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x5x1 block0416_2_0)
      (checked grid11x5x1 block0416_2_1))
    (branch_split (p := plan0416) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0416_2_2)
      (branch_split (p := plan0416) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x5x1 block0416_3_6)
        (branch_split (p := plan0416) (n := 3) (j := 7) (by decide +kernel)
          (checked grid11x5x1 block0416_4_14)
          (checked grid11x5x1 block0416_4_15)))))

theorem solved0656 : Job ⟨11,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan0656) (branch_split (p := plan0656) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0656_1_0)
    (branch_split (p := plan0656) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0656_2_2)
      (checked grid11x5x1 block0656_2_3)))

theorem solved1104 : Job ⟨11,5,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1104) (checked grid11x5x1 block1104_0_0)

theorem solved0294 : Job ⟨11,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0294) (checked grid11x5x1 block0294_0_0)

theorem solved0310 : Job ⟨11,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0310) (branch_split (p := plan0310) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0310) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0310) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x5x1 block0310_3_0)
        (branch_split (p := plan0310) (n := 3) (j := 1) (by decide +kernel)
          (checked grid11x5x1 block0310_4_2)
          (branch_split (p := plan0310) (n := 4) (j := 3) (by decide +kernel)
            (checked grid11x5x1 block0310_5_6)
            (checked grid11x5x1 block0310_5_7))))
      (branch_split (p := plan0310) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0310) (n := 3) (j := 2) (by decide +kernel)
          (checked grid11x5x1 block0310_4_4)
          (checked grid11x5x1 block0310_4_5))
        (branch_split (p := plan0310) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0310) (n := 4) (j := 6) (by decide +kernel)
            (checked grid11x5x1 block0310_5_12)
            (branch_split (p := plan0310) (n := 5) (j := 13) (by decide +kernel)
              (checked grid11x5x1 block0310_6_26)
              (checked grid11x5x1 block0310_6_27)))
          (branch_split (p := plan0310) (n := 4) (j := 7) (by decide +kernel)
            (checked grid11x5x1 block0310_5_14)
            (branch_split (p := plan0310) (n := 5) (j := 15) (by decide +kernel)
              (checked grid11x5x1 block0310_6_30)
              (checked grid11x5x1 block0310_6_31))))))
    (branch_split (p := plan0310) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0310) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0310) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x5x1 block0310_4_8)
          (branch_split (p := plan0310) (n := 4) (j := 9) (by decide +kernel)
            (checked grid11x5x1 block0310_5_18)
            (branch_split (p := plan0310) (n := 5) (j := 19) (by decide +kernel)
              (checked grid11x5x1 block0310_6_38)
              (checked grid11x5x1 block0310_6_39))))
        (branch_split (p := plan0310) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x5x1 block0310_4_10)
          (branch_split (p := plan0310) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x5x1 block0310_5_22)
            (branch_split (p := plan0310) (n := 5) (j := 23) (by decide +kernel)
              (checked grid11x5x1 block0310_6_46)
              (checked grid11x5x1 block0310_6_47)))))
      (branch_split (p := plan0310) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0310) (n := 3) (j := 6) (by decide +kernel)
          (checked grid11x5x1 block0310_4_12)
          (branch_split (p := plan0310) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x5x1 block0310_5_26)
            (branch_split (p := plan0310) (n := 5) (j := 27) (by decide +kernel)
              (checked grid11x5x1 block0310_6_54)
              (checked grid11x5x1 block0310_6_55))))
        (branch_split (p := plan0310) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0310) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x5x1 block0310_5_28)
            (branch_split (p := plan0310) (n := 5) (j := 29) (by decide +kernel)
              (checked grid11x5x1 block0310_6_58)
              (checked grid11x5x1 block0310_6_59)))
          (branch_split (p := plan0310) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0310) (n := 5) (j := 30) (by decide +kernel)
              (checked grid11x5x1 block0310_6_60)
              (branch_split (p := plan0310) (n := 6) (j := 61) (by decide +kernel)
              (checked grid11x5x1 block0310_7_122)
              (checked grid11x5x1 block0310_7_123)))
            (branch_split (p := plan0310) (n := 5) (j := 31) (by decide +kernel)
              (branch_split (p := plan0310) (n := 6) (j := 62) (by decide +kernel)
              (checked grid11x5x1 block0310_7_124)
              (checked grid11x5x1 block0310_7_125))
              (branch_split (p := plan0310) (n := 6) (j := 63) (by decide +kernel)
              (checked grid11x5x1 block0310_7_126)
              (checked grid11x5x1 block0310_7_127))))))))

theorem solved0417 : Job ⟨11,5,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan0417) (branch_split (p := plan0417) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0417) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0417) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x5x1 block0417_3_0)
        (branch_split (p := plan0417) (n := 3) (j := 1) (by decide +kernel)
          (checked grid11x5x1 block0417_4_2)
          (checked grid11x5x1 block0417_4_3)))
      (branch_split (p := plan0417) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x5x1 block0417_3_2)
        (branch_split (p := plan0417) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0417) (n := 4) (j := 6) (by decide +kernel)
            (checked grid11x5x1 block0417_5_12)
            (checked grid11x5x1 block0417_5_13))
          (branch_split (p := plan0417) (n := 4) (j := 7) (by decide +kernel)
            (checked grid11x5x1 block0417_5_14)
            (checked grid11x5x1 block0417_5_15)))))
    (branch_split (p := plan0417) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0417) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0417) (n := 3) (j := 4) (by decide +kernel)
          (checked grid11x5x1 block0417_4_8)
          (branch_split (p := plan0417) (n := 4) (j := 9) (by decide +kernel)
            (checked grid11x5x1 block0417_5_18)
            (checked grid11x5x1 block0417_5_19)))
        (branch_split (p := plan0417) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x5x1 block0417_4_10)
          (branch_split (p := plan0417) (n := 4) (j := 11) (by decide +kernel)
            (checked grid11x5x1 block0417_5_22)
            (checked grid11x5x1 block0417_5_23))))
      (branch_split (p := plan0417) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0417) (n := 3) (j := 6) (by decide +kernel)
          (checked grid11x5x1 block0417_4_12)
          (branch_split (p := plan0417) (n := 4) (j := 13) (by decide +kernel)
            (checked grid11x5x1 block0417_5_26)
            (checked grid11x5x1 block0417_5_27)))
        (branch_split (p := plan0417) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0417) (n := 4) (j := 14) (by decide +kernel)
            (checked grid11x5x1 block0417_5_28)
            (checked grid11x5x1 block0417_5_29))
          (branch_split (p := plan0417) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0417) (n := 5) (j := 30) (by decide +kernel)
              (checked grid11x5x1 block0417_6_60)
              (checked grid11x5x1 block0417_6_61))
            (branch_split (p := plan0417) (n := 5) (j := 31) (by decide +kernel)
              (checked grid11x5x1 block0417_6_62)
              (checked grid11x5x1 block0417_6_63)))))))

theorem solved0473 : Job ⟨11,5,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan0473) (branch_split (p := plan0473) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0473) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x5x1 block0473_2_0)
      (branch_split (p := plan0473) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x5x1 block0473_3_2)
        (branch_split (p := plan0473) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x5x1 block0473_4_6)
          (checked grid11x5x1 block0473_4_7))))
    (branch_split (p := plan0473) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0473) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x5x1 block0473_3_4)
        (checked grid11x5x1 block0473_3_5))
      (branch_split (p := plan0473) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x5x1 block0473_3_6)
        (branch_split (p := plan0473) (n := 3) (j := 7) (by decide +kernel)
          (checked grid11x5x1 block0473_4_14)
          (checked grid11x5x1 block0473_4_15)))))

theorem solved0608 : Job ⟨11,5,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0608) (checked grid11x5x1 block0608_0_0)

theorem solved0610 : Job ⟨11,5,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0610) (checked grid11x5x1 block0610_0_0)

theorem solved0474 : Job ⟨11,5,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0474) (branch_split (p := plan0474) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0474) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0474) (n := 2) (j := 0) (by decide +kernel)
        (checked grid11x5x1 block0474_3_0)
        (checked grid11x5x1 block0474_3_1))
      (branch_split (p := plan0474) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x5x1 block0474_3_2)
        (branch_split (p := plan0474) (n := 3) (j := 3) (by decide +kernel)
          (checked grid11x5x1 block0474_4_6)
          (checked grid11x5x1 block0474_4_7))))
    (branch_split (p := plan0474) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0474) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x5x1 block0474_3_4)
        (branch_split (p := plan0474) (n := 3) (j := 5) (by decide +kernel)
          (checked grid11x5x1 block0474_4_10)
          (checked grid11x5x1 block0474_4_11)))
      (branch_split (p := plan0474) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0474) (n := 3) (j := 6) (by decide +kernel)
          (checked grid11x5x1 block0474_4_12)
          (checked grid11x5x1 block0474_4_13))
        (branch_split (p := plan0474) (n := 3) (j := 7) (by decide +kernel)
          (checked grid11x5x1 block0474_4_14)
          (branch_split (p := plan0474) (n := 4) (j := 15) (by decide +kernel)
            (checked grid11x5x1 block0474_5_30)
            (branch_split (p := plan0474) (n := 5) (j := 31) (by decide +kernel)
              (checked grid11x5x1 block0474_6_62)
              (checked grid11x5x1 block0474_6_63)))))))

theorem solved0418 : Job ⟨11,5,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0418) (branch_split (p := plan0418) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0418) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x5x1 block0418_2_0)
      (branch_split (p := plan0418) (n := 2) (j := 1) (by decide +kernel)
        (checked grid11x5x1 block0418_3_2)
        (checked grid11x5x1 block0418_3_3)))
    (branch_split (p := plan0418) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0418) (n := 2) (j := 2) (by decide +kernel)
        (checked grid11x5x1 block0418_3_4)
        (checked grid11x5x1 block0418_3_5))
      (branch_split (p := plan0418) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x5x1 block0418_3_6)
        (branch_split (p := plan0418) (n := 3) (j := 7) (by decide +kernel)
          (checked grid11x5x1 block0418_4_14)
          (checked grid11x5x1 block0418_4_15)))))

theorem solved0311 : Job ⟨11,5,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0311) (branch_split (p := plan0311) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0311) (n := 1) (j := 0) (by decide +kernel)
      (checked grid11x5x1 block0311_2_0)
      (checked grid11x5x1 block0311_2_1))
    (branch_split (p := plan0311) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0311_2_2)
      (branch_split (p := plan0311) (n := 2) (j := 3) (by decide +kernel)
        (checked grid11x5x1 block0311_3_6)
        (checked grid11x5x1 block0311_3_7))))

theorem solved0290 : Job ⟨11,5,1⟩ ⟨7,5,1⟩ :=
  branch_root (p := plan0290) (checked grid11x5x1 block0290_0_0)

theorem solved1109 : Job ⟨11,5,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1109) (checked grid11x5x1 block1109_0_0)

theorem solved0657 : Job ⟨11,5,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0657) (branch_split (p := plan0657) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0657_1_0)
    (checked grid11x5x1 block0657_1_1))

theorem solved0419 : Job ⟨11,5,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0419) (branch_split (p := plan0419) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0419_1_0)
    (branch_split (p := plan0419) (n := 1) (j := 1) (by decide +kernel)
      (checked grid11x5x1 block0419_2_2)
      (checked grid11x5x1 block0419_2_3)))

theorem solved0189 : Job ⟨11,5,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0189) (branch_split (p := plan0189) (n := 0) (j := 0) (by decide +kernel)
    (checked grid11x5x1 block0189_1_0)
    (checked grid11x5x1 block0189_1_1))

theorem solved0136 : Job ⟨11,5,1⟩ ⟨8,5,1⟩ :=
  branch_root (p := plan0136) (checked grid11x5x1 block0136_0_0)

theorem solved1613 : Job ⟨11,5,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1613) (checked grid11x5x1 block1613_0_0)

theorem solved0884 : Job ⟨11,5,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0884) (checked grid11x5x1 block0884_0_0)

theorem solved0420 : Job ⟨11,5,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0420) (checked grid11x5x1 block0420_0_0)

theorem solved0146 : Job ⟨11,5,1⟩ ⟨9,4,1⟩ :=
  branch_root (p := plan0146) (checked grid11x5x1 block0146_0_0)

theorem solved2066 : Job ⟨11,5,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2066) (checked grid11x5x1 block2066_0_0)

theorem solved1163 : Job ⟨11,5,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1163) (checked grid11x5x1 block1163_0_0)

theorem solved0421 : Job ⟨11,5,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0421) (checked grid11x5x1 block0421_0_0)

theorem solved0097 : Job ⟨11,5,1⟩ ⟨10,4,1⟩ :=
  branch_root (p := plan0097) (checked grid11x5x1 block0097_0_0)

theorem solved2435 : Job ⟨11,5,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2435) (checked grid11x5x1 block2435_0_0)

theorem solved1567 : Job ⟨11,5,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1567) (checked grid11x5x1 block1567_0_0)

theorem done11x5x1 : Done ⟨11,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨7,5,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨8,5,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨9,4,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨10,4,1⟩,⟨11,1,1⟩,⟨11,2,1⟩]) (by decide +kernel)
    (cons_job solved0096
    (cons_job solved0414
    (cons_job solved1162
    (cons_job solved2060
    (cons_job solved0072
    (cons_job solved0145
    (cons_job solved0415
    (cons_job solved0883
    (cons_job solved1605
    (cons_job solved0139
    (cons_job solved0188
    (cons_job solved0416
    (cons_job solved0656
    (cons_job solved1104
    (cons_job solved0294
    (cons_job solved0310
    (cons_job solved0417
    (cons_job solved0473
    (cons_job solved0608
    (cons_job solved0610
    (cons_job solved0474
    (cons_job solved0418
    (cons_job solved0311
    (cons_job solved0290
    (cons_job solved1109
    (cons_job solved0657
    (cons_job solved0419
    (cons_job solved0189
    (cons_job solved0136
    (cons_job solved1613
    (cons_job solved0884
    (cons_job solved0420
    (cons_job solved0146
    (cons_job solved2066
    (cons_job solved1163
    (cons_job solved0421
    (cons_job solved0097
    (cons_job solved2435
    (cons_job solved1567
    (nil_jobs _))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
