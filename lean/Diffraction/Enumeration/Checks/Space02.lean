import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0188
import Diffraction.Enumeration.Checks.Batch0189
import Diffraction.Enumeration.Checks.Batch0190
import Diffraction.Enumeration.Checks.Batch0191
import Diffraction.Enumeration.Checks.Batch0192
import Diffraction.Enumeration.Checks.Batch0193

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved0388 : Job ⟨7,3,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan0388) (checked grid7x3x3 block0388_0_0)

theorem solved1860 : Job ⟨7,3,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan1860) (checked grid7x3x3 block1860_0_0)

theorem solved0389 : Job ⟨7,3,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0389) (checked grid7x3x3 block0389_0_0)

theorem solved0861 : Job ⟨7,3,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan0861) (branch_split (p := plan0861) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0861) (n := 1) (j := 0) (by decide +kernel)
      (checked grid7x3x3 block0861_2_0)
      (branch_split (p := plan0861) (n := 2) (j := 1) (by decide +kernel)
        (checked grid7x3x3 block0861_3_2)
        (checked grid7x3x3 block0861_3_3)))
    (branch_split (p := plan0861) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0861) (n := 2) (j := 2) (by decide +kernel)
        (checked grid7x3x3 block0861_3_4)
        (checked grid7x3x3 block0861_3_5))
      (branch_split (p := plan0861) (n := 2) (j := 3) (by decide +kernel)
        (checked grid7x3x3 block0861_3_6)
        (checked grid7x3x3 block0861_3_7))))

theorem solved1696 : Job ⟨7,3,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1696) (checked grid7x3x3 block1696_0_0)

theorem solved1861 : Job ⟨7,3,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1861) (checked grid7x3x3 block1861_0_0)

theorem solved1697 : Job ⟨7,3,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1697) (checked grid7x3x3 block1697_0_0)

theorem solved1619 : Job ⟨7,3,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1619) (checked grid7x3x3 block1619_0_0)

theorem solved0142 : Job ⟨7,3,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0142) (branch_split (p := plan0142) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x3x3 block0142_1_0)
    (branch_split (p := plan0142) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x3x3 block0142_2_2)
      (checked grid7x3x3 block0142_2_3)))

theorem solved0751 : Job ⟨7,3,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan0751) (checked grid7x3x3 block0751_0_0)

theorem solved1842 : Job ⟨7,3,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan1842) (checked grid7x3x3 block1842_0_0)

theorem solved0752 : Job ⟨7,3,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0752) (checked grid7x3x3 block0752_0_0)

private theorem part0862_0_0 : Branch ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 0 0 :=
  (branch_split (p := plan0862) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0862) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0862) (n := 2) (j := 0) (by decide +kernel)
        (branch_split (p := plan0862) (n := 3) (j := 0) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 0) (by decide +kernel)
            (checked grid7x3x3 block0862_5_0)
            (branch_split (p := plan0862) (n := 5) (j := 1) (by decide +kernel)
              (checked grid7x3x3 block0862_6_2)
              (checked grid7x3x3 block0862_6_3)))
          (branch_split (p := plan0862) (n := 4) (j := 1) (by decide +kernel)
            (checked grid7x3x3 block0862_5_2)
            (branch_split (p := plan0862) (n := 5) (j := 3) (by decide +kernel)
              (checked grid7x3x3 block0862_6_6)
              (checked grid7x3x3 block0862_6_7))))
        (branch_split (p := plan0862) (n := 3) (j := 1) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 2) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 4) (by decide +kernel)
              (checked grid7x3x3 block0862_6_8)
              (checked grid7x3x3 block0862_6_9))
            (branch_split (p := plan0862) (n := 5) (j := 5) (by decide +kernel)
              (checked grid7x3x3 block0862_6_10)
              (branch_split (p := plan0862) (n := 6) (j := 11) (by decide +kernel)
              (checked grid7x3x3 block0862_7_22)
              (checked grid7x3x3 block0862_7_23))))
          (branch_split (p := plan0862) (n := 4) (j := 3) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 6) (by decide +kernel)
              (checked grid7x3x3 block0862_6_12)
              (branch_split (p := plan0862) (n := 6) (j := 13) (by decide +kernel)
              (checked grid7x3x3 block0862_7_26)
              (checked grid7x3x3 block0862_7_27)))
            (branch_split (p := plan0862) (n := 5) (j := 7) (by decide +kernel)
              (checked grid7x3x3 block0862_6_14)
              (branch_split (p := plan0862) (n := 6) (j := 15) (by decide +kernel)
              (checked grid7x3x3 block0862_7_30)
              (checked grid7x3x3 block0862_7_31))))))
      (branch_split (p := plan0862) (n := 2) (j := 1) (by decide +kernel)
        (branch_split (p := plan0862) (n := 3) (j := 2) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 4) (by decide +kernel)
            (checked grid7x3x3 block0862_5_8)
            (branch_split (p := plan0862) (n := 5) (j := 9) (by decide +kernel)
              (checked grid7x3x3 block0862_6_18)
              (checked grid7x3x3 block0862_6_19)))
          (branch_split (p := plan0862) (n := 4) (j := 5) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 10) (by decide +kernel)
              (checked grid7x3x3 block0862_6_20)
              (checked grid7x3x3 block0862_6_21))
            (branch_split (p := plan0862) (n := 5) (j := 11) (by decide +kernel)
              (checked grid7x3x3 block0862_6_22)
              (checked grid7x3x3 block0862_6_23))))
        (branch_split (p := plan0862) (n := 3) (j := 3) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 6) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 12) (by decide +kernel)
              (checked grid7x3x3 block0862_6_24)
              (branch_split (p := plan0862) (n := 6) (j := 25) (by decide +kernel)
              (checked grid7x3x3 block0862_7_50)
              (checked grid7x3x3 block0862_7_51)))
            (branch_split (p := plan0862) (n := 5) (j := 13) (by decide +kernel)
              (checked grid7x3x3 block0862_6_26)
              (branch_split (p := plan0862) (n := 6) (j := 27) (by decide +kernel)
              (checked grid7x3x3 block0862_7_54)
              (checked grid7x3x3 block0862_7_55))))
          (branch_split (p := plan0862) (n := 4) (j := 7) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 14) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 28) (by decide +kernel)
              (checked grid7x3x3 block0862_7_56)
              (checked grid7x3x3 block0862_7_57))
              (branch_split (p := plan0862) (n := 6) (j := 29) (by decide +kernel)
              (checked grid7x3x3 block0862_7_58)
              (checked grid7x3x3 block0862_7_59)))
            (branch_split (p := plan0862) (n := 5) (j := 15) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 30) (by decide +kernel)
              (checked grid7x3x3 block0862_7_60)
              (checked grid7x3x3 block0862_7_61))
              (branch_split (p := plan0862) (n := 6) (j := 31) (by decide +kernel)
              (checked grid7x3x3 block0862_7_62)
              (checked grid7x3x3 block0862_7_63)))))))
    (branch_split (p := plan0862) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0862) (n := 2) (j := 2) (by decide +kernel)
        (branch_split (p := plan0862) (n := 3) (j := 4) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 8) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 16) (by decide +kernel)
              (checked grid7x3x3 block0862_6_32)
              (checked grid7x3x3 block0862_6_33))
            (branch_split (p := plan0862) (n := 5) (j := 17) (by decide +kernel)
              (checked grid7x3x3 block0862_6_34)
              (branch_split (p := plan0862) (n := 6) (j := 35) (by decide +kernel)
              (checked grid7x3x3 block0862_7_70)
              (checked grid7x3x3 block0862_7_71))))
          (branch_split (p := plan0862) (n := 4) (j := 9) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 18) (by decide +kernel)
              (checked grid7x3x3 block0862_6_36)
              (checked grid7x3x3 block0862_6_37))
            (branch_split (p := plan0862) (n := 5) (j := 19) (by decide +kernel)
              (checked grid7x3x3 block0862_6_38)
              (checked grid7x3x3 block0862_6_39))))
        (branch_split (p := plan0862) (n := 3) (j := 5) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 10) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 20) (by decide +kernel)
              (checked grid7x3x3 block0862_6_40)
              (branch_split (p := plan0862) (n := 6) (j := 41) (by decide +kernel)
              (checked grid7x3x3 block0862_7_82)
              (checked grid7x3x3 block0862_7_83)))
            (branch_split (p := plan0862) (n := 5) (j := 21) (by decide +kernel)
              (checked grid7x3x3 block0862_6_42)
              (branch_split (p := plan0862) (n := 6) (j := 43) (by decide +kernel)
              (checked grid7x3x3 block0862_7_86)
              (checked grid7x3x3 block0862_7_87))))
          (branch_split (p := plan0862) (n := 4) (j := 11) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 22) (by decide +kernel)
              (checked grid7x3x3 block0862_6_44)
              (branch_split (p := plan0862) (n := 6) (j := 45) (by decide +kernel)
              (checked grid7x3x3 block0862_7_90)
              (checked grid7x3x3 block0862_7_91)))
            (branch_split (p := plan0862) (n := 5) (j := 23) (by decide +kernel)
              (checked grid7x3x3 block0862_6_46)
              (branch_split (p := plan0862) (n := 6) (j := 47) (by decide +kernel)
              (checked grid7x3x3 block0862_7_94)
              (checked grid7x3x3 block0862_7_95))))))
      (branch_split (p := plan0862) (n := 2) (j := 3) (by decide +kernel)
        (branch_split (p := plan0862) (n := 3) (j := 6) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 12) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 24) (by decide +kernel)
              (checked grid7x3x3 block0862_6_48)
              (checked grid7x3x3 block0862_6_49))
            (branch_split (p := plan0862) (n := 5) (j := 25) (by decide +kernel)
              (checked grid7x3x3 block0862_6_50)
              (branch_split (p := plan0862) (n := 6) (j := 51) (by decide +kernel)
              (checked grid7x3x3 block0862_7_102)
              (checked grid7x3x3 block0862_7_103))))
          (branch_split (p := plan0862) (n := 4) (j := 13) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 26) (by decide +kernel)
              (checked grid7x3x3 block0862_6_52)
              (checked grid7x3x3 block0862_6_53))
            (branch_split (p := plan0862) (n := 5) (j := 27) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 54) (by decide +kernel)
              (checked grid7x3x3 block0862_7_108)
              (checked grid7x3x3 block0862_7_109))
              (branch_split (p := plan0862) (n := 6) (j := 55) (by decide +kernel)
              (checked grid7x3x3 block0862_7_110)
              (checked grid7x3x3 block0862_7_111)))))
        (branch_split (p := plan0862) (n := 3) (j := 7) (by decide +kernel)
          (branch_split (p := plan0862) (n := 4) (j := 14) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 28) (by decide +kernel)
              (checked grid7x3x3 block0862_6_56)
              (branch_split (p := plan0862) (n := 6) (j := 57) (by decide +kernel)
              (checked grid7x3x3 block0862_7_114)
              (checked grid7x3x3 block0862_7_115)))
            (branch_split (p := plan0862) (n := 5) (j := 29) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 58) (by decide +kernel)
              (checked grid7x3x3 block0862_7_116)
              (checked grid7x3x3 block0862_7_117))
              (branch_split (p := plan0862) (n := 6) (j := 59) (by decide +kernel)
              (checked grid7x3x3 block0862_7_118)
              (checked grid7x3x3 block0862_7_119))))
          (branch_split (p := plan0862) (n := 4) (j := 15) (by decide +kernel)
            (branch_split (p := plan0862) (n := 5) (j := 30) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 60) (by decide +kernel)
              (checked grid7x3x3 block0862_7_120)
              (checked grid7x3x3 block0862_7_121))
              (branch_split (p := plan0862) (n := 6) (j := 61) (by decide +kernel)
              (checked grid7x3x3 block0862_7_122)
              (checked grid7x3x3 block0862_7_123)))
            (branch_split (p := plan0862) (n := 5) (j := 31) (by decide +kernel)
              (branch_split (p := plan0862) (n := 6) (j := 62) (by decide +kernel)
              (checked grid7x3x3 block0862_7_124)
              (checked grid7x3x3 block0862_7_125))
              (branch_split (p := plan0862) (n := 6) (j := 63) (by decide +kernel)
              (checked grid7x3x3 block0862_7_126)
              (checked grid7x3x3 block0862_7_127))))))))

theorem solved0862 : Job ⟨7,3,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan0862) part0862_0_0

theorem solved1230 : Job ⟨7,3,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1230) (checked grid7x3x3 block1230_0_0)

theorem solved1843 : Job ⟨7,3,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1843) (checked grid7x3x3 block1843_0_0)

theorem solved1231 : Job ⟨7,3,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1231) (checked grid7x3x3 block1231_0_0)

theorem solved0613 : Job ⟨7,3,3⟩ ⟨4,3,3⟩ :=
  branch_root (p := plan0613) (checked grid7x3x3 block0613_0_0)

theorem solved0615 : Job ⟨7,3,3⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0615) (checked grid7x3x3 block0615_0_0)

theorem solved1251 : Job ⟨7,3,3⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1251) (checked grid7x3x3 block1251_0_0)

theorem solved1833 : Job ⟨7,3,3⟩ ⟨5,1,3⟩ :=
  branch_root (p := plan1833) (checked grid7x3x3 block1833_0_0)

theorem solved1252 : Job ⟨7,3,3⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1252) (checked grid7x3x3 block1252_0_0)

theorem solved0863 : Job ⟨7,3,3⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan0863) (branch_split (p := plan0863) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan0863) (n := 1) (j := 0) (by decide +kernel)
      (branch_split (p := plan0863) (n := 2) (j := 0) (by decide +kernel)
        (checked grid7x3x3 block0863_3_0)
        (checked grid7x3x3 block0863_3_1))
      (branch_split (p := plan0863) (n := 2) (j := 1) (by decide +kernel)
        (checked grid7x3x3 block0863_3_2)
        (checked grid7x3x3 block0863_3_3)))
    (branch_split (p := plan0863) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan0863) (n := 2) (j := 2) (by decide +kernel)
        (checked grid7x3x3 block0863_3_4)
        (checked grid7x3x3 block0863_3_5))
      (branch_split (p := plan0863) (n := 2) (j := 3) (by decide +kernel)
        (checked grid7x3x3 block0863_3_6)
        (checked grid7x3x3 block0863_3_7))))

theorem solved0739 : Job ⟨7,3,3⟩ ⟨5,2,3⟩ :=
  branch_root (p := plan0739) (checked grid7x3x3 block0739_0_0)

theorem solved1834 : Job ⟨7,3,3⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1834) (checked grid7x3x3 block1834_0_0)

theorem solved0740 : Job ⟨7,3,3⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0740) (checked grid7x3x3 block0740_0_0)

theorem solved1626 : Job ⟨7,3,3⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1626) (checked grid7x3x3 block1626_0_0)

theorem solved1724 : Job ⟨7,3,3⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1724) (checked grid7x3x3 block1724_0_0)

theorem solved1849 : Job ⟨7,3,3⟩ ⟨6,1,3⟩ :=
  branch_root (p := plan1849) (checked grid7x3x3 block1849_0_0)

theorem solved1725 : Job ⟨7,3,3⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1725) (checked grid7x3x3 block1725_0_0)

theorem solved0864 : Job ⟨7,3,3⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0864) (branch_split (p := plan0864) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x3x3 block0864_1_0)
    (checked grid7x3x3 block0864_1_1))

theorem solved0379 : Job ⟨7,3,3⟩ ⟨6,2,3⟩ :=
  branch_root (p := plan0379) (checked grid7x3x3 block0379_0_0)

theorem solved1850 : Job ⟨7,3,3⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1850) (checked grid7x3x3 block1850_0_0)

theorem solved0380 : Job ⟨7,3,3⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0380) (checked grid7x3x3 block0380_0_0)

theorem solved2428 : Job ⟨7,3,3⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2428) (checked grid7x3x3 block2428_0_0)

theorem solved2218 : Job ⟨7,3,3⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan2218) (checked grid7x3x3 block2218_0_0)

theorem solved2219 : Job ⟨7,3,3⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2219) (checked grid7x3x3 block2219_0_0)

theorem solved1024 : Job ⟨7,3,3⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan1024) (checked grid7x3x3 block1024_0_0)

theorem done7x3x3 : Done ⟨7,3,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,1,3⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,2,3⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,1,3⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,2,3⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩]) (by decide +kernel)
    (cons_job solved0388
    (cons_job solved1860
    (cons_job solved0389
    (cons_job solved0861
    (cons_job solved1696
    (cons_job solved1861
    (cons_job solved1697
    (cons_job solved1619
    (cons_job solved0142
    (cons_job solved0751
    (cons_job solved1842
    (cons_job solved0752
    (cons_job solved0862
    (cons_job solved1230
    (cons_job solved1843
    (cons_job solved1231
    (cons_job solved0613
    (cons_job solved0615
    (cons_job solved1251
    (cons_job solved1833
    (cons_job solved1252
    (cons_job solved0863
    (cons_job solved0739
    (cons_job solved1834
    (cons_job solved0740
    (cons_job solved1626
    (cons_job solved1724
    (cons_job solved1849
    (cons_job solved1725
    (cons_job solved0864
    (cons_job solved0379
    (cons_job solved1850
    (cons_job solved0380
    (cons_job solved2428
    (cons_job solved2218
    (cons_job solved2219
    (cons_job solved1024
    (nil_jobs _))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
