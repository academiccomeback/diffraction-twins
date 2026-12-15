import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0000
import Diffraction.Enumeration.Checks.Batch0001
import Diffraction.Enumeration.Checks.Batch0002
import Diffraction.Enumeration.Checks.Batch0003
import Diffraction.Enumeration.Checks.Batch0004
import Diffraction.Enumeration.Checks.Batch0005
import Diffraction.Enumeration.Checks.Batch0006
import Diffraction.Enumeration.Checks.Batch0007
import Diffraction.Enumeration.Checks.Batch0008
import Diffraction.Enumeration.Checks.Batch0009
import Diffraction.Enumeration.Checks.Batch0010
import Diffraction.Enumeration.Checks.Batch0011
import Diffraction.Enumeration.Checks.Batch0012
import Diffraction.Enumeration.Checks.Batch0013
import Diffraction.Enumeration.Checks.Batch0014
import Diffraction.Enumeration.Checks.Batch0015
import Diffraction.Enumeration.Checks.Batch0016
import Diffraction.Enumeration.Checks.Batch0017
import Diffraction.Enumeration.Checks.Batch0018
import Diffraction.Enumeration.Checks.Batch0019
import Diffraction.Enumeration.Checks.Batch0020
import Diffraction.Enumeration.Checks.Batch0021
import Diffraction.Enumeration.Checks.Batch0022
import Diffraction.Enumeration.Checks.Batch0023
import Diffraction.Enumeration.Checks.Batch0024
import Diffraction.Enumeration.Checks.Batch0025
import Diffraction.Enumeration.Checks.Batch0026
import Diffraction.Enumeration.Checks.Batch0027
import Diffraction.Enumeration.Checks.Batch0028
import Diffraction.Enumeration.Checks.Batch0029
import Diffraction.Enumeration.Checks.Batch0030
import Diffraction.Enumeration.Checks.Batch0031
import Diffraction.Enumeration.Checks.Batch0032
import Diffraction.Enumeration.Checks.Batch0033

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved2604 : Job ⟨4,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2604) (checked grid4x4x1 block2604_0_0)

theorem solved2605 : Job ⟨4,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2605) (checked grid4x4x1 block2605_0_0)

theorem solved2634 : Job ⟨4,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2634) (checked grid4x4x1 block2634_0_0)

theorem done4x4x1 : Done ⟨4,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩]) (by decide +kernel)
    (cons_job solved2604
    (cons_job solved2605
    (cons_job solved2634
    (nil_jobs _))))

theorem solved2543 : Job ⟨4,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2543) (checked grid4x5x1 block2543_0_0)

theorem solved2544 : Job ⟨4,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2544) (checked grid4x5x1 block2544_0_0)

theorem solved2545 : Job ⟨4,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2545) (checked grid4x5x1 block2545_0_0)

theorem solved2632 : Job ⟨4,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2632) (checked grid4x5x1 block2632_0_0)

theorem solved2614 : Job ⟨4,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2614) (checked grid4x5x1 block2614_0_0)

theorem done4x5x1 : Done ⟨4,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩]) (by decide +kernel)
    (cons_job solved2543
    (cons_job solved2544
    (cons_job solved2545
    (cons_job solved2632
    (cons_job solved2614
    (nil_jobs _))))))

theorem solved2444 : Job ⟨4,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2444) (checked grid4x6x1 block2444_0_0)

theorem solved2445 : Job ⟨4,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2445) (checked grid4x6x1 block2445_0_0)

theorem solved2446 : Job ⟨4,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2446) (checked grid4x6x1 block2446_0_0)

theorem solved2447 : Job ⟨4,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2447) (checked grid4x6x1 block2447_0_0)

theorem solved2627 : Job ⟨4,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2627) (checked grid4x6x1 block2627_0_0)

theorem solved2591 : Job ⟨4,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2591) (checked grid4x6x1 block2591_0_0)

theorem solved2521 : Job ⟨4,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2521) (checked grid4x6x1 block2521_0_0)

theorem done4x6x1 : Done ⟨4,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩]) (by decide +kernel)
    (cons_job solved2444
    (cons_job solved2445
    (cons_job solved2446
    (cons_job solved2447
    (cons_job solved2627
    (cons_job solved2591
    (cons_job solved2521
    (nil_jobs _))))))))

theorem solved2286 : Job ⟨4,7,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2286) (checked grid4x7x1 block2286_0_0)

theorem solved2287 : Job ⟨4,7,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2287) (checked grid4x7x1 block2287_0_0)

theorem solved2288 : Job ⟨4,7,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2288) (checked grid4x7x1 block2288_0_0)

theorem solved2289 : Job ⟨4,7,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2289) (checked grid4x7x1 block2289_0_0)

theorem solved2290 : Job ⟨4,7,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2290) (checked grid4x7x1 block2290_0_0)

theorem solved2622 : Job ⟨4,7,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2622) (checked grid4x7x1 block2622_0_0)

theorem solved2564 : Job ⟨4,7,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2564) (checked grid4x7x1 block2564_0_0)

theorem solved2481 : Job ⟨4,7,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2481) (checked grid4x7x1 block2481_0_0)

theorem solved2358 : Job ⟨4,7,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2358) (checked grid4x7x1 block2358_0_0)

theorem done4x7x1 : Done ⟨4,7,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩]) (by decide +kernel)
    (cons_job solved2286
    (cons_job solved2287
    (cons_job solved2288
    (cons_job solved2289
    (cons_job solved2290
    (cons_job solved2622
    (cons_job solved2564
    (cons_job solved2481
    (cons_job solved2358
    (nil_jobs _))))))))))

theorem solved2098 : Job ⟨4,8,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2098) (checked grid4x8x1 block2098_0_0)

theorem solved2099 : Job ⟨4,8,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2099) (checked grid4x8x1 block2099_0_0)

theorem solved2100 : Job ⟨4,8,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2100) (checked grid4x8x1 block2100_0_0)

theorem solved2101 : Job ⟨4,8,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2101) (checked grid4x8x1 block2101_0_0)

theorem solved2102 : Job ⟨4,8,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2102) (checked grid4x8x1 block2102_0_0)

theorem solved2103 : Job ⟨4,8,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan2103) (checked grid4x8x1 block2103_0_0)

theorem solved2603 : Job ⟨4,8,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2603) (checked grid4x8x1 block2603_0_0)

theorem solved2514 : Job ⟨4,8,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2514) (checked grid4x8x1 block2514_0_0)

theorem solved2413 : Job ⟨4,8,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2413) (checked grid4x8x1 block2413_0_0)

theorem solved2263 : Job ⟨4,8,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2263) (checked grid4x8x1 block2263_0_0)

theorem solved2075 : Job ⟨4,8,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2075) (checked grid4x8x1 block2075_0_0)

theorem done4x8x1 : Done ⟨4,8,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩]) (by decide +kernel)
    (cons_job solved2098
    (cons_job solved2099
    (cons_job solved2100
    (cons_job solved2101
    (cons_job solved2102
    (cons_job solved2103
    (cons_job solved2603
    (cons_job solved2514
    (cons_job solved2413
    (cons_job solved2263
    (cons_job solved2075
    (nil_jobs _))))))))))))

theorem solved1891 : Job ⟨4,9,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1891) (checked grid4x9x1 block1891_0_0)

theorem solved1892 : Job ⟨4,9,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1892) (checked grid4x9x1 block1892_0_0)

theorem solved1893 : Job ⟨4,9,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1893) (checked grid4x9x1 block1893_0_0)

theorem solved1894 : Job ⟨4,9,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1894) (checked grid4x9x1 block1894_0_0)

theorem solved1895 : Job ⟨4,9,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1895) (checked grid4x9x1 block1895_0_0)

theorem solved1896 : Job ⟨4,9,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1896) (checked grid4x9x1 block1896_0_0)

theorem solved1897 : Job ⟨4,9,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1897) (checked grid4x9x1 block1897_0_0)

theorem solved2589 : Job ⟨4,9,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2589) (checked grid4x9x1 block2589_0_0)

theorem solved2463 : Job ⟨4,9,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2463) (checked grid4x9x1 block2463_0_0)

theorem solved2335 : Job ⟨4,9,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2335) (checked grid4x9x1 block2335_0_0)

theorem solved2185 : Job ⟨4,9,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2185) (checked grid4x9x1 block2185_0_0)

theorem solved2004 : Job ⟨4,9,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2004) (checked grid4x9x1 block2004_0_0)

theorem solved1766 : Job ⟨4,9,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1766) (checked grid4x9x1 block1766_0_0)

theorem done4x9x1 : Done ⟨4,9,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩]) (by decide +kernel)
    (cons_job solved1891
    (cons_job solved1892
    (cons_job solved1893
    (cons_job solved1894
    (cons_job solved1895
    (cons_job solved1896
    (cons_job solved1897
    (cons_job solved2589
    (cons_job solved2463
    (cons_job solved2335
    (cons_job solved2185
    (cons_job solved2004
    (cons_job solved1766
    (nil_jobs _))))))))))))))

theorem solved1630 : Job ⟨4,10,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1630) (checked grid4x10x1 block1630_0_0)

theorem solved1631 : Job ⟨4,10,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1631) (checked grid4x10x1 block1631_0_0)

theorem solved1632 : Job ⟨4,10,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1632) (checked grid4x10x1 block1632_0_0)

theorem solved1633 : Job ⟨4,10,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1633) (checked grid4x10x1 block1633_0_0)

theorem solved1634 : Job ⟨4,10,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1634) (checked grid4x10x1 block1634_0_0)

theorem solved1635 : Job ⟨4,10,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1635) (checked grid4x10x1 block1635_0_0)

theorem solved1636 : Job ⟨4,10,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1636) (checked grid4x10x1 block1636_0_0)

theorem solved1637 : Job ⟨4,10,1⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan1637) (checked grid4x10x1 block1637_0_0)

theorem solved2542 : Job ⟨4,10,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2542) (checked grid4x10x1 block2542_0_0)

theorem solved2402 : Job ⟨4,10,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2402) (checked grid4x10x1 block2402_0_0)

theorem solved2252 : Job ⟨4,10,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2252) (checked grid4x10x1 block2252_0_0)

theorem solved2061 : Job ⟨4,10,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2061) (checked grid4x10x1 block2061_0_0)

theorem solved1859 : Job ⟨4,10,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1859) (checked grid4x10x1 block1859_0_0)

theorem solved1606 : Job ⟨4,10,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1606) (checked grid4x10x1 block1606_0_0)

theorem solved1321 : Job ⟨4,10,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1321) (checked grid4x10x1 block1321_0_0)

theorem done4x10x1 : Done ⟨4,10,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨3,9,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩]) (by decide +kernel)
    (cons_job solved1630
    (cons_job solved1631
    (cons_job solved1632
    (cons_job solved1633
    (cons_job solved1634
    (cons_job solved1635
    (cons_job solved1636
    (cons_job solved1637
    (cons_job solved2542
    (cons_job solved2402
    (cons_job solved2252
    (cons_job solved2061
    (cons_job solved1859
    (cons_job solved1606
    (cons_job solved1321
    (nil_jobs _))))))))))))))))

theorem solved1350 : Job ⟨4,11,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1350) (checked grid4x11x1 block1350_0_0)

theorem solved1351 : Job ⟨4,11,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1351) (checked grid4x11x1 block1351_0_0)

theorem solved1352 : Job ⟨4,11,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1352) (checked grid4x11x1 block1352_0_0)

theorem solved1353 : Job ⟨4,11,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1353) (checked grid4x11x1 block1353_0_0)

theorem solved1354 : Job ⟨4,11,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1354) (checked grid4x11x1 block1354_0_0)

theorem solved1355 : Job ⟨4,11,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1355) (checked grid4x11x1 block1355_0_0)

theorem solved1356 : Job ⟨4,11,1⟩ ⟨3,8,1⟩ :=
  branch_root (p := plan1356) (checked grid4x11x1 block1356_0_0)

theorem solved1357 : Job ⟨4,11,1⟩ ⟨3,9,1⟩ :=
  branch_root (p := plan1357) (checked grid4x11x1 block1357_0_0)

theorem solved1358 : Job ⟨4,11,1⟩ ⟨3,10,1⟩ :=
  branch_root (p := plan1358) (checked grid4x11x1 block1358_0_0)

theorem solved2510 : Job ⟨4,11,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2510) (checked grid4x11x1 block2510_0_0)

theorem solved2311 : Job ⟨4,11,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2311) (checked grid4x11x1 block2311_0_0)

theorem solved2153 : Job ⟨4,11,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2153) (checked grid4x11x1 block2153_0_0)

theorem solved1981 : Job ⟨4,11,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1981) (checked grid4x11x1 block1981_0_0)

theorem solved1748 : Job ⟨4,11,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1748) (checked grid4x11x1 block1748_0_0)

theorem solved1519 : Job ⟨4,11,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1519) (checked grid4x11x1 block1519_0_0)

theorem solved1258 : Job ⟨4,11,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1258) (checked grid4x11x1 block1258_0_0)

theorem solved0999 : Job ⟨4,11,1⟩ ⟨4,8,1⟩ :=
  branch_root (p := plan0999) (checked grid4x11x1 block0999_0_0)

theorem done4x11x1 : Done ⟨4,11,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨3,8,1⟩,⟨3,9,1⟩,⟨3,10,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩]) (by decide +kernel)
    (cons_job solved1350
    (cons_job solved1351
    (cons_job solved1352
    (cons_job solved1353
    (cons_job solved1354
    (cons_job solved1355
    (cons_job solved1356
    (cons_job solved1357
    (cons_job solved1358
    (cons_job solved2510
    (cons_job solved2311
    (cons_job solved2153
    (cons_job solved1981
    (cons_job solved1748
    (cons_job solved1519
    (cons_job solved1258
    (cons_job solved0999
    (nil_jobs _))))))))))))))))))

theorem solved2511 : Job ⟨5,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2511) (checked grid5x4x1 block2511_0_0)

theorem solved2546 : Job ⟨5,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2546) (checked grid5x4x1 block2546_0_0)

theorem solved2598 : Job ⟨5,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2598) (checked grid5x4x1 block2598_0_0)

theorem solved2547 : Job ⟨5,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2547) (checked grid5x4x1 block2547_0_0)

theorem solved2512 : Job ⟨5,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2512) (checked grid5x4x1 block2512_0_0)

theorem solved2631 : Job ⟨5,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2631) (checked grid5x4x1 block2631_0_0)

theorem done5x4x1 : Done ⟨5,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩]) (by decide +kernel)
    (cons_job solved2511
    (cons_job solved2546
    (cons_job solved2598
    (cons_job solved2547
    (cons_job solved2512
    (cons_job solved2631
    (nil_jobs _)))))))

theorem solved2291 : Job ⟨5,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2291) (checked grid5x5x1 block2291_0_0)

theorem solved2397 : Job ⟨5,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2397) (checked grid5x5x1 block2397_0_0)

theorem solved2448 : Job ⟨5,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2448) (checked grid5x5x1 block2448_0_0)

theorem solved2537 : Job ⟨5,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2537) (checked grid5x5x1 block2537_0_0)

theorem solved2449 : Job ⟨5,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2449) (checked grid5x5x1 block2449_0_0)

theorem solved2398 : Job ⟨5,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2398) (checked grid5x5x1 block2398_0_0)

theorem solved2292 : Job ⟨5,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2292) (checked grid5x5x1 block2292_0_0)

theorem solved2623 : Job ⟨5,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2623) (checked grid5x5x1 block2623_0_0)

theorem solved2577 : Job ⟨5,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2577) (checked grid5x5x1 block2577_0_0)

theorem done5x5x1 : Done ⟨5,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩]) (by decide +kernel)
    (cons_job solved2291
    (cons_job solved2397
    (cons_job solved2448
    (cons_job solved2537
    (cons_job solved2449
    (cons_job solved2398
    (cons_job solved2292
    (cons_job solved2623
    (cons_job solved2577
    (nil_jobs _))))))))))

theorem solved2039 : Job ⟨5,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2039) (checked grid5x6x1 block2039_0_0)

theorem solved2104 : Job ⟨5,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2104) (checked grid5x6x1 block2104_0_0)

theorem solved2236 : Job ⟨5,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2236) (checked grid5x6x1 block2236_0_0)

theorem solved2293 : Job ⟨5,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2293) (checked grid5x6x1 block2293_0_0)

theorem solved2437 : Job ⟨5,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2437) (checked grid5x6x1 block2437_0_0)

theorem solved2294 : Job ⟨5,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2294) (checked grid5x6x1 block2294_0_0)

theorem solved2237 : Job ⟨5,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2237) (checked grid5x6x1 block2237_0_0)

theorem solved2105 : Job ⟨5,6,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2105) (checked grid5x6x1 block2105_0_0)

theorem solved2040 : Job ⟨5,6,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2040) (checked grid5x6x1 block2040_0_0)

theorem solved2619 : Job ⟨5,6,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2619) (checked grid5x6x1 block2619_0_0)

theorem solved2524 : Job ⟨5,6,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2524) (checked grid5x6x1 block2524_0_0)

theorem solved2374 : Job ⟨5,6,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2374) (checked grid5x6x1 block2374_0_0)

theorem done5x6x1 : Done ⟨5,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩]) (by decide +kernel)
    (cons_job solved2039
    (cons_job solved2104
    (cons_job solved2236
    (cons_job solved2293
    (cons_job solved2437
    (cons_job solved2294
    (cons_job solved2237
    (cons_job solved2105
    (cons_job solved2040
    (cons_job solved2619
    (cons_job solved2524
    (cons_job solved2374
    (nil_jobs _)))))))))))))

theorem solved1638 : Job ⟨5,7,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1638) (checked grid5x7x1 block1638_0_0)

theorem solved1803 : Job ⟨5,7,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1803) (checked grid5x7x1 block1803_0_0)

theorem solved1900 : Job ⟨5,7,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1900) (checked grid5x7x1 block1900_0_0)

theorem solved2041 : Job ⟨5,7,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2041) (checked grid5x7x1 block2041_0_0)

theorem solved2106 : Job ⟨5,7,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2106) (checked grid5x7x1 block2106_0_0)

theorem solved2282 : Job ⟨5,7,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2282) (checked grid5x7x1 block2282_0_0)

theorem solved2107 : Job ⟨5,7,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2107) (checked grid5x7x1 block2107_0_0)

theorem solved2042 : Job ⟨5,7,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2042) (checked grid5x7x1 block2042_0_0)

theorem solved1901 : Job ⟨5,7,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1901) (checked grid5x7x1 block1901_0_0)

theorem solved1804 : Job ⟨5,7,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1804) (checked grid5x7x1 block1804_0_0)

theorem solved1639 : Job ⟨5,7,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1639) (checked grid5x7x1 block1639_0_0)

theorem solved2599 : Job ⟨5,7,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2599) (checked grid5x7x1 block2599_0_0)

theorem solved2486 : Job ⟨5,7,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2486) (checked grid5x7x1 block2486_0_0)

theorem solved2269 : Job ⟨5,7,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2269) (checked grid5x7x1 block2269_0_0)

theorem solved2018 : Job ⟨5,7,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan2018) (checked grid5x7x1 block2018_0_0)

theorem done5x7x1 : Done ⟨5,7,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩]) (by decide +kernel)
    (cons_job solved1638
    (cons_job solved1803
    (cons_job solved1900
    (cons_job solved2041
    (cons_job solved2106
    (cons_job solved2282
    (cons_job solved2107
    (cons_job solved2042
    (cons_job solved1901
    (cons_job solved1804
    (cons_job solved1639
    (cons_job solved2599
    (cons_job solved2486
    (cons_job solved2269
    (cons_job solved2018
    (nil_jobs _))))))))))))))))

theorem solved1278 : Job ⟨5,8,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1278) (checked grid5x8x1 block1278_0_0)

theorem solved1361 : Job ⟨5,8,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1361) (checked grid5x8x1 block1361_0_0)

theorem solved1568 : Job ⟨5,8,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1568) (checked grid5x8x1 block1568_0_0)

theorem solved1640 : Job ⟨5,8,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1640) (checked grid5x8x1 block1640_0_0)

theorem solved1805 : Job ⟨5,8,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1805) (checked grid5x8x1 block1805_0_0)

theorem solved1902 : Job ⟨5,8,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan1902) (checked grid5x8x1 block1902_0_0)

theorem solved2093 : Job ⟨5,8,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2093) (checked grid5x8x1 block2093_0_0)

theorem solved1903 : Job ⟨5,8,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1903) (checked grid5x8x1 block1903_0_0)

theorem solved1806 : Job ⟨5,8,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1806) (checked grid5x8x1 block1806_0_0)

theorem solved1641 : Job ⟨5,8,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1641) (checked grid5x8x1 block1641_0_0)

theorem solved1569 : Job ⟨5,8,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1569) (checked grid5x8x1 block1569_0_0)

theorem solved1362 : Job ⟨5,8,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1362) (checked grid5x8x1 block1362_0_0)

theorem solved1279 : Job ⟨5,8,1⟩ ⟨4,7,1⟩ :=
  branch_root (p := plan1279) (checked grid5x8x1 block1279_0_0)

theorem solved2585 : Job ⟨5,8,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2585) (checked grid5x8x1 block2585_0_0)

theorem solved2416 : Job ⟨5,8,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2416) (checked grid5x8x1 block2416_0_0)

theorem solved2208 : Job ⟨5,8,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2208) (checked grid5x8x1 block2208_0_0)

theorem solved1869 : Job ⟨5,8,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1869) (checked grid5x8x1 block1869_0_0)

theorem solved1544 : Job ⟨5,8,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1544) (checked grid5x8x1 block1544_0_0)

theorem done5x8x1 : Done ⟨5,8,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩]) (by decide +kernel)
    (cons_job solved1278
    (cons_job solved1361
    (cons_job solved1568
    (cons_job solved1640
    (cons_job solved1805
    (cons_job solved1902
    (cons_job solved2093
    (cons_job solved1903
    (cons_job solved1806
    (cons_job solved1641
    (cons_job solved1569
    (cons_job solved1362
    (cons_job solved1279
    (cons_job solved2585
    (cons_job solved2416
    (cons_job solved2208
    (cons_job solved1869
    (cons_job solved1544
    (nil_jobs _)))))))))))))))))))

theorem solved2548 : Job ⟨6,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2548) (checked grid6x3x1 block2548_0_0)

theorem solved2611 : Job ⟨6,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2611) (checked grid6x3x1 block2611_0_0)

theorem solved2579 : Job ⟨6,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2579) (checked grid6x3x1 block2579_0_0)

theorem solved2549 : Job ⟨6,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2549) (checked grid6x3x1 block2549_0_0)

theorem solved2615 : Job ⟨6,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2615) (checked grid6x3x1 block2615_0_0)

theorem solved2550 : Job ⟨6,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2550) (checked grid6x3x1 block2550_0_0)

theorem done6x3x1 : Done ⟨6,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨5,1,1⟩,⟨5,2,1⟩]) (by decide +kernel)
    (cons_job solved2548
    (cons_job solved2611
    (cons_job solved2579
    (cons_job solved2549
    (cons_job solved2615
    (cons_job solved2550
    (nil_jobs _)))))))

theorem solved2295 : Job ⟨6,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2295) (checked grid6x4x1 block2295_0_0)

theorem solved2450 : Job ⟨6,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2450) (checked grid6x4x1 block2450_0_0)

theorem solved2572 : Job ⟨6,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2572) (checked grid6x4x1 block2572_0_0)

theorem solved2432 : Job ⟨6,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2432) (checked grid6x4x1 block2432_0_0)

theorem solved2399 : Job ⟨6,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2399) (checked grid6x4x1 block2399_0_0)

theorem solved2400 : Job ⟨6,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2400) (checked grid6x4x1 block2400_0_0)

theorem solved2580 : Job ⟨6,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2580) (checked grid6x4x1 block2580_0_0)

theorem solved2451 : Job ⟨6,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2451) (checked grid6x4x1 block2451_0_0)

theorem solved2296 : Job ⟨6,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2296) (checked grid6x4x1 block2296_0_0)

theorem solved2625 : Job ⟨6,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2625) (checked grid6x4x1 block2625_0_0)

theorem done6x4x1 : Done ⟨6,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩]) (by decide +kernel)
    (cons_job solved2295
    (cons_job solved2450
    (cons_job solved2572
    (cons_job solved2432
    (cons_job solved2399
    (cons_job solved2400
    (cons_job solved2580
    (cons_job solved2451
    (cons_job solved2296
    (cons_job solved2625
    (nil_jobs _)))))))))))

theorem solved1904 : Job ⟨6,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1904) (checked grid6x5x1 block1904_0_0)

theorem solved2108 : Job ⟨6,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2108) (checked grid6x5x1 block2108_0_0)

theorem solved2297 : Job ⟨6,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2297) (checked grid6x5x1 block2297_0_0)

theorem solved2493 : Job ⟨6,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2493) (checked grid6x5x1 block2493_0_0)

theorem solved2228 : Job ⟨6,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2228) (checked grid6x5x1 block2228_0_0)

theorem solved2109 : Job ⟨6,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2109) (checked grid6x5x1 block2109_0_0)

theorem solved2110 : Job ⟨6,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2110) (checked grid6x5x1 block2110_0_0)

theorem solved2111 : Job ⟨6,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2111) (checked grid6x5x1 block2111_0_0)

theorem solved2501 : Job ⟨6,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2501) (checked grid6x5x1 block2501_0_0)

theorem solved2298 : Job ⟨6,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2298) (checked grid6x5x1 block2298_0_0)

theorem solved2112 : Job ⟨6,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2112) (checked grid6x5x1 block2112_0_0)

theorem solved1905 : Job ⟨6,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1905) (checked grid6x5x1 block1905_0_0)

theorem solved2616 : Job ⟨6,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2616) (checked grid6x5x1 block2616_0_0)

theorem solved2502 : Job ⟨6,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2502) (checked grid6x5x1 block2502_0_0)

theorem done6x5x1 : Done ⟨6,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩]) (by decide +kernel)
    (cons_job solved1904
    (cons_job solved2108
    (cons_job solved2297
    (cons_job solved2493
    (cons_job solved2228
    (cons_job solved2109
    (cons_job solved2110
    (cons_job solved2111
    (cons_job solved2501
    (cons_job solved2298
    (cons_job solved2112
    (cons_job solved1905
    (cons_job solved2616
    (cons_job solved2502
    (nil_jobs _)))))))))))))))

theorem solved1370 : Job ⟨6,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1370) (checked grid6x6x1 block1370_0_0)

theorem solved1644 : Job ⟨6,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1644) (checked grid6x6x1 block1644_0_0)

theorem solved1906 : Job ⟨6,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1906) (checked grid6x6x1 block1906_0_0)

theorem solved2113 : Job ⟨6,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2113) (checked grid6x6x1 block2113_0_0)

theorem solved2376 : Job ⟨6,6,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2376) (checked grid6x6x1 block2376_0_0)

theorem solved1883 : Job ⟨6,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1883) (checked grid6x6x1 block1883_0_0)

theorem solved1807 : Job ⟨6,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1807) (checked grid6x6x1 block1807_0_0)

theorem solved1808 : Job ⟨6,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1808) (checked grid6x6x1 block1808_0_0)

theorem solved1809 : Job ⟨6,6,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1809) (checked grid6x6x1 block1809_0_0)

theorem solved1810 : Job ⟨6,6,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1810) (checked grid6x6x1 block1810_0_0)

theorem solved2385 : Job ⟨6,6,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2385) (checked grid6x6x1 block2385_0_0)

theorem solved2114 : Job ⟨6,6,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2114) (checked grid6x6x1 block2114_0_0)

theorem solved1907 : Job ⟨6,6,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1907) (checked grid6x6x1 block1907_0_0)

theorem solved1645 : Job ⟨6,6,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1645) (checked grid6x6x1 block1645_0_0)

theorem solved1371 : Job ⟨6,6,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1371) (checked grid6x6x1 block1371_0_0)

theorem solved2595 : Job ⟨6,6,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2595) (checked grid6x6x1 block2595_0_0)

theorem solved2426 : Job ⟨6,6,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2426) (checked grid6x6x1 block2426_0_0)

theorem solved2086 : Job ⟨6,6,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2086) (checked grid6x6x1 block2086_0_0)

theorem done6x6x1 : Done ⟨6,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩]) (by decide +kernel)
    (cons_job solved1370
    (cons_job solved1644
    (cons_job solved1906
    (cons_job solved2113
    (cons_job solved2376
    (cons_job solved1883
    (cons_job solved1807
    (cons_job solved1808
    (cons_job solved1809
    (cons_job solved1810
    (cons_job solved2385
    (cons_job solved2114
    (cons_job solved1907
    (cons_job solved1645
    (cons_job solved1371
    (cons_job solved2595
    (cons_job solved2426
    (cons_job solved2086
    (nil_jobs _)))))))))))))))))))

theorem solved0855 : Job ⟨6,7,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0855) (checked grid6x7x1 block0855_0_0)

theorem solved1138 : Job ⟨6,7,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1138) (checked grid6x7x1 block1138_0_0)

theorem solved1372 : Job ⟨6,7,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1372) (branch_split (p := plan1372) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x7x1 block1372_1_0)
    (branch_split (p := plan1372) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x7x1 block1372_2_2)
      (checked grid6x7x1 block1372_2_3)))

theorem solved1646 : Job ⟨6,7,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1646) (checked grid6x7x1 block1646_0_0)

theorem solved1908 : Job ⟨6,7,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1908) (checked grid6x7x1 block1908_0_0)

theorem solved2226 : Job ⟨6,7,1⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan2226) (checked grid6x7x1 block2226_0_0)

theorem solved1565 : Job ⟨6,7,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1565) (checked grid6x7x1 block1565_0_0)

theorem solved1373 : Job ⟨6,7,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1373) (checked grid6x7x1 block1373_0_0)

theorem solved1374 : Job ⟨6,7,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1374) (checked grid6x7x1 block1374_0_0)

theorem solved1375 : Job ⟨6,7,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1375) (branch_split (p := plan1375) (n := 0) (j := 0) (by decide +kernel)
    (checked grid6x7x1 block1375_1_0)
    (checked grid6x7x1 block1375_1_1))

theorem solved1376 : Job ⟨6,7,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1376) (checked grid6x7x1 block1376_0_0)

theorem solved1377 : Job ⟨6,7,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1377) (checked grid6x7x1 block1377_0_0)

theorem solved2229 : Job ⟨6,7,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2229) (checked grid6x7x1 block2229_0_0)

theorem solved1909 : Job ⟨6,7,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1909) (checked grid6x7x1 block1909_0_0)

theorem solved1647 : Job ⟨6,7,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1647) (checked grid6x7x1 block1647_0_0)

theorem solved1378 : Job ⟨6,7,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1378) (checked grid6x7x1 block1378_0_0)

theorem solved1139 : Job ⟨6,7,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1139) (checked grid6x7x1 block1139_0_0)

theorem solved0856 : Job ⟨6,7,1⟩ ⟨5,6,1⟩ :=
  branch_root (p := plan0856) (checked grid6x7x1 block0856_0_0)

theorem solved2581 : Job ⟨6,7,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2581) (checked grid6x7x1 block2581_0_0)

theorem solved2365 : Job ⟨6,7,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2365) (checked grid6x7x1 block2365_0_0)

theorem solved2021 : Job ⟨6,7,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2021) (checked grid6x7x1 block2021_0_0)

theorem solved1559 : Job ⟨6,7,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1559) (checked grid6x7x1 block1559_0_0)

theorem done6x7x1 : Done ⟨6,7,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨3,7,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩]) (by decide +kernel)
    (cons_job solved0855
    (cons_job solved1138
    (cons_job solved1372
    (cons_job solved1646
    (cons_job solved1908
    (cons_job solved2226
    (cons_job solved1565
    (cons_job solved1373
    (cons_job solved1374
    (cons_job solved1375
    (cons_job solved1376
    (cons_job solved1377
    (cons_job solved2229
    (cons_job solved1909
    (cons_job solved1647
    (cons_job solved1378
    (cons_job solved1139
    (cons_job solved0856
    (cons_job solved2581
    (cons_job solved2365
    (cons_job solved2021
    (cons_job solved1559
    (nil_jobs _)))))))))))))))))))))))

theorem solved2452 : Job ⟨7,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2452) (checked grid7x3x1 block2452_0_0)

theorem solved2590 : Job ⟨7,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2590) (checked grid7x3x1 block2590_0_0)

theorem solved2427 : Job ⟨7,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2427) (checked grid7x3x1 block2427_0_0)

theorem solved2453 : Job ⟨7,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2453) (checked grid7x3x1 block2453_0_0)

theorem solved2518 : Job ⟨7,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2518) (checked grid7x3x1 block2518_0_0)

theorem solved2526 : Job ⟨7,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2526) (checked grid7x3x1 block2526_0_0)

theorem solved2454 : Job ⟨7,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2454) (checked grid7x3x1 block2454_0_0)

theorem solved2592 : Job ⟨7,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2592) (checked grid7x3x1 block2592_0_0)

theorem solved2455 : Job ⟨7,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2455) (checked grid7x3x1 block2455_0_0)

theorem done7x3x1 : Done ⟨7,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨6,1,1⟩,⟨6,2,1⟩]) (by decide +kernel)
    (cons_job solved2452
    (cons_job solved2590
    (cons_job solved2427
    (cons_job solved2453
    (cons_job solved2518
    (cons_job solved2526
    (cons_job solved2454
    (cons_job solved2592
    (cons_job solved2455
    (nil_jobs _))))))))))

theorem solved2043 : Job ⟨7,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2043) (checked grid7x4x1 block2043_0_0)

theorem solved2299 : Job ⟨7,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2299) (checked grid7x4x1 block2299_0_0)

theorem solved2519 : Job ⟨7,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2519) (checked grid7x4x1 block2519_0_0)

theorem solved2088 : Job ⟨7,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2088) (checked grid7x4x1 block2088_0_0)

theorem solved2115 : Job ⟨7,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2115) (checked grid7x4x1 block2115_0_0)

theorem solved2238 : Job ⟨7,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2238) (checked grid7x4x1 block2238_0_0)

theorem solved2367 : Job ⟨7,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2367) (checked grid7x4x1 block2367_0_0)

theorem solved2379 : Job ⟨7,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2379) (checked grid7x4x1 block2379_0_0)

theorem solved2239 : Job ⟨7,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2239) (checked grid7x4x1 block2239_0_0)

theorem solved2116 : Job ⟨7,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2116) (checked grid7x4x1 block2116_0_0)

theorem solved2527 : Job ⟨7,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2527) (checked grid7x4x1 block2527_0_0)

theorem solved2300 : Job ⟨7,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2300) (checked grid7x4x1 block2300_0_0)

theorem solved2044 : Job ⟨7,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2044) (checked grid7x4x1 block2044_0_0)

theorem solved2621 : Job ⟨7,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2621) (checked grid7x4x1 block2621_0_0)

theorem done7x4x1 : Done ⟨7,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩]) (by decide +kernel)
    (cons_job solved2043
    (cons_job solved2299
    (cons_job solved2519
    (cons_job solved2088
    (cons_job solved2115
    (cons_job solved2238
    (cons_job solved2367
    (cons_job solved2379
    (cons_job solved2239
    (cons_job solved2116
    (cons_job solved2527
    (cons_job solved2300
    (cons_job solved2044
    (cons_job solved2621
    (nil_jobs _)))))))))))))))

theorem solved1383 : Job ⟨7,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1383) (checked grid7x5x1 block1383_0_0)

theorem solved1811 : Job ⟨7,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1811) (checked grid7x5x1 block1811_0_0)

theorem solved2117 : Job ⟨7,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2117) (checked grid7x5x1 block2117_0_0)

theorem solved2422 : Job ⟨7,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2422) (checked grid7x5x1 block2422_0_0)

theorem solved1627 : Job ⟨7,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1627) (checked grid7x5x1 block1627_0_0)

theorem solved1650 : Job ⟨7,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1650) (checked grid7x5x1 block1650_0_0)

theorem solved1812 : Job ⟨7,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1812) (checked grid7x5x1 block1812_0_0)

theorem solved1910 : Job ⟨7,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1910) (checked grid7x5x1 block1910_0_0)

theorem solved2082 : Job ⟨7,5,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2082) (checked grid7x5x1 block2082_0_0)

theorem solved2089 : Job ⟨7,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2089) (checked grid7x5x1 block2089_0_0)

theorem solved1911 : Job ⟨7,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1911) (checked grid7x5x1 block1911_0_0)

theorem solved1813 : Job ⟨7,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1813) (checked grid7x5x1 block1813_0_0)

theorem solved1651 : Job ⟨7,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1651) (checked grid7x5x1 block1651_0_0)

theorem solved2429 : Job ⟨7,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2429) (checked grid7x5x1 block2429_0_0)

theorem solved2118 : Job ⟨7,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2118) (checked grid7x5x1 block2118_0_0)

theorem solved1814 : Job ⟨7,5,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1814) (checked grid7x5x1 block1814_0_0)

theorem solved1384 : Job ⟨7,5,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1384) (checked grid7x5x1 block1384_0_0)

theorem solved2596 : Job ⟨7,5,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2596) (checked grid7x5x1 block2596_0_0)

theorem solved2387 : Job ⟨7,5,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2387) (checked grid7x5x1 block2387_0_0)

theorem done7x5x1 : Done ⟨7,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩]) (by decide +kernel)
    (cons_job solved1383
    (cons_job solved1811
    (cons_job solved2117
    (cons_job solved2422
    (cons_job solved1627
    (cons_job solved1650
    (cons_job solved1812
    (cons_job solved1910
    (cons_job solved2082
    (cons_job solved2089
    (cons_job solved1911
    (cons_job solved1813
    (cons_job solved1651
    (cons_job solved2429
    (cons_job solved2118
    (cons_job solved1814
    (cons_job solved1384
    (cons_job solved2596
    (cons_job solved2387
    (nil_jobs _))))))))))))))))))))

theorem solved0778 : Job ⟨7,6,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0778) (checked grid7x6x1 block0778_0_0)

theorem solved1144 : Job ⟨7,6,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1144) (checked grid7x6x1 block1144_0_0)

theorem solved1572 : Job ⟨7,6,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1572) (checked grid7x6x1 block1572_0_0)

theorem solved1912 : Job ⟨7,6,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1912) (checked grid7x6x1 block1912_0_0)

theorem solved2271 : Job ⟨7,6,1⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2271) (checked grid7x6x1 block2271_0_0)

theorem solved1113 : Job ⟨7,6,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1113) (checked grid7x6x1 block1113_0_0)

theorem solved1145 : Job ⟨7,6,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1145) (checked grid7x6x1 block1145_0_0)

theorem solved1284 : Job ⟨7,6,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1284) (branch_split (p := plan1284) (n := 0) (j := 0) (by decide +kernel)
    (checked grid7x6x1 block1284_1_0)
    (branch_split (p := plan1284) (n := 1) (j := 1) (by decide +kernel)
      (checked grid7x6x1 block1284_2_2)
      (checked grid7x6x1 block1284_2_3)))

theorem solved1385 : Job ⟨7,6,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1385) (checked grid7x6x1 block1385_0_0)

theorem solved1573 : Job ⟨7,6,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1573) (checked grid7x6x1 block1573_0_0)

theorem solved1785 : Job ⟨7,6,1⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1785) (checked grid7x6x1 block1785_0_0)

theorem solved1795 : Job ⟨7,6,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1795) (checked grid7x6x1 block1795_0_0)

theorem solved1574 : Job ⟨7,6,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1574) (checked grid7x6x1 block1574_0_0)

theorem solved1386 : Job ⟨7,6,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1386) (checked grid7x6x1 block1386_0_0)

theorem solved1285 : Job ⟨7,6,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1285) (checked grid7x6x1 block1285_0_0)

theorem solved1146 : Job ⟨7,6,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1146) (checked grid7x6x1 block1146_0_0)

theorem solved2276 : Job ⟨7,6,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2276) (checked grid7x6x1 block2276_0_0)

theorem solved1913 : Job ⟨7,6,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1913) (checked grid7x6x1 block1913_0_0)

theorem solved1575 : Job ⟨7,6,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1575) (checked grid7x6x1 block1575_0_0)

theorem solved1147 : Job ⟨7,6,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1147) (checked grid7x6x1 block1147_0_0)

theorem solved0779 : Job ⟨7,6,1⟩ ⟨6,5,1⟩ :=
  branch_root (p := plan0779) (checked grid7x6x1 block0779_0_0)

theorem solved2574 : Job ⟨7,6,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2574) (checked grid7x6x1 block2574_0_0)

theorem solved2277 : Job ⟨7,6,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2277) (checked grid7x6x1 block2277_0_0)

theorem solved1796 : Job ⟨7,6,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1796) (checked grid7x6x1 block1796_0_0)

theorem done7x6x1 : Done ⟨7,6,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩]) (by decide +kernel)
    (cons_job solved0778
    (cons_job solved1144
    (cons_job solved1572
    (cons_job solved1912
    (cons_job solved2271
    (cons_job solved1113
    (cons_job solved1145
    (cons_job solved1284
    (cons_job solved1385
    (cons_job solved1573
    (cons_job solved1785
    (cons_job solved1795
    (cons_job solved1574
    (cons_job solved1386
    (cons_job solved1285
    (cons_job solved1146
    (cons_job solved2276
    (cons_job solved1913
    (cons_job solved1575
    (cons_job solved1147
    (cons_job solved0779
    (cons_job solved2574
    (cons_job solved2277
    (cons_job solved1796
    (nil_jobs _)))))))))))))))))))))))))

theorem solved2301 : Job ⟨8,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2301) (checked grid8x3x1 block2301_0_0)

theorem solved2557 : Job ⟨8,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2557) (checked grid8x3x1 block2557_0_0)

theorem solved2222 : Job ⟨8,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2222) (checked grid8x3x1 block2222_0_0)

theorem solved2302 : Job ⟨8,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2302) (checked grid8x3x1 block2302_0_0)

theorem solved2477 : Job ⟨8,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2477) (checked grid8x3x1 block2477_0_0)

theorem solved2368 : Job ⟨8,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2368) (checked grid8x3x1 block2368_0_0)

theorem solved2303 : Job ⟨8,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2303) (checked grid8x3x1 block2303_0_0)

theorem solved2349 : Job ⟨8,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2349) (checked grid8x3x1 block2349_0_0)

theorem solved2488 : Job ⟨8,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2488) (checked grid8x3x1 block2488_0_0)

theorem solved2304 : Job ⟨8,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2304) (checked grid8x3x1 block2304_0_0)

theorem solved2568 : Job ⟨8,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2568) (checked grid8x3x1 block2568_0_0)

theorem solved2305 : Job ⟨8,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2305) (checked grid8x3x1 block2305_0_0)

theorem done8x3x1 : Done ⟨8,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨7,1,1⟩,⟨7,2,1⟩]) (by decide +kernel)
    (cons_job solved2301
    (cons_job solved2557
    (cons_job solved2222
    (cons_job solved2302
    (cons_job solved2477
    (cons_job solved2368
    (cons_job solved2303
    (cons_job solved2349
    (cons_job solved2488
    (cons_job solved2304
    (cons_job solved2568
    (cons_job solved2305
    (nil_jobs _)))))))))))))

theorem solved1654 : Job ⟨8,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1654) (checked grid8x4x1 block1654_0_0)

theorem solved2119 : Job ⟨8,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2119) (checked grid8x4x1 block2119_0_0)

theorem solved2478 : Job ⟨8,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2478) (checked grid8x4x1 block2478_0_0)

theorem solved1623 : Job ⟨8,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1623) (checked grid8x4x1 block1623_0_0)

theorem solved1815 : Job ⟨8,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1815) (checked grid8x4x1 block1815_0_0)

theorem solved2045 : Job ⟨8,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2045) (checked grid8x4x1 block2045_0_0)

theorem solved2266 : Job ⟨8,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2266) (checked grid8x4x1 block2266_0_0)

theorem solved2025 : Job ⟨8,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2025) (checked grid8x4x1 block2025_0_0)

theorem solved1914 : Job ⟨8,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1914) (checked grid8x4x1 block1914_0_0)

theorem solved1915 : Job ⟨8,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1915) (checked grid8x4x1 block1915_0_0)

theorem solved2013 : Job ⟨8,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan2013) (checked grid8x4x1 block2013_0_0)

theorem solved2273 : Job ⟨8,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2273) (checked grid8x4x1 block2273_0_0)

theorem solved2046 : Job ⟨8,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2046) (checked grid8x4x1 block2046_0_0)

theorem solved1816 : Job ⟨8,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1816) (checked grid8x4x1 block1816_0_0)

theorem solved2489 : Job ⟨8,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2489) (checked grid8x4x1 block2489_0_0)

theorem solved2120 : Job ⟨8,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2120) (checked grid8x4x1 block2120_0_0)

theorem solved1655 : Job ⟨8,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1655) (checked grid8x4x1 block1655_0_0)

theorem solved2601 : Job ⟨8,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2601) (checked grid8x4x1 block2601_0_0)

theorem done8x4x1 : Done ⟨8,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩]) (by decide +kernel)
    (cons_job solved1654
    (cons_job solved2119
    (cons_job solved2478
    (cons_job solved1623
    (cons_job solved1815
    (cons_job solved2045
    (cons_job solved2266
    (cons_job solved2025
    (cons_job solved1914
    (cons_job solved1915
    (cons_job solved2013
    (cons_job solved2273
    (cons_job solved2046
    (cons_job solved1816
    (cons_job solved2489
    (cons_job solved2120
    (cons_job solved1655
    (cons_job solved2601
    (nil_jobs _)))))))))))))))))))

theorem solved0869 : Job ⟨8,5,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0869) (checked grid8x5x1 block0869_0_0)

theorem solved1387 : Job ⟨8,5,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1387) (checked grid8x5x1 block1387_0_0)

theorem solved1916 : Job ⟨8,5,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1916) (checked grid8x5x1 block1916_0_0)

theorem solved2350 : Job ⟨8,5,1⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2350) (checked grid8x5x1 block2350_0_0)

theorem solved1029 : Job ⟨8,5,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1029) (checked grid8x5x1 block1029_0_0)

theorem solved1150 : Job ⟨8,5,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1150) (checked grid8x5x1 block1150_0_0)

theorem solved1388 : Job ⟨8,5,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1388) (checked grid8x5x1 block1388_0_0)

theorem solved1656 : Job ⟨8,5,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1656) (checked grid8x5x1 block1656_0_0)

theorem solved2014 : Job ⟨8,5,1⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2014) (checked grid8x5x1 block2014_0_0)

theorem solved1561 : Job ⟨8,5,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1561) (checked grid8x5x1 block1561_0_0)

theorem solved1389 : Job ⟨8,5,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1389) (checked grid8x5x1 block1389_0_0)

theorem solved1390 : Job ⟨8,5,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1390) (checked grid8x5x1 block1390_0_0)

theorem solved1391 : Job ⟨8,5,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1391) (checked grid8x5x1 block1391_0_0)

theorem solved1550 : Job ⟨8,5,1⟩ ⟨5,5,1⟩ :=
  branch_root (p := plan1550) (checked grid8x5x1 block1550_0_0)

theorem solved2027 : Job ⟨8,5,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2027) (checked grid8x5x1 block2027_0_0)

theorem solved1657 : Job ⟨8,5,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1657) (checked grid8x5x1 block1657_0_0)

theorem solved1392 : Job ⟨8,5,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1392) (checked grid8x5x1 block1392_0_0)

theorem solved1151 : Job ⟨8,5,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1151) (checked grid8x5x1 block1151_0_0)

theorem solved2370 : Job ⟨8,5,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2370) (checked grid8x5x1 block2370_0_0)

theorem solved1917 : Job ⟨8,5,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1917) (checked grid8x5x1 block1917_0_0)

theorem solved1393 : Job ⟨8,5,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1393) (checked grid8x5x1 block1393_0_0)

theorem solved0870 : Job ⟨8,5,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0870) (checked grid8x5x1 block0870_0_0)

theorem solved2582 : Job ⟨8,5,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2582) (checked grid8x5x1 block2582_0_0)

theorem solved2231 : Job ⟨8,5,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2231) (checked grid8x5x1 block2231_0_0)

theorem done8x5x1 : Done ⟨8,5,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩]) (by decide +kernel)
    (cons_job solved0869
    (cons_job solved1387
    (cons_job solved1916
    (cons_job solved2350
    (cons_job solved1029
    (cons_job solved1150
    (cons_job solved1388
    (cons_job solved1656
    (cons_job solved2014
    (cons_job solved1561
    (cons_job solved1389
    (cons_job solved1390
    (cons_job solved1391
    (cons_job solved1550
    (cons_job solved2027
    (cons_job solved1657
    (cons_job solved1392
    (cons_job solved1151
    (cons_job solved2370
    (cons_job solved1917
    (cons_job solved1393
    (cons_job solved0870
    (cons_job solved2582
    (cons_job solved2231
    (nil_jobs _)))))))))))))))))))))))))

theorem solved2121 : Job ⟨9,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2121) (checked grid9x3x1 block2121_0_0)

theorem solved2513 : Job ⟨9,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2513) (checked grid9x3x1 block2513_0_0)

theorem solved1875 : Job ⟨9,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1875) (checked grid9x3x1 block1875_0_0)

theorem solved2122 : Job ⟨9,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2122) (checked grid9x3x1 block2122_0_0)

theorem solved2408 : Job ⟨9,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2408) (checked grid9x3x1 block2408_0_0)

theorem solved2078 : Job ⟨9,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2078) (checked grid9x3x1 block2078_0_0)

theorem solved2123 : Job ⟨9,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2123) (checked grid9x3x1 block2123_0_0)

theorem solved2261 : Job ⟨9,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2261) (checked grid9x3x1 block2261_0_0)

theorem solved2267 : Job ⟨9,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2267) (checked grid9x3x1 block2267_0_0)

theorem solved2124 : Job ⟨9,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2124) (checked grid9x3x1 block2124_0_0)

theorem solved2069 : Job ⟨9,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2069) (checked grid9x3x1 block2069_0_0)

theorem solved2419 : Job ⟨9,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2419) (checked grid9x3x1 block2419_0_0)

theorem solved2125 : Job ⟨9,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2125) (checked grid9x3x1 block2125_0_0)

theorem solved2515 : Job ⟨9,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2515) (checked grid9x3x1 block2515_0_0)

theorem solved2126 : Job ⟨9,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2126) (checked grid9x3x1 block2126_0_0)

theorem done9x3x1 : Done ⟨9,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨8,1,1⟩,⟨8,2,1⟩]) (by decide +kernel)
    (cons_job solved2121
    (cons_job solved2513
    (cons_job solved1875
    (cons_job solved2122
    (cons_job solved2408
    (cons_job solved2078
    (cons_job solved2123
    (cons_job solved2261
    (cons_job solved2267
    (cons_job solved2124
    (cons_job solved2069
    (cons_job solved2419
    (cons_job solved2125
    (cons_job solved2515
    (cons_job solved2126
    (nil_jobs _))))))))))))))))

theorem solved1290 : Job ⟨9,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1290) (checked grid9x4x1 block1290_0_0)

theorem solved1918 : Job ⟨9,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1918) (checked grid9x4x1 block1918_0_0)

theorem solved2409 : Job ⟨9,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2409) (checked grid9x4x1 block2409_0_0)

theorem solved1111 : Job ⟨9,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1111) (checked grid9x4x1 block1111_0_0)

theorem solved1394 : Job ⟨9,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1394) (checked grid9x4x1 block1394_0_0)

theorem solved1817 : Job ⟨9,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1817) (checked grid9x4x1 block1817_0_0)

theorem solved2198 : Job ⟨9,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2198) (checked grid9x4x1 block2198_0_0)

theorem solved1553 : Job ⟨9,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1553) (checked grid9x4x1 block1553_0_0)

theorem solved1576 : Job ⟨9,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1576) (checked grid9x4x1 block1576_0_0)

theorem solved1660 : Job ⟨9,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1660) (checked grid9x4x1 block1660_0_0)

theorem solved1867 : Job ⟨9,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1867) (checked grid9x4x1 block1867_0_0)

theorem solved1876 : Job ⟨9,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1876) (checked grid9x4x1 block1876_0_0)

theorem solved1661 : Job ⟨9,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1661) (checked grid9x4x1 block1661_0_0)

theorem solved1577 : Job ⟨9,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1577) (checked grid9x4x1 block1577_0_0)

theorem solved1539 : Job ⟨9,4,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1539) (checked grid9x4x1 block1539_0_0)

theorem solved2213 : Job ⟨9,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2213) (checked grid9x4x1 block2213_0_0)

theorem solved1818 : Job ⟨9,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1818) (checked grid9x4x1 block1818_0_0)

theorem solved1395 : Job ⟨9,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1395) (checked grid9x4x1 block1395_0_0)

theorem solved2420 : Job ⟨9,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2420) (checked grid9x4x1 block2420_0_0)

theorem solved1919 : Job ⟨9,4,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1919) (checked grid9x4x1 block1919_0_0)

theorem solved1291 : Job ⟨9,4,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1291) (checked grid9x4x1 block1291_0_0)

theorem solved2587 : Job ⟨9,4,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2587) (checked grid9x4x1 block2587_0_0)

theorem done9x4x1 : Done ⟨9,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩]) (by decide +kernel)
    (cons_job solved1290
    (cons_job solved1918
    (cons_job solved2409
    (cons_job solved1111
    (cons_job solved1394
    (cons_job solved1817
    (cons_job solved2198
    (cons_job solved1553
    (cons_job solved1576
    (cons_job solved1660
    (cons_job solved1867
    (cons_job solved1876
    (cons_job solved1661
    (cons_job solved1577
    (cons_job solved1539
    (cons_job solved2213
    (cons_job solved1818
    (cons_job solved1395
    (cons_job solved2420
    (cons_job solved1919
    (cons_job solved1291
    (cons_job solved2587
    (nil_jobs _)))))))))))))))))))))))

theorem solved1920 : Job ⟨10,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1920) (checked grid10x3x1 block1920_0_0)

theorem solved2460 : Job ⟨10,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2460) (checked grid10x3x1 block2460_0_0)

theorem solved1541 : Job ⟨10,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1541) (checked grid10x3x1 block1541_0_0)

theorem solved1921 : Job ⟨10,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1921) (checked grid10x3x1 block1921_0_0)

theorem solved2328 : Job ⟨10,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2328) (checked grid10x3x1 block2328_0_0)

theorem solved1778 : Job ⟨10,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1778) (checked grid10x3x1 block1778_0_0)

theorem solved1922 : Job ⟨10,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1922) (checked grid10x3x1 block1922_0_0)

theorem solved2178 : Job ⟨10,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2178) (checked grid10x3x1 block2178_0_0)

theorem solved2008 : Job ⟨10,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2008) (checked grid10x3x1 block2008_0_0)

theorem solved1923 : Job ⟨10,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1923) (checked grid10x3x1 block1923_0_0)

theorem solved1999 : Job ⟨10,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1999) (checked grid10x3x1 block1999_0_0)

theorem solved2199 : Job ⟨10,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2199) (checked grid10x3x1 block2199_0_0)

theorem solved1924 : Job ⟨10,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1924) (checked grid10x3x1 block1924_0_0)

theorem solved1758 : Job ⟨10,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1758) (checked grid10x3x1 block1758_0_0)

theorem solved2344 : Job ⟨10,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2344) (checked grid10x3x1 block2344_0_0)

theorem solved1925 : Job ⟨10,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1925) (checked grid10x3x1 block1925_0_0)

theorem solved2471 : Job ⟨10,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2471) (checked grid10x3x1 block2471_0_0)

theorem solved1926 : Job ⟨10,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1926) (checked grid10x3x1 block1926_0_0)

theorem done10x3x1 : Done ⟨10,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨9,1,1⟩,⟨9,2,1⟩]) (by decide +kernel)
    (cons_job solved1920
    (cons_job solved2460
    (cons_job solved1541
    (cons_job solved1921
    (cons_job solved2328
    (cons_job solved1778
    (cons_job solved1922
    (cons_job solved2178
    (cons_job solved2008
    (cons_job solved1923
    (cons_job solved1999
    (cons_job solved2199
    (cons_job solved1924
    (cons_job solved1758
    (cons_job solved2344
    (cons_job solved1925
    (cons_job solved2471
    (cons_job solved1926
    (nil_jobs _)))))))))))))))))))

theorem solved0877 : Job ⟨10,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0877) (checked grid10x4x1 block0877_0_0)

theorem solved1664 : Job ⟨10,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1664) (checked grid10x4x1 block1664_0_0)

theorem solved2329 : Job ⟨10,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2329) (checked grid10x4x1 block2329_0_0)

theorem solved0612 : Job ⟨10,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0612) (checked grid10x4x1 block0612_0_0)

theorem solved1064 : Job ⟨10,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1064) (checked grid10x4x1 block1064_0_0)

theorem solved1578 : Job ⟨10,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1578) (checked grid10x4x1 block1578_0_0)

theorem solved2064 : Job ⟨10,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2064) (checked grid10x4x1 block2064_0_0)

theorem solved1017 : Job ⟨10,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1017) (checked grid10x4x1 block1017_0_0)

theorem solved1156 : Job ⟨10,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1156) (checked grid10x4x1 block1156_0_0)

theorem solved1400 : Job ⟨10,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1400) (checked grid10x4x1 block1400_0_0)

theorem solved1759 : Job ⟨10,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1759) (checked grid10x4x1 block1759_0_0)

theorem solved1332 : Job ⟨10,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1332) (checked grid10x4x1 block1332_0_0)

theorem solved1292 : Job ⟨10,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1292) (checked grid10x4x1 block1292_0_0)

theorem solved1293 : Job ⟨10,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1293) (checked grid10x4x1 block1293_0_0)

theorem solved1325 : Job ⟨10,4,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1325) (checked grid10x4x1 block1325_0_0)

theorem solved1779 : Job ⟨10,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1779) (checked grid10x4x1 block1779_0_0)

theorem solved1401 : Job ⟨10,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1401) (checked grid10x4x1 block1401_0_0)

theorem solved1157 : Job ⟨10,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1157) (checked grid10x4x1 block1157_0_0)

theorem solved1007 : Job ⟨10,4,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan1007) (checked grid10x4x1 block1007_0_0)

theorem solved2073 : Job ⟨10,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2073) (checked grid10x4x1 block2073_0_0)

theorem solved1579 : Job ⟨10,4,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1579) (checked grid10x4x1 block1579_0_0)

theorem solved1065 : Job ⟨10,4,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1065) (checked grid10x4x1 block1065_0_0)

theorem solved2345 : Job ⟨10,4,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2345) (checked grid10x4x1 block2345_0_0)

theorem solved1665 : Job ⟨10,4,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1665) (checked grid10x4x1 block1665_0_0)

theorem solved0878 : Job ⟨10,4,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0878) (checked grid10x4x1 block0878_0_0)

theorem solved2540 : Job ⟨10,4,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2540) (checked grid10x4x1 block2540_0_0)

theorem done10x4x1 : Done ⟨10,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩]) (by decide +kernel)
    (cons_job solved0877
    (cons_job solved1664
    (cons_job solved2329
    (cons_job solved0612
    (cons_job solved1064
    (cons_job solved1578
    (cons_job solved2064
    (cons_job solved1017
    (cons_job solved1156
    (cons_job solved1400
    (cons_job solved1759
    (cons_job solved1332
    (cons_job solved1292
    (cons_job solved1293
    (cons_job solved1325
    (cons_job solved1779
    (cons_job solved1401
    (cons_job solved1157
    (cons_job solved1007
    (cons_job solved2073
    (cons_job solved1579
    (cons_job solved1065
    (cons_job solved2345
    (cons_job solved1665
    (cons_job solved0878
    (cons_job solved2540
    (nil_jobs _)))))))))))))))))))))))))))

theorem solved1666 : Job ⟨11,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1666) (checked grid11x3x1 block1666_0_0)

theorem solved2401 : Job ⟨11,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2401) (checked grid11x3x1 block2401_0_0)

theorem solved1108 : Job ⟨11,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1108) (checked grid11x3x1 block1108_0_0)

theorem solved1667 : Job ⟨11,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1667) (checked grid11x3x1 block1667_0_0)

theorem solved2247 : Job ⟨11,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2247) (checked grid11x3x1 block2247_0_0)

theorem solved1326 : Job ⟨11,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1326) (checked grid11x3x1 block1326_0_0)

theorem solved1668 : Job ⟨11,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1668) (checked grid11x3x1 block1668_0_0)

theorem solved2059 : Job ⟨11,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2059) (checked grid11x3x1 block2059_0_0)

theorem solved1611 : Job ⟨11,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1611) (checked grid11x3x1 block1611_0_0)

theorem solved1669 : Job ⟨11,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1669) (checked grid11x3x1 block1669_0_0)

theorem solved1852 : Job ⟨11,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1852) (checked grid11x3x1 block1852_0_0)

theorem solved1863 : Job ⟨11,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1863) (checked grid11x3x1 block1863_0_0)

theorem solved1670 : Job ⟨11,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1670) (checked grid11x3x1 block1670_0_0)

theorem solved1603 : Job ⟨11,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1603) (checked grid11x3x1 block1603_0_0)

theorem solved2065 : Job ⟨11,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2065) (checked grid11x3x1 block2065_0_0)

theorem solved1671 : Job ⟨11,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1671) (checked grid11x3x1 block1671_0_0)

theorem solved1319 : Job ⟨11,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1319) (checked grid11x3x1 block1319_0_0)

theorem solved2259 : Job ⟨11,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2259) (checked grid11x3x1 block2259_0_0)

theorem solved1672 : Job ⟨11,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1672) (checked grid11x3x1 block1672_0_0)

theorem solved2403 : Job ⟨11,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2403) (checked grid11x3x1 block2403_0_0)

theorem solved1673 : Job ⟨11,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1673) (checked grid11x3x1 block1673_0_0)

theorem done11x3x1 : Done ⟨11,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨10,1,1⟩,⟨10,2,1⟩]) (by decide +kernel)
    (cons_job solved1666
    (cons_job solved2401
    (cons_job solved1108
    (cons_job solved1667
    (cons_job solved2247
    (cons_job solved1326
    (cons_job solved1668
    (cons_job solved2059
    (cons_job solved1611
    (cons_job solved1669
    (cons_job solved1852
    (cons_job solved1863
    (cons_job solved1670
    (cons_job solved1603
    (cons_job solved2065
    (cons_job solved1671
    (cons_job solved1319
    (cons_job solved2259
    (cons_job solved1672
    (cons_job solved2403
    (cons_job solved1673
    (nil_jobs _))))))))))))))))))))))

theorem solved0579 : Job ⟨11,4,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0579) (checked grid11x4x1 block0579_0_0)

theorem solved1404 : Job ⟨11,4,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1404) (checked grid11x4x1 block1404_0_0)

theorem solved2248 : Job ⟨11,4,1⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2248) (checked grid11x4x1 block2248_0_0)

theorem solved0293 : Job ⟨11,4,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0293) (checked grid11x4x1 block0293_0_0)

theorem solved0654 : Job ⟨11,4,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0654) (checked grid11x4x1 block0654_0_0)

theorem solved1294 : Job ⟨11,4,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1294) (checked grid11x4x1 block1294_0_0)

theorem solved1993 : Job ⟨11,4,1⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1993) (checked grid11x4x1 block1993_0_0)

theorem solved0565 : Job ⟨11,4,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0565) (checked grid11x4x1 block0565_0_0)

theorem solved0786 : Job ⟨11,4,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0786) (checked grid11x4x1 block0786_0_0)

theorem solved1160 : Job ⟨11,4,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1160) (checked grid11x4x1 block1160_0_0)

theorem solved1604 : Job ⟨11,4,1⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan1604) (checked grid11x4x1 block1604_0_0)

theorem solved0817 : Job ⟨11,4,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0817) (checked grid11x4x1 block0817_0_0)

theorem solved0881 : Job ⟨11,4,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0881) (checked grid11x4x1 block0881_0_0)

theorem solved1066 : Job ⟨11,4,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1066) (checked grid11x4x1 block1066_0_0)

theorem solved1262 : Job ⟨11,4,1⟩ ⟨6,4,1⟩ :=
  branch_root (p := plan1262) (checked grid11x4x1 block1262_0_0)

theorem solved1271 : Job ⟨11,4,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1271) (checked grid11x4x1 block1271_0_0)

theorem solved1067 : Job ⟨11,4,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1067) (checked grid11x4x1 block1067_0_0)

theorem solved0882 : Job ⟨11,4,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan0882) (checked grid11x4x1 block0882_0_0)

theorem solved0814 : Job ⟨11,4,1⟩ ⟨7,4,1⟩ :=
  branch_root (p := plan0814) (checked grid11x4x1 block0814_0_0)

theorem solved1612 : Job ⟨11,4,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1612) (checked grid11x4x1 block1612_0_0)

theorem solved1161 : Job ⟨11,4,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1161) (checked grid11x4x1 block1161_0_0)

theorem solved0787 : Job ⟨11,4,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0787) (checked grid11x4x1 block0787_0_0)

theorem solved0560 : Job ⟨11,4,1⟩ ⟨8,4,1⟩ :=
  branch_root (p := plan0560) (checked grid11x4x1 block0560_0_0)

theorem solved2002 : Job ⟨11,4,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2002) (checked grid11x4x1 block2002_0_0)

theorem solved1295 : Job ⟨11,4,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1295) (checked grid11x4x1 block1295_0_0)

theorem solved0655 : Job ⟨11,4,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0655) (checked grid11x4x1 block0655_0_0)

theorem solved2260 : Job ⟨11,4,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2260) (checked grid11x4x1 block2260_0_0)

theorem solved1405 : Job ⟨11,4,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1405) (checked grid11x4x1 block1405_0_0)

theorem solved0580 : Job ⟨11,4,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0580) (checked grid11x4x1 block0580_0_0)

theorem solved2509 : Job ⟨11,4,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2509) (checked grid11x4x1 block2509_0_0)

theorem done11x4x1 : Done ⟨11,4,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩]) (by decide +kernel)
    (cons_job solved0579
    (cons_job solved1404
    (cons_job solved2248
    (cons_job solved0293
    (cons_job solved0654
    (cons_job solved1294
    (cons_job solved1993
    (cons_job solved0565
    (cons_job solved0786
    (cons_job solved1160
    (cons_job solved1604
    (cons_job solved0817
    (cons_job solved0881
    (cons_job solved1066
    (cons_job solved1262
    (cons_job solved1271
    (cons_job solved1067
    (cons_job solved0882
    (cons_job solved0814
    (cons_job solved1612
    (cons_job solved1161
    (cons_job solved0787
    (cons_job solved0560
    (cons_job solved2002
    (cons_job solved1295
    (cons_job solved0655
    (cons_job solved2260
    (cons_job solved1405
    (cons_job solved0580
    (cons_job solved2509
    (nil_jobs _)))))))))))))))))))))))))))))))

theorem solved1406 : Job ⟨12,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1406) (checked grid12x3x1 block1406_0_0)

theorem solved2309 : Job ⟨12,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2309) (checked grid12x3x1 block2309_0_0)

theorem solved0762 : Job ⟨12,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0762) (checked grid12x3x1 block0762_0_0)

theorem solved1407 : Job ⟨12,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1407) (checked grid12x3x1 block1407_0_0)

theorem solved2147 : Job ⟨12,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2147) (checked grid12x3x1 block2147_0_0)

theorem solved1004 : Job ⟨12,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1004) (checked grid12x3x1 block1004_0_0)

theorem solved1408 : Job ⟨12,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1408) (checked grid12x3x1 block1408_0_0)

theorem solved1976 : Job ⟨12,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1976) (checked grid12x3x1 block1976_0_0)

theorem solved1263 : Job ⟨12,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1263) (checked grid12x3x1 block1263_0_0)

theorem solved1409 : Job ⟨12,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1409) (checked grid12x3x1 block1409_0_0)

theorem solved1742 : Job ⟨12,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1742) (checked grid12x3x1 block1742_0_0)

theorem solved1532 : Job ⟨12,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1532) (checked grid12x3x1 block1532_0_0)

theorem solved1410 : Job ⟨12,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1410) (checked grid12x3x1 block1410_0_0)

theorem solved1512 : Job ⟨12,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1512) (checked grid12x3x1 block1512_0_0)

theorem solved1752 : Job ⟨12,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1752) (checked grid12x3x1 block1752_0_0)

theorem solved1411 : Job ⟨12,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1411) (checked grid12x3x1 block1411_0_0)

theorem solved1257 : Job ⟨12,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1257) (checked grid12x3x1 block1257_0_0)

theorem solved1994 : Job ⟨12,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1994) (checked grid12x3x1 block1994_0_0)

theorem solved1412 : Job ⟨12,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1412) (checked grid12x3x1 block1412_0_0)

theorem solved0993 : Job ⟨12,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0993) (checked grid12x3x1 block0993_0_0)

theorem solved2170 : Job ⟨12,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2170) (checked grid12x3x1 block2170_0_0)

theorem solved1413 : Job ⟨12,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1413) (checked grid12x3x1 block1413_0_0)

theorem solved2319 : Job ⟨12,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2319) (checked grid12x3x1 block2319_0_0)

theorem solved1414 : Job ⟨12,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1414) (checked grid12x3x1 block1414_0_0)

theorem done12x3x1 : Done ⟨12,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨11,1,1⟩,⟨11,2,1⟩]) (by decide +kernel)
    (cons_job solved1406
    (cons_job solved2309
    (cons_job solved0762
    (cons_job solved1407
    (cons_job solved2147
    (cons_job solved1004
    (cons_job solved1408
    (cons_job solved1976
    (cons_job solved1263
    (cons_job solved1409
    (cons_job solved1742
    (cons_job solved1532
    (cons_job solved1410
    (cons_job solved1512
    (cons_job solved1752
    (cons_job solved1411
    (cons_job solved1257
    (cons_job solved1994
    (cons_job solved1412
    (cons_job solved0993
    (cons_job solved2170
    (cons_job solved1413
    (cons_job solved2319
    (cons_job solved1414
    (nil_jobs _)))))))))))))))))))))))))

theorem solved1166 : Job ⟨13,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1166) (checked grid13x3x1 block1166_0_0)

theorem solved2241 : Job ⟨13,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2241) (checked grid13x3x1 block2241_0_0)

theorem solved0446 : Job ⟨13,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0446) (checked grid13x3x1 block0446_0_0)

theorem solved1167 : Job ⟨13,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1167) (checked grid13x3x1 block1167_0_0)

theorem solved2051 : Job ⟨13,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2051) (checked grid13x3x1 block2051_0_0)

theorem solved0605 : Job ⟨13,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0605) (checked grid13x3x1 block0605_0_0)

theorem solved1168 : Job ⟨13,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1168) (checked grid13x3x1 block1168_0_0)

theorem solved1835 : Job ⟨13,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1835) (checked grid13x3x1 block1835_0_0)

theorem solved0812 : Job ⟨13,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0812) (checked grid13x3x1 block0812_0_0)

theorem solved1169 : Job ⟨13,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1169) (checked grid13x3x1 block1169_0_0)

theorem solved1595 : Job ⟨13,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1595) (checked grid13x3x1 block1595_0_0)

theorem solved1102 : Job ⟨13,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1102) (checked grid13x3x1 block1102_0_0)

theorem solved1170 : Job ⟨13,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1170) (checked grid13x3x1 block1170_0_0)

theorem solved1312 : Job ⟨13,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1312) (checked grid13x3x1 block1312_0_0)

theorem solved1316 : Job ⟨13,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1316) (checked grid13x3x1 block1316_0_0)

theorem solved1171 : Job ⟨13,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1171) (checked grid13x3x1 block1171_0_0)

theorem solved1095 : Job ⟨13,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1095) (checked grid13x3x1 block1095_0_0)

theorem solved1600 : Job ⟨13,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1600) (checked grid13x3x1 block1600_0_0)

theorem solved1172 : Job ⟨13,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1172) (checked grid13x3x1 block1172_0_0)

theorem solved0809 : Job ⟨13,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0809) (checked grid13x3x1 block0809_0_0)

theorem solved1846 : Job ⟨13,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1846) (checked grid13x3x1 block1846_0_0)

theorem solved1173 : Job ⟨13,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1173) (checked grid13x3x1 block1173_0_0)

theorem solved0598 : Job ⟨13,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0598) (checked grid13x3x1 block0598_0_0)

theorem solved2057 : Job ⟨13,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2057) (checked grid13x3x1 block2057_0_0)

theorem solved1174 : Job ⟨13,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1174) (checked grid13x3x1 block1174_0_0)

theorem solved2244 : Job ⟨13,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan2244) (checked grid13x3x1 block2244_0_0)

theorem solved1175 : Job ⟨13,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan1175) (checked grid13x3x1 block1175_0_0)

theorem done13x3x1 : Done ⟨13,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨12,1,1⟩,⟨12,2,1⟩]) (by decide +kernel)
    (cons_job solved1166
    (cons_job solved2241
    (cons_job solved0446
    (cons_job solved1167
    (cons_job solved2051
    (cons_job solved0605
    (cons_job solved1168
    (cons_job solved1835
    (cons_job solved0812
    (cons_job solved1169
    (cons_job solved1595
    (cons_job solved1102
    (cons_job solved1170
    (cons_job solved1312
    (cons_job solved1316
    (cons_job solved1171
    (cons_job solved1095
    (cons_job solved1600
    (cons_job solved1172
    (cons_job solved0809
    (cons_job solved1846
    (cons_job solved1173
    (cons_job solved0598
    (cons_job solved2057
    (cons_job solved1174
    (cons_job solved2244
    (cons_job solved1175
    (nil_jobs _))))))))))))))))))))))))))))

theorem solved0889 : Job ⟨14,3,1⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0889) (checked grid14x3x1 block0889_0_0)

theorem solved2131 : Job ⟨14,3,1⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2131) (checked grid14x3x1 block2131_0_0)

theorem solved0268 : Job ⟨14,3,1⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0268) (checked grid14x3x1 block0268_0_0)

theorem solved0890 : Job ⟨14,3,1⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0890) (checked grid14x3x1 block0890_0_0)

theorem solved1947 : Job ⟨14,3,1⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1947) (checked grid14x3x1 block1947_0_0)

theorem solved0393 : Job ⟨14,3,1⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0393) (checked grid14x3x1 block0393_0_0)

theorem solved0891 : Job ⟨14,3,1⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0891) (checked grid14x3x1 block0891_0_0)

theorem solved1714 : Job ⟨14,3,1⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1714) (checked grid14x3x1 block1714_0_0)

theorem solved0556 : Job ⟨14,3,1⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0556) (checked grid14x3x1 block0556_0_0)

theorem solved0892 : Job ⟨14,3,1⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan0892) (checked grid14x3x1 block0892_0_0)

theorem solved1493 : Job ⟨14,3,1⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1493) (checked grid14x3x1 block1493_0_0)

theorem solved0754 : Job ⟨14,3,1⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0754) (checked grid14x3x1 block0754_0_0)

theorem solved0893 : Job ⟨14,3,1⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan0893) (checked grid14x3x1 block0893_0_0)

theorem solved1245 : Job ⟨14,3,1⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1245) (checked grid14x3x1 block1245_0_0)

theorem solved0988 : Job ⟨14,3,1⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0988) (checked grid14x3x1 block0988_0_0)

theorem solved0894 : Job ⟨14,3,1⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan0894) (checked grid14x3x1 block0894_0_0)

theorem solved0981 : Job ⟨14,3,1⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan0981) (checked grid14x3x1 block0981_0_0)

theorem solved1256 : Job ⟨14,3,1⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1256) (checked grid14x3x1 block1256_0_0)

theorem solved0895 : Job ⟨14,3,1⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan0895) (checked grid14x3x1 block0895_0_0)

theorem solved0744 : Job ⟨14,3,1⟩ ⟨9,3,1⟩ :=
  branch_root (p := plan0744) (checked grid14x3x1 block0744_0_0)

theorem solved1506 : Job ⟨14,3,1⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1506) (checked grid14x3x1 block1506_0_0)

theorem solved0896 : Job ⟨14,3,1⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan0896) (checked grid14x3x1 block0896_0_0)

theorem solved0553 : Job ⟨14,3,1⟩ ⟨10,3,1⟩ :=
  branch_root (p := plan0553) (checked grid14x3x1 block0553_0_0)

theorem solved1735 : Job ⟨14,3,1⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan1735) (checked grid14x3x1 block1735_0_0)

theorem solved0897 : Job ⟨14,3,1⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan0897) (checked grid14x3x1 block0897_0_0)

theorem solved0384 : Job ⟨14,3,1⟩ ⟨11,3,1⟩ :=
  branch_root (p := plan0384) (checked grid14x3x1 block0384_0_0)

theorem solved1966 : Job ⟨14,3,1⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan1966) (checked grid14x3x1 block1966_0_0)

theorem solved0898 : Job ⟨14,3,1⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan0898) (checked grid14x3x1 block0898_0_0)

theorem solved2139 : Job ⟨14,3,1⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan2139) (checked grid14x3x1 block2139_0_0)

theorem solved0899 : Job ⟨14,3,1⟩ ⟨13,2,1⟩ :=
  branch_root (p := plan0899) (checked grid14x3x1 block0899_0_0)

theorem done14x3x1 : Done ⟨14,3,1⟩ :=
  complete (vs := [⟨3,2,1⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩,⟨9,3,1⟩,⟨10,1,1⟩,⟨10,2,1⟩,⟨10,3,1⟩,⟨11,1,1⟩,⟨11,2,1⟩,⟨11,3,1⟩,⟨12,1,1⟩,⟨12,2,1⟩,⟨13,1,1⟩,⟨13,2,1⟩]) (by decide +kernel)
    (cons_job solved0889
    (cons_job solved2131
    (cons_job solved0268
    (cons_job solved0890
    (cons_job solved1947
    (cons_job solved0393
    (cons_job solved0891
    (cons_job solved1714
    (cons_job solved0556
    (cons_job solved0892
    (cons_job solved1493
    (cons_job solved0754
    (cons_job solved0893
    (cons_job solved1245
    (cons_job solved0988
    (cons_job solved0894
    (cons_job solved0981
    (cons_job solved1256
    (cons_job solved0895
    (cons_job solved0744
    (cons_job solved1506
    (cons_job solved0896
    (cons_job solved0553
    (cons_job solved1735
    (cons_job solved0897
    (cons_job solved0384
    (cons_job solved1966
    (cons_job solved0898
    (cons_job solved2139
    (cons_job solved0899
    (nil_jobs _)))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
