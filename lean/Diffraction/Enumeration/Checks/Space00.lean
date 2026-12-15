import Diffraction.Enumeration.Eligibility
import Diffraction.Enumeration.Checks.Graphs
import Diffraction.Enumeration.Checks.Batch0143
import Diffraction.Enumeration.Checks.Batch0144
import Diffraction.Enumeration.Checks.Batch0145
import Diffraction.Enumeration.Checks.Batch0146
import Diffraction.Enumeration.Checks.Batch0147
import Diffraction.Enumeration.Checks.Batch0148
import Diffraction.Enumeration.Checks.Batch0149
import Diffraction.Enumeration.Checks.Batch0150
import Diffraction.Enumeration.Checks.Batch0151
import Diffraction.Enumeration.Checks.Batch0152
import Diffraction.Enumeration.Checks.Batch0153
import Diffraction.Enumeration.Checks.Batch0154
import Diffraction.Enumeration.Checks.Batch0155
import Diffraction.Enumeration.Checks.Batch0156
import Diffraction.Enumeration.Checks.Batch0157
import Diffraction.Enumeration.Checks.Batch0158
import Diffraction.Enumeration.Checks.Batch0159
import Diffraction.Enumeration.Checks.Batch0160
import Diffraction.Enumeration.Checks.Batch0161
import Diffraction.Enumeration.Checks.Batch0162
import Diffraction.Enumeration.Checks.Batch0163
import Diffraction.Enumeration.Checks.Batch0164
import Diffraction.Enumeration.Checks.Batch0165
import Diffraction.Enumeration.Checks.Batch0166
import Diffraction.Enumeration.Checks.Batch0167
import Diffraction.Enumeration.Checks.Batch0168
import Diffraction.Enumeration.Checks.Batch0169

/-! Exhaust the branch trees and compare their lengths against the mathematical manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix

theorem solved2628 : Job ⟨4,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2628) (checked grid4x2x2 block2628_0_0)

theorem solved2629 : Job ⟨4,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2629) (checked grid4x2x2 block2629_0_0)

theorem solved2633 : Job ⟨4,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2633) (checked grid4x2x2 block2633_0_0)

theorem done4x2x2 : Done ⟨4,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨4,1,1⟩]) (by decide +kernel)
    (cons_job solved2628
    (cons_job solved2629
    (cons_job solved2633
    (nil_jobs _))))

theorem solved2612 : Job ⟨4,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2612) (checked grid4x3x2 block2612_0_0)

theorem solved2558 : Job ⟨4,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2558) (checked grid4x3x2 block2558_0_0)

theorem solved2551 : Job ⟨4,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2551) (checked grid4x3x2 block2551_0_0)

theorem solved2608 : Job ⟨4,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2608) (checked grid4x3x2 block2608_0_0)

theorem solved2626 : Job ⟨4,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2626) (checked grid4x3x2 block2626_0_0)

theorem solved2613 : Job ⟨4,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2613) (checked grid4x3x2 block2613_0_0)

theorem done4x3x2 : Done ⟨4,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,2,1⟩]) (by decide +kernel)
    (cons_job solved2612
    (cons_job solved2558
    (cons_job solved2551
    (cons_job solved2608
    (cons_job solved2626
    (cons_job solved2613
    (nil_jobs _)))))))

theorem solved2352 : Job ⟨4,3,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2352) (checked grid4x3x3 block2352_0_0)

theorem solved2559 : Job ⟨4,3,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2559) (checked grid4x3x3 block2559_0_0)

theorem solved2353 : Job ⟨4,3,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2353) (checked grid4x3x3 block2353_0_0)

theorem solved2285 : Job ⟨4,3,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2285) (checked grid4x3x3 block2285_0_0)

theorem solved2330 : Job ⟨4,3,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan2330) (checked grid4x3x3 block2330_0_0)

theorem solved2560 : Job ⟨4,3,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2560) (checked grid4x3x3 block2560_0_0)

theorem solved2331 : Job ⟨4,3,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2331) (checked grid4x3x3 block2331_0_0)

theorem solved2588 : Job ⟨4,3,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2588) (checked grid4x3x3 block2588_0_0)

theorem solved2561 : Job ⟨4,3,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2561) (checked grid4x3x3 block2561_0_0)

theorem solved2562 : Job ⟨4,3,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2562) (checked grid4x3x3 block2562_0_0)

theorem solved2354 : Job ⟨4,3,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2354) (checked grid4x3x3 block2354_0_0)

theorem done4x3x3 : Done ⟨4,3,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩]) (by decide +kernel)
    (cons_job solved2352
    (cons_job solved2559
    (cons_job solved2353
    (cons_job solved2285
    (cons_job solved2330
    (cons_job solved2560
    (cons_job solved2331
    (cons_job solved2588
    (cons_job solved2561
    (cons_job solved2562
    (cons_job solved2354
    (nil_jobs _))))))))))))

theorem solved2575 : Job ⟨4,4,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2575) (checked grid4x4x2 block2575_0_0)

theorem solved2332 : Job ⟨4,4,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2332) (checked grid4x4x2 block2332_0_0)

theorem solved2456 : Job ⟨4,4,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2456) (checked grid4x4x2 block2456_0_0)

theorem solved2461 : Job ⟨4,4,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2461) (checked grid4x4x2 block2461_0_0)

theorem solved2308 : Job ⟨4,4,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2308) (checked grid4x4x2 block2308_0_0)

theorem solved2569 : Job ⟨4,4,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2569) (checked grid4x4x2 block2569_0_0)

theorem solved2602 : Job ⟨4,4,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2602) (checked grid4x4x2 block2602_0_0)

theorem solved2617 : Job ⟨4,4,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2617) (checked grid4x4x2 block2617_0_0)

theorem solved2563 : Job ⟨4,4,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2563) (checked grid4x4x2 block2563_0_0)

theorem solved2520 : Job ⟨4,4,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2520) (checked grid4x4x2 block2520_0_0)

theorem done4x4x2 : Done ⟨4,4,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,3,1⟩]) (by decide +kernel)
    (cons_job solved2575
    (cons_job solved2332
    (cons_job solved2456
    (cons_job solved2461
    (cons_job solved2308
    (cons_job solved2569
    (cons_job solved2602
    (cons_job solved2617
    (cons_job solved2563
    (cons_job solved2520
    (nil_jobs _)))))))))))

theorem solved2015 : Job ⟨4,4,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2015) (checked grid4x4x3 block2015_0_0)

theorem solved2479 : Job ⟨4,4,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2479) (checked grid4x4x3 block2479_0_0)

theorem solved1761 : Job ⟨4,4,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1761) (checked grid4x4x3 block1761_0_0)

theorem solved1889 : Job ⟨4,4,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1889) (checked grid4x4x3 block1889_0_0)

theorem solved2149 : Job ⟨4,4,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan2149) (checked grid4x4x3 block2149_0_0)

theorem solved2180 : Job ⟨4,4,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2180) (checked grid4x4x3 block2180_0_0)

theorem solved1890 : Job ⟨4,4,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1890) (checked grid4x4x3 block1890_0_0)

theorem solved1736 : Job ⟨4,4,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1736) (checked grid4x4x3 block1736_0_0)

theorem solved2472 : Job ⟨4,4,3⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2472) (checked grid4x4x3 block2472_0_0)

theorem solved2003 : Job ⟨4,4,3⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan2003) (checked grid4x4x3 block2003_0_0)

theorem solved2441 : Job ⟨4,4,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2441) (checked grid4x4x3 block2441_0_0)

theorem solved2480 : Job ⟨4,4,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2480) (checked grid4x4x3 block2480_0_0)

theorem solved2535 : Job ⟨4,4,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2535) (checked grid4x4x3 block2535_0_0)

theorem solved2410 : Job ⟨4,4,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2410) (checked grid4x4x3 block2410_0_0)

theorem solved2181 : Job ⟨4,4,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2181) (checked grid4x4x3 block2181_0_0)

theorem solved2411 : Job ⟨4,4,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2411) (checked grid4x4x3 block2411_0_0)

theorem solved1762 : Job ⟨4,4,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1762) (checked grid4x4x3 block1762_0_0)

theorem done4x4x3 : Done ⟨4,4,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩]) (by decide +kernel)
    (cons_job solved2015
    (cons_job solved2479
    (cons_job solved1761
    (cons_job solved1889
    (cons_job solved2149
    (cons_job solved2180
    (cons_job solved1890
    (cons_job solved1736
    (cons_job solved2472
    (cons_job solved2003
    (cons_job solved2441
    (cons_job solved2480
    (cons_job solved2535
    (cons_job solved2410
    (cons_job solved2181
    (cons_job solved2411
    (cons_job solved1762
    (nil_jobs _))))))))))))))))))

theorem solved2497 : Job ⟨4,5,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2497) (checked grid4x5x2 block2497_0_0)

theorem solved1977 : Job ⟨4,5,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1977) (checked grid4x5x2 block1977_0_0)

theorem solved2306 : Job ⟨4,5,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2306) (checked grid4x5x2 block2306_0_0)

theorem solved2150 : Job ⟨4,5,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2150) (checked grid4x5x2 block2150_0_0)

theorem solved2129 : Job ⟨4,5,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2129) (checked grid4x5x2 block2129_0_0)

theorem solved2310 : Job ⟨4,5,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2310) (checked grid4x5x2 block2310_0_0)

theorem solved1934 : Job ⟨4,5,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1934) (checked grid4x5x2 block1934_0_0)

theorem solved2490 : Job ⟨4,5,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2490) (checked grid4x5x2 block2490_0_0)

theorem solved2541 : Job ⟨4,5,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2541) (checked grid4x5x2 block2541_0_0)

theorem solved2593 : Job ⟨4,5,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2593) (checked grid4x5x2 block2593_0_0)

theorem solved2462 : Job ⟨4,5,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2462) (checked grid4x5x2 block2462_0_0)

theorem solved2382 : Job ⟨4,5,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2382) (checked grid4x5x2 block2382_0_0)

theorem solved2412 : Job ⟨4,5,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2412) (checked grid4x5x2 block2412_0_0)

theorem solved2355 : Job ⟨4,5,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2355) (checked grid4x5x2 block2355_0_0)

theorem done4x5x2 : Done ⟨4,5,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,4,1⟩]) (by decide +kernel)
    (cons_job solved2497
    (cons_job solved1977
    (cons_job solved2306
    (cons_job solved2150
    (cons_job solved2129
    (cons_job solved2310
    (cons_job solved1934
    (cons_job solved2490
    (cons_job solved2541
    (cons_job solved2593
    (cons_job solved2462
    (cons_job solved2382
    (cons_job solved2412
    (cons_job solved2355
    (nil_jobs _)))))))))))))))

theorem solved2383 : Job ⟨4,6,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2383) (checked grid4x6x2 block2383_0_0)

theorem solved1495 : Job ⟨4,6,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1495) (checked grid4x6x2 block1495_0_0)

theorem solved2127 : Job ⟨4,6,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2127) (checked grid4x6x2 block2127_0_0)

theorem solved1715 : Job ⟨4,6,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1715) (checked grid4x6x2 block1715_0_0)

theorem solved1931 : Job ⟨4,6,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1931) (checked grid4x6x2 block1931_0_0)

theorem solved1949 : Job ⟨4,6,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1949) (checked grid4x6x2 block1949_0_0)

theorem solved1679 : Job ⟨4,6,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1679) (checked grid4x6x2 block1679_0_0)

theorem solved2132 : Job ⟨4,6,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2132) (checked grid4x6x2 block2132_0_0)

theorem solved1431 : Job ⟨4,6,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan1431) (checked grid4x6x2 block1431_0_0)

theorem solved2371 : Job ⟨4,6,2⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan2371) (checked grid4x6x2 block2371_0_0)

theorem solved2442 : Job ⟨4,6,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2442) (checked grid4x6x2 block2442_0_0)

theorem solved2570 : Job ⟨4,6,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2570) (checked grid4x6x2 block2570_0_0)

theorem solved2320 : Job ⟨4,6,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2320) (checked grid4x6x2 block2320_0_0)

theorem solved2274 : Job ⟨4,6,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2274) (checked grid4x6x2 block2274_0_0)

theorem solved2251 : Job ⟨4,6,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2251) (checked grid4x6x2 block2251_0_0)

theorem solved1788 : Job ⟨4,6,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1788) (checked grid4x6x2 block1788_0_0)

theorem solved2184 : Job ⟨4,6,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2184) (checked grid4x6x2 block2184_0_0)

theorem solved2074 : Job ⟨4,6,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2074) (checked grid4x6x2 block2074_0_0)

theorem done4x6x2 : Done ⟨4,6,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,5,1⟩]) (by decide +kernel)
    (cons_job solved2383
    (cons_job solved1495
    (cons_job solved2127
    (cons_job solved1715
    (cons_job solved1931
    (cons_job solved1949
    (cons_job solved1679
    (cons_job solved2132
    (cons_job solved1431
    (cons_job solved2371
    (cons_job solved2442
    (cons_job solved2570
    (cons_job solved2320
    (cons_job solved2274
    (cons_job solved2251
    (cons_job solved1788
    (cons_job solved2184
    (cons_job solved2074
    (nil_jobs _)))))))))))))))))))

theorem solved2227 : Job ⟨4,7,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2227) (checked grid4x7x2 block2227_0_0)

theorem solved0970 : Job ⟨4,7,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0970) (checked grid4x7x2 block0970_0_0)

theorem solved1927 : Job ⟨4,7,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1927) (checked grid4x7x2 block1927_0_0)

theorem solved1228 : Job ⟨4,7,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1228) (checked grid4x7x2 block1228_0_0)

theorem solved1676 : Job ⟨4,7,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1676) (checked grid4x7x2 block1676_0_0)

theorem solved1461 : Job ⟨4,7,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1461) (checked grid4x7x2 block1461_0_0)

theorem solved1422 : Job ⟨4,7,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1422) (checked grid4x7x2 block1422_0_0)

theorem solved1691 : Job ⟨4,7,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan1691) (checked grid4x7x2 block1691_0_0)

theorem solved1187 : Job ⟨4,7,2⟩ ⟨3,5,2⟩ :=
  branch_root (p := plan1187) (checked grid4x7x2 block1187_0_0)

theorem solved1935 : Job ⟨4,7,2⟩ ⟨3,6,1⟩ :=
  branch_root (p := plan1935) (checked grid4x7x2 block1935_0_0)

theorem solved0914 : Job ⟨4,7,2⟩ ⟨3,6,2⟩ :=
  branch_root (p := plan0914) (checked grid4x7x2 block0914_0_0)

theorem solved2225 : Job ⟨4,7,2⟩ ⟨3,7,1⟩ :=
  branch_root (p := plan2225) (checked grid4x7x2 block2225_0_0)

theorem solved2284 : Job ⟨4,7,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2284) (checked grid4x7x2 block2284_0_0)

theorem solved2522 : Job ⟨4,7,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2522) (checked grid4x7x2 block2522_0_0)

theorem solved2152 : Job ⟨4,7,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2152) (checked grid4x7x2 block2152_0_0)

theorem solved2216 : Job ⟨4,7,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2216) (checked grid4x7x2 block2216_0_0)

theorem solved2053 : Job ⟨4,7,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2053) (checked grid4x7x2 block2053_0_0)

theorem solved1618 : Job ⟨4,7,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1618) (checked grid4x7x2 block1618_0_0)

theorem solved1980 : Job ⟨4,7,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1980) (checked grid4x7x2 block1980_0_0)

theorem solved1022 : Job ⟨4,7,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan1022) (checked grid4x7x2 block1022_0_0)

theorem solved1858 : Job ⟨4,7,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan1858) (checked grid4x7x2 block1858_0_0)

theorem solved1765 : Job ⟨4,7,2⟩ ⟨4,6,1⟩ :=
  branch_root (p := plan1765) (checked grid4x7x2 block1765_0_0)

theorem done4x7x2 : Done ⟨4,7,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨3,6,2⟩,⟨3,7,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,6,1⟩]) (by decide +kernel)
    (cons_job solved2227
    (cons_job solved0970
    (cons_job solved1927
    (cons_job solved1228
    (cons_job solved1676
    (cons_job solved1461
    (cons_job solved1422
    (cons_job solved1691
    (cons_job solved1187
    (cons_job solved1935
    (cons_job solved0914
    (cons_job solved2225
    (cons_job solved2284
    (cons_job solved2522
    (cons_job solved2152
    (cons_job solved2216
    (cons_job solved2053
    (cons_job solved1618
    (cons_job solved1980
    (cons_job solved1022
    (cons_job solved1858
    (cons_job solved1765
    (nil_jobs _)))))))))))))))))))))))

theorem solved2609 : Job ⟨5,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2609) (checked grid5x2x2 block2609_0_0)

theorem solved2610 : Job ⟨5,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2610) (checked grid5x2x2 block2610_0_0)

theorem solved2597 : Job ⟨5,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2597) (checked grid5x2x2 block2597_0_0)

theorem solved2606 : Job ⟨5,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2606) (checked grid5x2x2 block2606_0_0)

theorem solved2607 : Job ⟨5,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2607) (checked grid5x2x2 block2607_0_0)

theorem solved2630 : Job ⟨5,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2630) (checked grid5x2x2 block2630_0_0)

theorem done5x2x2 : Done ⟨5,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨5,1,1⟩]) (by decide +kernel)
    (cons_job solved2609
    (cons_job solved2610
    (cons_job solved2597
    (cons_job solved2606
    (cons_job solved2607
    (cons_job solved2630
    (nil_jobs _)))))))

theorem solved2523 : Job ⟨5,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2523) (checked grid5x3x2 block2523_0_0)

theorem solved2336 : Job ⟨5,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2336) (checked grid5x3x2 block2336_0_0)

theorem solved2457 : Job ⟨5,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2457) (checked grid5x3x2 block2457_0_0)

theorem solved2552 : Job ⟨5,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2552) (checked grid5x3x2 block2552_0_0)

theorem solved2436 : Job ⟨5,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2436) (checked grid5x3x2 block2436_0_0)

theorem solved2565 : Job ⟨5,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2565) (checked grid5x3x2 block2565_0_0)

theorem solved2464 : Job ⟨5,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2464) (checked grid5x3x2 block2464_0_0)

theorem solved2312 : Job ⟨5,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2312) (checked grid5x3x2 block2312_0_0)

theorem solved2516 : Job ⟨5,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2516) (checked grid5x3x2 block2516_0_0)

theorem solved2618 : Job ⟨5,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2618) (checked grid5x3x2 block2618_0_0)

theorem solved2576 : Job ⟨5,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2576) (checked grid5x3x2 block2576_0_0)

theorem done5x3x2 : Done ⟨5,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,2,1⟩]) (by decide +kernel)
    (cons_job solved2523
    (cons_job solved2336
    (cons_job solved2457
    (cons_job solved2552
    (cons_job solved2436
    (cons_job solved2565
    (cons_job solved2464
    (cons_job solved2312
    (cons_job solved2516
    (cons_job solved2618
    (cons_job solved2576
    (nil_jobs _))))))))))))

theorem solved1767 : Job ⟨5,3,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1767) (checked grid5x3x3 block1767_0_0)

theorem solved2414 : Job ⟨5,3,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2414) (checked grid5x3x3 block2414_0_0)

theorem solved1768 : Job ⟨5,3,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1768) (checked grid5x3x3 block1768_0_0)

theorem solved1898 : Job ⟨5,3,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1898) (checked grid5x3x3 block1898_0_0)

theorem solved2154 : Job ⟨5,3,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan2154) (checked grid5x3x3 block2154_0_0)

theorem solved2415 : Job ⟨5,3,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2415) (checked grid5x3x3 block2415_0_0)

theorem solved2155 : Job ⟨5,3,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2155) (checked grid5x3x3 block2155_0_0)

theorem solved1884 : Job ⟨5,3,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1884) (checked grid5x3x3 block1884_0_0)

theorem solved2186 : Job ⟨5,3,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2186) (checked grid5x3x3 block2186_0_0)

theorem solved2404 : Job ⟨5,3,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2404) (checked grid5x3x3 block2404_0_0)

theorem solved2187 : Job ⟨5,3,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2187) (checked grid5x3x3 block2187_0_0)

theorem solved1899 : Job ⟨5,3,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1899) (checked grid5x3x3 block1899_0_0)

theorem solved1749 : Job ⟨5,3,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1749) (checked grid5x3x3 block1749_0_0)

theorem solved2405 : Job ⟨5,3,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2405) (checked grid5x3x3 block2405_0_0)

theorem solved1750 : Job ⟨5,3,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1750) (checked grid5x3x3 block1750_0_0)

theorem solved2536 : Job ⟨5,3,3⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2536) (checked grid5x3x3 block2536_0_0)

theorem solved2482 : Job ⟨5,3,3⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2482) (checked grid5x3x3 block2482_0_0)

theorem solved2483 : Job ⟨5,3,3⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2483) (checked grid5x3x3 block2483_0_0)

theorem solved2016 : Job ⟨5,3,3⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan2016) (checked grid5x3x3 block2016_0_0)

theorem done5x3x3 : Done ⟨5,3,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩]) (by decide +kernel)
    (cons_job solved1767
    (cons_job solved2414
    (cons_job solved1768
    (cons_job solved1898
    (cons_job solved2154
    (cons_job solved2415
    (cons_job solved2155
    (cons_job solved1884
    (cons_job solved2186
    (cons_job solved2404
    (cons_job solved2187
    (cons_job solved1899
    (cons_job solved1749
    (cons_job solved2405
    (cons_job solved1750
    (cons_job solved2536
    (cons_job solved2482
    (cons_job solved2483
    (cons_job solved2016
    (nil_jobs _))))))))))))))))))))

theorem solved2372 : Job ⟨5,4,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2372) (checked grid5x4x2 block2372_0_0)

theorem solved1737 : Job ⟨5,4,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1737) (checked grid5x4x2 block1737_0_0)

theorem solved2240 : Job ⟨5,4,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2240) (checked grid5x4x2 block2240_0_0)

theorem solved2156 : Job ⟨5,4,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2156) (checked grid5x4x2 block2156_0_0)

theorem solved2130 : Job ⟨5,4,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2130) (checked grid5x4x2 block2130_0_0)

theorem solved2473 : Job ⟨5,4,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2473) (checked grid5x4x2 block2473_0_0)

theorem solved2092 : Job ⟨5,4,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2092) (checked grid5x4x2 block2092_0_0)

theorem solved2484 : Job ⟨5,4,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2484) (checked grid5x4x2 block2484_0_0)

theorem solved2157 : Job ⟨5,4,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2157) (checked grid5x4x2 block2157_0_0)

theorem solved2134 : Job ⟨5,4,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2134) (checked grid5x4x2 block2134_0_0)

theorem solved2243 : Job ⟨5,4,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2243) (checked grid5x4x2 block2243_0_0)

theorem solved1692 : Job ⟨5,4,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1692) (checked grid5x4x2 block1692_0_0)

theorem solved2359 : Job ⟨5,4,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2359) (checked grid5x4x2 block2359_0_0)

theorem solved2583 : Job ⟨5,4,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2583) (checked grid5x4x2 block2583_0_0)

theorem solved2584 : Job ⟨5,4,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2584) (checked grid5x4x2 block2584_0_0)

theorem solved2485 : Job ⟨5,4,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2485) (checked grid5x4x2 block2485_0_0)

theorem solved2373 : Job ⟨5,4,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2373) (checked grid5x4x2 block2373_0_0)

theorem done5x4x2 : Done ⟨5,4,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,3,1⟩]) (by decide +kernel)
    (cons_job solved2372
    (cons_job solved1737
    (cons_job solved2240
    (cons_job solved2156
    (cons_job solved2130
    (cons_job solved2473
    (cons_job solved2092
    (cons_job solved2484
    (cons_job solved2157
    (cons_job solved2134
    (cons_job solved2243
    (cons_job solved1692
    (cons_job solved2359
    (cons_job solved2583
    (cons_job solved2584
    (cons_job solved2485
    (cons_job solved2373
    (nil_jobs _))))))))))))))))))

theorem solved2084 : Job ⟨5,5,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2084) (checked grid5x5x2 block2084_0_0)

theorem solved0971 : Job ⟨5,5,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0971) (checked grid5x5x2 block0971_0_0)

theorem solved1928 : Job ⟨5,5,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1928) (checked grid5x5x2 block1928_0_0)

theorem solved1483 : Job ⟨5,5,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1483) (checked grid5x5x2 block1483_0_0)

theorem solved1819 : Job ⟨5,5,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1819) (checked grid5x5x2 block1819_0_0)

theorem solved1951 : Job ⟨5,5,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan1951) (checked grid5x5x2 block1951_0_0)

theorem solved1681 : Job ⟨5,5,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan1681) (checked grid5x5x2 block1681_0_0)

theorem solved2347 : Job ⟨5,5,2⟩ ⟨3,5,1⟩ :=
  branch_root (p := plan2347) (checked grid5x5x2 block2347_0_0)

theorem solved1628 : Job ⟨5,5,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1628) (checked grid5x5x2 block1628_0_0)

theorem solved2360 : Job ⟨5,5,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2360) (checked grid5x5x2 block2360_0_0)

theorem solved1721 : Job ⟨5,5,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1721) (checked grid5x5x2 block1721_0_0)

theorem solved1936 : Job ⟨5,5,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1936) (checked grid5x5x2 block1936_0_0)

theorem solved1827 : Job ⟨5,5,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1827) (checked grid5x5x2 block1827_0_0)

theorem solved1435 : Job ⟨5,5,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1435) (checked grid5x5x2 block1435_0_0)

theorem solved1937 : Job ⟨5,5,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan1937) (checked grid5x5x2 block1937_0_0)

theorem solved0928 : Job ⟨5,5,2⟩ ⟨4,4,2⟩ :=
  branch_root (p := plan0928) (checked grid5x5x2 block0928_0_0)

theorem solved2081 : Job ⟨5,5,2⟩ ⟨4,5,1⟩ :=
  branch_root (p := plan2081) (checked grid5x5x2 block2081_0_0)

theorem solved2505 : Job ⟨5,5,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2505) (checked grid5x5x2 block2505_0_0)

theorem solved2531 : Job ⟨5,5,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2531) (checked grid5x5x2 block2531_0_0)

theorem solved2338 : Job ⟨5,5,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2338) (checked grid5x5x2 block2338_0_0)

theorem solved2032 : Job ⟨5,5,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan2032) (checked grid5x5x2 block2032_0_0)

theorem solved2206 : Job ⟨5,5,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2206) (checked grid5x5x2 block2206_0_0)

theorem solved2017 : Job ⟨5,5,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan2017) (checked grid5x5x2 block2017_0_0)

theorem done5x5x2 : Done ⟨5,5,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,4,1⟩]) (by decide +kernel)
    (cons_job solved2084
    (cons_job solved0971
    (cons_job solved1928
    (cons_job solved1483
    (cons_job solved1819
    (cons_job solved1951
    (cons_job solved1681
    (cons_job solved2347
    (cons_job solved1628
    (cons_job solved2360
    (cons_job solved1721
    (cons_job solved1936
    (cons_job solved1827
    (cons_job solved1435
    (cons_job solved1937
    (cons_job solved0928
    (cons_job solved2081
    (cons_job solved2505
    (cons_job solved2531
    (cons_job solved2338
    (cons_job solved2032
    (cons_job solved2206
    (cons_job solved2017
    (nil_jobs _))))))))))))))))))))))))

theorem solved2566 : Job ⟨6,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2566) (checked grid6x2x2 block2566_0_0)

theorem solved2567 : Job ⟨6,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2567) (checked grid6x2x2 block2567_0_0)

theorem solved2571 : Job ⟨6,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2571) (checked grid6x2x2 block2571_0_0)

theorem solved2431 : Job ⟨6,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2431) (checked grid6x2x2 block2431_0_0)

theorem solved2553 : Job ⟨6,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2553) (checked grid6x2x2 block2553_0_0)

theorem solved2554 : Job ⟨6,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2554) (checked grid6x2x2 block2554_0_0)

theorem solved2578 : Job ⟨6,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2578) (checked grid6x2x2 block2578_0_0)

theorem solved2555 : Job ⟨6,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2555) (checked grid6x2x2 block2555_0_0)

theorem solved2556 : Job ⟨6,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2556) (checked grid6x2x2 block2556_0_0)

theorem solved2624 : Job ⟨6,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2624) (checked grid6x2x2 block2624_0_0)

theorem done6x2x2 : Done ⟨6,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨6,1,1⟩]) (by decide +kernel)
    (cons_job solved2566
    (cons_job solved2567
    (cons_job solved2571
    (cons_job solved2431
    (cons_job solved2553
    (cons_job solved2554
    (cons_job solved2578
    (cons_job solved2555
    (cons_job solved2556
    (cons_job solved2624
    (nil_jobs _)))))))))))

theorem solved2361 : Job ⟨6,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2361) (checked grid6x3x2 block2361_0_0)

theorem solved1982 : Job ⟨6,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1982) (checked grid6x3x2 block1982_0_0)

theorem solved2307 : Job ⟨6,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2307) (checked grid6x3x2 block2307_0_0)

theorem solved2465 : Job ⟨6,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2465) (checked grid6x3x2 block2465_0_0)

theorem solved2375 : Job ⟨6,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2375) (checked grid6x3x2 block2375_0_0)

theorem solved1882 : Job ⟨6,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1882) (checked grid6x3x2 block1882_0_0)

theorem solved2417 : Job ⟨6,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2417) (checked grid6x3x2 block2417_0_0)

theorem solved2160 : Job ⟨6,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2160) (checked grid6x3x2 block2160_0_0)

theorem solved2135 : Job ⟨6,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2135) (checked grid6x3x2 block2135_0_0)

theorem solved2406 : Job ⟨6,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2406) (checked grid6x3x2 block2406_0_0)

theorem solved2384 : Job ⟨6,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2384) (checked grid6x3x2 block2384_0_0)

theorem solved2466 : Job ⟨6,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2466) (checked grid6x3x2 block2466_0_0)

theorem solved2313 : Job ⟨6,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2313) (checked grid6x3x2 block2313_0_0)

theorem solved1953 : Job ⟨6,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1953) (checked grid6x3x2 block1953_0_0)

theorem solved2348 : Job ⟨6,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2348) (checked grid6x3x2 block2348_0_0)

theorem solved2594 : Job ⟨6,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2594) (checked grid6x3x2 block2594_0_0)

theorem solved2499 : Job ⟨6,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2499) (checked grid6x3x2 block2499_0_0)

theorem done6x3x2 : Done ⟨6,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,2,1⟩]) (by decide +kernel)
    (cons_job solved2361
    (cons_job solved1982
    (cons_job solved2307
    (cons_job solved2465
    (cons_job solved2375
    (cons_job solved1882
    (cons_job solved2417
    (cons_job solved2160
    (cons_job solved2135
    (cons_job solved2406
    (cons_job solved2384
    (cons_job solved2466
    (cons_job solved2313
    (cons_job solved1953
    (cons_job solved2348
    (cons_job solved2594
    (cons_job solved2499
    (nil_jobs _))))))))))))))))))

theorem solved1001 : Job ⟨6,3,3⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1001) (checked grid6x3x3 block1001_0_0)

theorem solved2189 : Job ⟨6,3,3⟩ ⟨3,1,3⟩ :=
  branch_root (p := plan2189) (checked grid6x3x3 block2189_0_0)

theorem solved1002 : Job ⟨6,3,3⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1002) (checked grid6x3x3 block1002_0_0)

theorem solved1367 : Job ⟨6,3,3⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1367) (branch_split (p := plan1367) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1367) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x3x3 block1367_2_0)
      (branch_split (p := plan1367) (n := 2) (j := 1) (by decide +kernel)
        (checked grid6x3x3 block1367_3_2)
        (checked grid6x3x3 block1367_3_3)))
    (branch_split (p := plan1367) (n := 1) (j := 1) (by decide +kernel)
      (branch_split (p := plan1367) (n := 2) (j := 2) (by decide +kernel)
        (checked grid6x3x3 block1367_3_4)
        (checked grid6x3x3 block1367_3_5))
      (branch_split (p := plan1367) (n := 2) (j := 3) (by decide +kernel)
        (checked grid6x3x3 block1367_3_6)
        (checked grid6x3x3 block1367_3_7))))

theorem solved1954 : Job ⟨6,3,3⟩ ⟨3,2,3⟩ :=
  branch_root (p := plan1954) (checked grid6x3x3 block1954_0_0)

theorem solved2190 : Job ⟨6,3,3⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2190) (checked grid6x3x3 block2190_0_0)

theorem solved1955 : Job ⟨6,3,3⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1955) (checked grid6x3x3 block1955_0_0)

theorem solved1791 : Job ⟨6,3,3⟩ ⟨3,3,3⟩ :=
  branch_root (p := plan1791) (checked grid6x3x3 block1791_0_0)

theorem solved0772 : Job ⟨6,3,3⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0772) (checked grid6x3x3 block0772_0_0)

theorem solved1524 : Job ⟨6,3,3⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1524) (checked grid6x3x3 block1524_0_0)

theorem solved2161 : Job ⟨6,3,3⟩ ⟨4,1,3⟩ :=
  branch_root (p := plan2161) (checked grid6x3x3 block2161_0_0)

theorem solved1525 : Job ⟨6,3,3⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1525) (checked grid6x3x3 block1525_0_0)

theorem solved1368 : Job ⟨6,3,3⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1368) (branch_split (p := plan1368) (n := 0) (j := 0) (by decide +kernel)
    (branch_split (p := plan1368) (n := 1) (j := 0) (by decide +kernel)
      (checked grid6x3x3 block1368_2_0)
      (checked grid6x3x3 block1368_2_1))
    (branch_split (p := plan1368) (n := 1) (j := 1) (by decide +kernel)
      (checked grid6x3x3 block1368_2_2)
      (checked grid6x3x3 block1368_2_3)))

theorem solved1498 : Job ⟨6,3,3⟩ ⟨4,2,3⟩ :=
  branch_root (p := plan1498) (checked grid6x3x3 block1498_0_0)

theorem solved2162 : Job ⟨6,3,3⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2162) (checked grid6x3x3 block2162_0_0)

theorem solved1499 : Job ⟨6,3,3⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1499) (checked grid6x3x3 block1499_0_0)

theorem solved1799 : Job ⟨6,3,3⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1799) (checked grid6x3x3 block1799_0_0)

theorem solved1983 : Job ⟨6,3,3⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1983) (checked grid6x3x3 block1983_0_0)

theorem solved2172 : Job ⟨6,3,3⟩ ⟨5,1,3⟩ :=
  branch_root (p := plan2172) (checked grid6x3x3 block2172_0_0)

theorem solved1984 : Job ⟨6,3,3⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1984) (checked grid6x3x3 block1984_0_0)

theorem solved1369 : Job ⟨6,3,3⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1369) (checked grid6x3x3 block1369_0_0)

theorem solved0983 : Job ⟨6,3,3⟩ ⟨5,2,3⟩ :=
  branch_root (p := plan0983) (checked grid6x3x3 block0983_0_0)

theorem solved2173 : Job ⟨6,3,3⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2173) (checked grid6x3x3 block2173_0_0)

theorem solved0984 : Job ⟨6,3,3⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0984) (checked grid6x3x3 block0984_0_0)

theorem solved2500 : Job ⟨6,3,3⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2500) (checked grid6x3x3 block2500_0_0)

theorem solved2362 : Job ⟨6,3,3⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2362) (checked grid6x3x3 block2362_0_0)

theorem solved2363 : Job ⟨6,3,3⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2363) (checked grid6x3x3 block2363_0_0)

theorem solved1556 : Job ⟨6,3,3⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1556) (checked grid6x3x3 block1556_0_0)

theorem done6x3x3 : Done ⟨6,3,3⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,1,3⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,2,3⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩]) (by decide +kernel)
    (cons_job solved1001
    (cons_job solved2189
    (cons_job solved1002
    (cons_job solved1367
    (cons_job solved1954
    (cons_job solved2190
    (cons_job solved1955
    (cons_job solved1791
    (cons_job solved0772
    (cons_job solved1524
    (cons_job solved2161
    (cons_job solved1525
    (cons_job solved1368
    (cons_job solved1498
    (cons_job solved2162
    (cons_job solved1499
    (cons_job solved1799
    (cons_job solved1983
    (cons_job solved2172
    (cons_job solved1984
    (cons_job solved1369
    (cons_job solved0983
    (cons_job solved2173
    (cons_job solved0984
    (cons_job solved2500
    (cons_job solved2362
    (cons_job solved2363
    (cons_job solved1556
    (nil_jobs _)))))))))))))))))))))))))))))

theorem solved2020 : Job ⟨6,4,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2020) (checked grid6x4x2 block2020_0_0)

theorem solved0972 : Job ⟨6,4,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0972) (checked grid6x4x2 block0972_0_0)

theorem solved1929 : Job ⟨6,4,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1929) (checked grid6x4x2 block1929_0_0)

theorem solved1722 : Job ⟨6,4,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1722) (checked grid6x4x2 block1722_0_0)

theorem solved1932 : Job ⟨6,4,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan1932) (checked grid6x4x2 block1932_0_0)

theorem solved2321 : Job ⟨6,4,2⟩ ⟨3,4,1⟩ :=
  branch_root (p := plan2321) (checked grid6x4x2 block2321_0_0)

theorem solved2029 : Job ⟨6,4,2⟩ ⟨3,4,2⟩ :=
  branch_root (p := plan2029) (checked grid6x4x2 block2029_0_0)

theorem solved1114 : Job ⟨6,4,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1114) (checked grid6x4x2 block1114_0_0)

theorem solved2209 : Job ⟨6,4,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2209) (checked grid6x4x2 block2209_0_0)

theorem solved1484 : Job ⟨6,4,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1484) (checked grid6x4x2 block1484_0_0)

theorem solved1821 : Job ⟨6,4,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1821) (checked grid6x4x2 block1821_0_0)

theorem solved1828 : Job ⟨6,4,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1828) (checked grid6x4x2 block1828_0_0)

theorem solved1438 : Job ⟨6,4,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1438) (checked grid6x4x2 block1438_0_0)

theorem solved2191 : Job ⟨6,4,2⟩ ⟨4,4,1⟩ :=
  branch_root (p := plan2191) (checked grid6x4x2 block2191_0_0)

theorem solved2033 : Job ⟨6,4,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2033) (checked grid6x4x2 block2033_0_0)

theorem solved2340 : Job ⟨6,4,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2340) (checked grid6x4x2 block2340_0_0)

theorem solved1956 : Job ⟨6,4,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1956) (checked grid6x4x2 block1956_0_0)

theorem solved1694 : Job ⟨6,4,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1694) (checked grid6x4x2 block1694_0_0)

theorem solved1938 : Job ⟨6,4,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1938) (checked grid6x4x2 block1938_0_0)

theorem solved0943 : Job ⟨6,4,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0943) (checked grid6x4x2 block0943_0_0)

theorem solved2011 : Job ⟨6,4,2⟩ ⟨5,4,1⟩ :=
  branch_root (p := plan2011) (checked grid6x4x2 block2011_0_0)

theorem solved2532 : Job ⟨6,4,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2532) (checked grid6x4x2 block2532_0_0)

theorem solved2507 : Job ⟨6,4,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2507) (checked grid6x4x2 block2507_0_0)

theorem solved2364 : Job ⟨6,4,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2364) (checked grid6x4x2 block2364_0_0)

theorem solved2085 : Job ⟨6,4,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2085) (checked grid6x4x2 block2085_0_0)

theorem done6x4x2 : Done ⟨6,4,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨4,4,1⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨5,4,1⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,3,1⟩]) (by decide +kernel)
    (cons_job solved2020
    (cons_job solved0972
    (cons_job solved1929
    (cons_job solved1722
    (cons_job solved1932
    (cons_job solved2321
    (cons_job solved2029
    (cons_job solved1114
    (cons_job solved2209
    (cons_job solved1484
    (cons_job solved1821
    (cons_job solved1828
    (cons_job solved1438
    (cons_job solved2191
    (cons_job solved2033
    (cons_job solved2340
    (cons_job solved1956
    (cons_job solved1694
    (cons_job solved1938
    (cons_job solved0943
    (cons_job solved2011
    (cons_job solved2532
    (cons_job solved2507
    (cons_job solved2364
    (cons_job solved2085
    (nil_jobs _))))))))))))))))))))))))))

theorem solved2474 : Job ⟨7,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2474) (checked grid7x2x2 block2474_0_0)

theorem solved2475 : Job ⟨7,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2475) (checked grid7x2x2 block2475_0_0)

theorem solved2517 : Job ⟨7,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2517) (checked grid7x2x2 block2517_0_0)

theorem solved2087 : Job ⟨7,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan2087) (checked grid7x2x2 block2087_0_0)

theorem solved2467 : Job ⟨7,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2467) (checked grid7x2x2 block2467_0_0)

theorem solved2468 : Job ⟨7,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2468) (checked grid7x2x2 block2468_0_0)

theorem solved2366 : Job ⟨7,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2366) (checked grid7x2x2 block2366_0_0)

theorem solved2378 : Job ⟨7,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2378) (checked grid7x2x2 block2378_0_0)

theorem solved2458 : Job ⟨7,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2458) (checked grid7x2x2 block2458_0_0)

theorem solved2459 : Job ⟨7,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2459) (checked grid7x2x2 block2459_0_0)

theorem solved2525 : Job ⟨7,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2525) (checked grid7x2x2 block2525_0_0)

theorem solved2469 : Job ⟨7,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2469) (checked grid7x2x2 block2469_0_0)

theorem solved2470 : Job ⟨7,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2470) (checked grid7x2x2 block2470_0_0)

theorem solved2620 : Job ⟨7,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2620) (checked grid7x2x2 block2620_0_0)

theorem done7x2x2 : Done ⟨7,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨7,1,1⟩]) (by decide +kernel)
    (cons_job solved2474
    (cons_job solved2475
    (cons_job solved2517
    (cons_job solved2087
    (cons_job solved2467
    (cons_job solved2468
    (cons_job solved2366
    (cons_job solved2378
    (cons_job solved2458
    (cons_job solved2459
    (cons_job solved2525
    (cons_job solved2469
    (cons_job solved2470
    (cons_job solved2620
    (nil_jobs _)))))))))))))))

theorem solved2077 : Job ⟨7,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2077) (checked grid7x3x2 block2077_0_0)

theorem solved1501 : Job ⟨7,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1501) (checked grid7x3x2 block1501_0_0)

theorem solved2128 : Job ⟨7,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2128) (checked grid7x3x2 block2128_0_0)

theorem solved2322 : Job ⟨7,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2322) (checked grid7x3x2 block2322_0_0)

theorem solved2270 : Job ⟨7,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2270) (checked grid7x3x2 block2270_0_0)

theorem solved1112 : Job ⟨7,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1112) (checked grid7x3x2 block1112_0_0)

theorem solved2196 : Job ⟨7,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2196) (checked grid7x3x2 block2196_0_0)

theorem solved1723 : Job ⟨7,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1723) (checked grid7x3x2 block1723_0_0)

theorem solved1939 : Job ⟨7,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1939) (checked grid7x3x2 block1939_0_0)

theorem solved2245 : Job ⟨7,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2245) (checked grid7x3x2 block2245_0_0)

theorem solved1784 : Job ⟨7,3,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1784) (checked grid7x3x2 block1784_0_0)

theorem solved1793 : Job ⟨7,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1793) (checked grid7x3x2 block1793_0_0)

theorem solved2257 : Job ⟨7,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2257) (checked grid7x3x2 block2257_0_0)

theorem solved1957 : Job ⟨7,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1957) (checked grid7x3x2 block1957_0_0)

theorem solved1695 : Job ⟨7,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1695) (checked grid7x3x2 block1695_0_0)

theorem solved2175 : Job ⟨7,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan2175) (checked grid7x3x2 block2175_0_0)

theorem solved2275 : Job ⟨7,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2275) (checked grid7x3x2 block2275_0_0)

theorem solved2314 : Job ⟨7,3,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2314) (checked grid7x3x2 block2314_0_0)

theorem solved2136 : Job ⟨7,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2136) (checked grid7x3x2 block2136_0_0)

theorem solved1466 : Job ⟨7,3,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1466) (checked grid7x3x2 block1466_0_0)

theorem solved2068 : Job ⟨7,3,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan2068) (checked grid7x3x2 block2068_0_0)

theorem solved2573 : Job ⟨7,3,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2573) (checked grid7x3x2 block2573_0_0)

theorem solved2386 : Job ⟨7,3,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2386) (checked grid7x3x2 block2386_0_0)

theorem done7x3x2 : Done ⟨7,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,2,1⟩]) (by decide +kernel)
    (cons_job solved2077
    (cons_job solved1501
    (cons_job solved2128
    (cons_job solved2322
    (cons_job solved2270
    (cons_job solved1112
    (cons_job solved2196
    (cons_job solved1723
    (cons_job solved1939
    (cons_job solved2245
    (cons_job solved1784
    (cons_job solved1793
    (cons_job solved2257
    (cons_job solved1957
    (cons_job solved1695
    (cons_job solved2175
    (cons_job solved2275
    (cons_job solved2314
    (cons_job solved2136
    (cons_job solved1466
    (cons_job solved2068
    (cons_job solved2573
    (cons_job solved2386
    (nil_jobs _))))))))))))))))))))))))

theorem solved2341 : Job ⟨8,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2341) (checked grid8x2x2 block2341_0_0)

theorem solved2342 : Job ⟨8,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2342) (checked grid8x2x2 block2342_0_0)

theorem solved2476 : Job ⟨8,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2476) (checked grid8x2x2 block2476_0_0)

theorem solved1621 : Job ⟨8,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1621) (checked grid8x2x2 block1621_0_0)

theorem solved2323 : Job ⟨8,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2323) (checked grid8x2x2 block2323_0_0)

theorem solved2324 : Job ⟨8,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2324) (checked grid8x2x2 block2324_0_0)

theorem solved2265 : Job ⟨8,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2265) (checked grid8x2x2 block2265_0_0)

theorem solved2022 : Job ⟨8,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan2022) (checked grid8x2x2 block2022_0_0)

theorem solved2315 : Job ⟨8,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2315) (checked grid8x2x2 block2315_0_0)

theorem solved2316 : Job ⟨8,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2316) (checked grid8x2x2 block2316_0_0)

theorem solved2012 : Job ⟨8,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan2012) (checked grid8x2x2 block2012_0_0)

theorem solved2272 : Job ⟨8,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan2272) (checked grid8x2x2 block2272_0_0)

theorem solved2317 : Job ⟨8,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2317) (checked grid8x2x2 block2317_0_0)

theorem solved2318 : Job ⟨8,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2318) (checked grid8x2x2 block2318_0_0)

theorem solved2487 : Job ⟨8,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2487) (checked grid8x2x2 block2487_0_0)

theorem solved2325 : Job ⟨8,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan2325) (checked grid8x2x2 block2325_0_0)

theorem solved2326 : Job ⟨8,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2326) (checked grid8x2x2 block2326_0_0)

theorem solved2600 : Job ⟨8,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2600) (checked grid8x2x2 block2600_0_0)

theorem done8x2x2 : Done ⟨8,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨8,1,1⟩]) (by decide +kernel)
    (cons_job solved2341
    (cons_job solved2342
    (cons_job solved2476
    (cons_job solved1621
    (cons_job solved2323
    (cons_job solved2324
    (cons_job solved2265
    (cons_job solved2022
    (cons_job solved2315
    (cons_job solved2316
    (cons_job solved2012
    (cons_job solved2272
    (cons_job solved2317
    (cons_job solved2318
    (cons_job solved2487
    (cons_job solved2325
    (cons_job solved2326
    (cons_job solved2600
    (nil_jobs _)))))))))))))))))))

theorem solved1776 : Job ⟨8,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1776) (checked grid8x3x2 block1776_0_0)

theorem solved0973 : Job ⟨8,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0973) (checked grid8x3x2 block0973_0_0)

theorem solved1930 : Job ⟨8,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1930) (checked grid8x3x2 block1930_0_0)

theorem solved2164 : Job ⟨8,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan2164) (checked grid8x3x2 block2164_0_0)

theorem solved2210 : Job ⟨8,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2210) (checked grid8x3x2 block2210_0_0)

theorem solved0451 : Job ⟨8,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0451) (checked grid8x3x2 block0451_0_0)

theorem solved1862 : Job ⟨8,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1862) (checked grid8x3x2 block1862_0_0)

theorem solved1233 : Job ⟨8,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1233) (checked grid8x3x2 block1233_0_0)

theorem solved1683 : Job ⟨8,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1683) (checked grid8x3x2 block1683_0_0)

theorem solved2049 : Job ⟨8,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan2049) (checked grid8x3x2 block2049_0_0)

theorem solved1615 : Job ⟨8,3,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1615) (checked grid8x3x2 block1615_0_0)

theorem solved1028 : Job ⟨8,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1028) (checked grid8x3x2 block1028_0_0)

theorem solved1989 : Job ⟨8,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1989) (checked grid8x3x2 block1989_0_0)

theorem solved1467 : Job ⟨8,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1467) (checked grid8x3x2 block1467_0_0)

theorem solved1444 : Job ⟨8,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1444) (checked grid8x3x2 block1444_0_0)

theorem solved1970 : Job ⟨8,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1970) (checked grid8x3x2 block1970_0_0)

theorem solved1019 : Job ⟨8,3,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan1019) (checked grid8x3x2 block1019_0_0)

theorem solved1622 : Job ⟨8,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1622) (checked grid8x3x2 block1622_0_0)

theorem solved2055 : Job ⟨8,3,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2055) (checked grid8x3x2 block2055_0_0)

theorem solved1699 : Job ⟨8,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1699) (checked grid8x3x2 block1699_0_0)

theorem solved1208 : Job ⟨8,3,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1208) (checked grid8x3x2 block1208_0_0)

theorem solved1851 : Job ⟨8,3,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1851) (checked grid8x3x2 block1851_0_0)

theorem solved2223 : Job ⟨8,3,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2223) (checked grid8x3x2 block2223_0_0)

theorem solved2141 : Job ⟨8,3,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan2141) (checked grid8x3x2 block2141_0_0)

theorem solved1940 : Job ⟨8,3,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1940) (checked grid8x3x2 block1940_0_0)

theorem solved0953 : Job ⟨8,3,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0953) (checked grid8x3x2 block0953_0_0)

theorem solved1756 : Job ⟨8,3,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1756) (checked grid8x3x2 block1756_0_0)

theorem solved2529 : Job ⟨8,3,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2529) (checked grid8x3x2 block2529_0_0)

theorem solved2230 : Job ⟨8,3,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2230) (checked grid8x3x2 block2230_0_0)

theorem done8x3x2 : Done ⟨8,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,2,1⟩]) (by decide +kernel)
    (cons_job solved1776
    (cons_job solved0973
    (cons_job solved1930
    (cons_job solved2164
    (cons_job solved2210
    (cons_job solved0451
    (cons_job solved1862
    (cons_job solved1233
    (cons_job solved1683
    (cons_job solved2049
    (cons_job solved1615
    (cons_job solved1028
    (cons_job solved1989
    (cons_job solved1467
    (cons_job solved1444
    (cons_job solved1970
    (cons_job solved1019
    (cons_job solved1622
    (cons_job solved2055
    (cons_job solved1699
    (cons_job solved1208
    (cons_job solved1851
    (cons_job solved2223
    (cons_job solved2141
    (cons_job solved1940
    (cons_job solved0953
    (cons_job solved1756
    (cons_job solved2529
    (cons_job solved2230
    (nil_jobs _))))))))))))))))))))))))))))))

theorem solved2176 : Job ⟨9,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan2176) (checked grid9x2x2 block2176_0_0)

theorem solved2177 : Job ⟨9,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan2177) (checked grid9x2x2 block2177_0_0)

theorem solved2407 : Job ⟨9,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2407) (checked grid9x2x2 block2407_0_0)

theorem solved1110 : Job ⟨9,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan1110) (checked grid9x2x2 block1110_0_0)

theorem solved2165 : Job ⟨9,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan2165) (checked grid9x2x2 block2165_0_0)

theorem solved2166 : Job ⟨9,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan2166) (checked grid9x2x2 block2166_0_0)

theorem solved2197 : Job ⟨9,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2197) (checked grid9x2x2 block2197_0_0)

theorem solved1551 : Job ⟨9,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1551) (checked grid9x2x2 block1551_0_0)

theorem solved2142 : Job ⟨9,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan2142) (checked grid9x2x2 block2142_0_0)

theorem solved2143 : Job ⟨9,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan2143) (checked grid9x2x2 block2143_0_0)

theorem solved1866 : Job ⟨9,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1866) (checked grid9x2x2 block1866_0_0)

theorem solved1874 : Job ⟨9,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1874) (checked grid9x2x2 block1874_0_0)

theorem solved2137 : Job ⟨9,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan2137) (checked grid9x2x2 block2137_0_0)

theorem solved2138 : Job ⟨9,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan2138) (checked grid9x2x2 block2138_0_0)

theorem solved1537 : Job ⟨9,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1537) (checked grid9x2x2 block1537_0_0)

theorem solved2212 : Job ⟨9,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan2212) (checked grid9x2x2 block2212_0_0)

theorem solved2144 : Job ⟨9,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan2144) (checked grid9x2x2 block2144_0_0)

theorem solved2145 : Job ⟨9,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan2145) (checked grid9x2x2 block2145_0_0)

theorem solved2418 : Job ⟨9,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2418) (checked grid9x2x2 block2418_0_0)

theorem solved2167 : Job ⟨9,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan2167) (checked grid9x2x2 block2167_0_0)

theorem solved2168 : Job ⟨9,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan2168) (checked grid9x2x2 block2168_0_0)

theorem solved2586 : Job ⟨9,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2586) (checked grid9x2x2 block2586_0_0)

theorem done9x2x2 : Done ⟨9,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨9,1,1⟩]) (by decide +kernel)
    (cons_job solved2176
    (cons_job solved2177
    (cons_job solved2407
    (cons_job solved1110
    (cons_job solved2165
    (cons_job solved2166
    (cons_job solved2197
    (cons_job solved1551
    (cons_job solved2142
    (cons_job solved2143
    (cons_job solved1866
    (cons_job solved1874
    (cons_job solved2137
    (cons_job solved2138
    (cons_job solved1537
    (cons_job solved2212
    (cons_job solved2144
    (cons_job solved2145
    (cons_job solved2418
    (cons_job solved2167
    (cons_job solved2168
    (cons_job solved2586
    (nil_jobs _)))))))))))))))))))))))

theorem solved1322 : Job ⟨9,3,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1322) (checked grid9x3x2 block1322_0_0)

theorem solved0540 : Job ⟨9,3,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan0540) (checked grid9x3x2 block0540_0_0)

theorem solved1675 : Job ⟨9,3,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan1675) (checked grid9x3x2 block1675_0_0)

theorem solved1971 : Job ⟨9,3,2⟩ ⟨3,3,1⟩ :=
  branch_root (p := plan1971) (checked grid9x3x2 block1971_0_0)

theorem solved2070 : Job ⟨9,3,2⟩ ⟨3,3,2⟩ :=
  branch_root (p := plan2070) (checked grid9x3x2 block2070_0_0)

theorem solved0140 : Job ⟨9,3,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0140) (checked grid9x3x2 block0140_0_0)

theorem solved1530 : Job ⟨9,3,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1530) (checked grid9x3x2 block1530_0_0)

theorem solved0727 : Job ⟨9,3,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan0727) (checked grid9x3x2 block0727_0_0)

theorem solved1429 : Job ⟨9,3,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1429) (checked grid9x3x2 block1429_0_0)

theorem solved1829 : Job ⟨9,3,2⟩ ⟨4,3,1⟩ :=
  branch_root (p := plan1829) (checked grid9x3x2 block1829_0_0)

theorem solved1538 : Job ⟨9,3,2⟩ ⟨4,3,2⟩ :=
  branch_root (p := plan1538) (checked grid9x3x2 block1538_0_0)

theorem solved0403 : Job ⟨9,3,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0403) (checked grid9x3x2 block0403_0_0)

theorem solved1599 : Job ⟨9,3,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1599) (checked grid9x3x2 block1599_0_0)

theorem solved0956 : Job ⟨9,3,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan0956) (checked grid9x3x2 block0956_0_0)

theorem solved1193 : Job ⟨9,3,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1193) (checked grid9x3x2 block1193_0_0)

theorem solved1707 : Job ⟨9,3,2⟩ ⟨5,3,1⟩ :=
  branch_root (p := plan1707) (checked grid9x3x2 block1707_0_0)

theorem solved0819 : Job ⟨9,3,2⟩ ⟨5,3,2⟩ :=
  branch_root (p := plan0819) (checked grid9x3x2 block0819_0_0)

theorem solved0827 : Job ⟨9,3,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0827) (checked grid9x3x2 block0827_0_0)

theorem solved1727 : Job ⟨9,3,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1727) (checked grid9x3x2 block1727_0_0)

theorem solved1209 : Job ⟨9,3,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1209) (checked grid9x3x2 block1209_0_0)

theorem solved0934 : Job ⟨9,3,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0934) (checked grid9x3x2 block0934_0_0)

theorem solved1594 : Job ⟨9,3,2⟩ ⟨6,3,1⟩ :=
  branch_root (p := plan1594) (checked grid9x3x2 block1594_0_0)

theorem solved0399 : Job ⟨9,3,2⟩ ⟨6,3,2⟩ :=
  branch_root (p := plan0399) (checked grid9x3x2 block0399_0_0)

theorem solved1552 : Job ⟨9,3,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1552) (checked grid9x3x2 block1552_0_0)

theorem solved1830 : Job ⟨9,3,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1830) (checked grid9x3x2 block1830_0_0)

theorem solved1448 : Job ⟨9,3,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1448) (branch_split (p := plan1448) (n := 0) (j := 0) (by decide +kernel)
    (checked grid9x3x2 block1448_1_0)
    (checked grid9x3x2 block1448_1_1))

theorem solved0706 : Job ⟨9,3,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0706) (checked grid9x3x2 block0706_0_0)

theorem solved1510 : Job ⟨9,3,2⟩ ⟨7,3,1⟩ :=
  branch_root (p := plan1510) (checked grid9x3x2 block1510_0_0)

theorem solved2079 : Job ⟨9,3,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2079) (checked grid9x3x2 block2079_0_0)

theorem solved1960 : Job ⟨9,3,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1960) (checked grid9x3x2 block1960_0_0)

theorem solved1684 : Job ⟨9,3,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1684) (checked grid9x3x2 block1684_0_0)

theorem solved0526 : Job ⟨9,3,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0526) (checked grid9x3x2 block0526_0_0)

theorem solved1318 : Job ⟨9,3,2⟩ ⟨8,3,1⟩ :=
  branch_root (p := plan1318) (checked grid9x3x2 block1318_0_0)

theorem solved2495 : Job ⟨9,3,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2495) (checked grid9x3x2 block2495_0_0)

theorem solved2035 : Job ⟨9,3,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan2035) (checked grid9x3x2 block2035_0_0)

theorem done9x3x2 : Done ⟨9,3,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨7,3,1⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨8,3,1⟩,⟨9,1,1⟩,⟨9,2,1⟩]) (by decide +kernel)
    (cons_job solved1322
    (cons_job solved0540
    (cons_job solved1675
    (cons_job solved1971
    (cons_job solved2070
    (cons_job solved0140
    (cons_job solved1530
    (cons_job solved0727
    (cons_job solved1429
    (cons_job solved1829
    (cons_job solved1538
    (cons_job solved0403
    (cons_job solved1599
    (cons_job solved0956
    (cons_job solved1193
    (cons_job solved1707
    (cons_job solved0819
    (cons_job solved0827
    (cons_job solved1727
    (cons_job solved1209
    (cons_job solved0934
    (cons_job solved1594
    (cons_job solved0399
    (cons_job solved1552
    (cons_job solved1830
    (cons_job solved1448
    (cons_job solved0706
    (cons_job solved1510
    (cons_job solved2079
    (cons_job solved1960
    (cons_job solved1684
    (cons_job solved0526
    (cons_job solved1318
    (cons_job solved2495
    (cons_job solved2035
    (nil_jobs _))))))))))))))))))))))))))))))))))))

theorem solved1990 : Job ⟨10,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1990) (checked grid10x2x2 block1990_0_0)

theorem solved1991 : Job ⟨10,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1991) (checked grid10x2x2 block1991_0_0)

theorem solved2327 : Job ⟨10,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2327) (checked grid10x2x2 block2327_0_0)

theorem solved0611 : Job ⟨10,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0611) (checked grid10x2x2 block0611_0_0)

theorem solved1972 : Job ⟨10,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1972) (checked grid10x2x2 block1972_0_0)

theorem solved1973 : Job ⟨10,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1973) (checked grid10x2x2 block1973_0_0)

theorem solved2063 : Job ⟨10,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan2063) (checked grid10x2x2 block2063_0_0)

theorem solved1016 : Job ⟨10,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan1016) (checked grid10x2x2 block1016_0_0)

theorem solved1961 : Job ⟨10,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1961) (checked grid10x2x2 block1961_0_0)

theorem solved1962 : Job ⟨10,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1962) (checked grid10x2x2 block1962_0_0)

theorem solved1757 : Job ⟨10,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1757) (checked grid10x2x2 block1757_0_0)

theorem solved1330 : Job ⟨10,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan1330) (checked grid10x2x2 block1330_0_0)

theorem solved1942 : Job ⟨10,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1942) (checked grid10x2x2 block1942_0_0)

theorem solved1943 : Job ⟨10,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1943) (checked grid10x2x2 block1943_0_0)

theorem solved1323 : Job ⟨10,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1323) (checked grid10x2x2 block1323_0_0)

theorem solved1777 : Job ⟨10,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1777) (checked grid10x2x2 block1777_0_0)

theorem solved1944 : Job ⟨10,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1944) (checked grid10x2x2 block1944_0_0)

theorem solved1945 : Job ⟨10,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1945) (checked grid10x2x2 block1945_0_0)

theorem solved1006 : Job ⟨10,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan1006) (checked grid10x2x2 block1006_0_0)

theorem solved2072 : Job ⟨10,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan2072) (checked grid10x2x2 block2072_0_0)

theorem solved1963 : Job ⟨10,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1963) (checked grid10x2x2 block1963_0_0)

theorem solved1964 : Job ⟨10,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1964) (checked grid10x2x2 block1964_0_0)

theorem solved2343 : Job ⟨10,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2343) (checked grid10x2x2 block2343_0_0)

theorem solved1974 : Job ⟨10,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1974) (checked grid10x2x2 block1974_0_0)

theorem solved1975 : Job ⟨10,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1975) (checked grid10x2x2 block1975_0_0)

theorem solved2539 : Job ⟨10,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2539) (checked grid10x2x2 block2539_0_0)

theorem done10x2x2 : Done ⟨10,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨10,1,1⟩]) (by decide +kernel)
    (cons_job solved1990
    (cons_job solved1991
    (cons_job solved2327
    (cons_job solved0611
    (cons_job solved1972
    (cons_job solved1973
    (cons_job solved2063
    (cons_job solved1016
    (cons_job solved1961
    (cons_job solved1962
    (cons_job solved1757
    (cons_job solved1330
    (cons_job solved1942
    (cons_job solved1943
    (cons_job solved1323
    (cons_job solved1777
    (cons_job solved1944
    (cons_job solved1945
    (cons_job solved1006
    (cons_job solved2072
    (cons_job solved1963
    (cons_job solved1964
    (cons_job solved2343
    (cons_job solved1974
    (cons_job solved1975
    (cons_job solved2539
    (nil_jobs _)))))))))))))))))))))))))))

theorem solved1740 : Job ⟨11,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1740) (checked grid11x2x2 block1740_0_0)

theorem solved1741 : Job ⟨11,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1741) (checked grid11x2x2 block1741_0_0)

theorem solved2246 : Job ⟨11,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2246) (checked grid11x2x2 block2246_0_0)

theorem solved0292 : Job ⟨11,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0292) (checked grid11x2x2 block0292_0_0)

theorem solved1729 : Job ⟨11,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1729) (checked grid11x2x2 block1729_0_0)

theorem solved1730 : Job ⟨11,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1730) (checked grid11x2x2 block1730_0_0)

theorem solved1992 : Job ⟨11,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1992) (checked grid11x2x2 block1992_0_0)

theorem solved0564 : Job ⟨11,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0564) (checked grid11x2x2 block0564_0_0)

theorem solved1710 : Job ⟨11,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1710) (checked grid11x2x2 block1710_0_0)

theorem solved1711 : Job ⟨11,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1711) (checked grid11x2x2 block1711_0_0)

theorem solved1602 : Job ⟨11,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1602) (checked grid11x2x2 block1602_0_0)

theorem solved0816 : Job ⟨11,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0816) (checked grid11x2x2 block0816_0_0)

theorem solved1701 : Job ⟨11,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1701) (checked grid11x2x2 block1701_0_0)

theorem solved1702 : Job ⟨11,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1702) (checked grid11x2x2 block1702_0_0)

theorem solved1260 : Job ⟨11,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1260) (checked grid11x2x2 block1260_0_0)

theorem solved1269 : Job ⟨11,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan1269) (checked grid11x2x2 block1269_0_0)

theorem solved1686 : Job ⟨11,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1686) (checked grid11x2x2 block1686_0_0)

theorem solved1687 : Job ⟨11,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1687) (checked grid11x2x2 block1687_0_0)

theorem solved0813 : Job ⟨11,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0813) (checked grid11x2x2 block0813_0_0)

theorem solved1610 : Job ⟨11,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1610) (checked grid11x2x2 block1610_0_0)

theorem solved1703 : Job ⟨11,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1703) (checked grid11x2x2 block1703_0_0)

theorem solved1704 : Job ⟨11,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1704) (checked grid11x2x2 block1704_0_0)

theorem solved0559 : Job ⟨11,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0559) (checked grid11x2x2 block0559_0_0)

theorem solved2001 : Job ⟨11,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan2001) (checked grid11x2x2 block2001_0_0)

theorem solved1712 : Job ⟨11,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1712) (checked grid11x2x2 block1712_0_0)

theorem solved1713 : Job ⟨11,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1713) (checked grid11x2x2 block1713_0_0)

theorem solved2258 : Job ⟨11,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan2258) (checked grid11x2x2 block2258_0_0)

theorem solved1731 : Job ⟨11,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan1731) (checked grid11x2x2 block1731_0_0)

theorem solved1732 : Job ⟨11,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1732) (checked grid11x2x2 block1732_0_0)

theorem solved2508 : Job ⟨11,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2508) (checked grid11x2x2 block2508_0_0)

theorem done11x2x2 : Done ⟨11,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨11,1,1⟩]) (by decide +kernel)
    (cons_job solved1740
    (cons_job solved1741
    (cons_job solved2246
    (cons_job solved0292
    (cons_job solved1729
    (cons_job solved1730
    (cons_job solved1992
    (cons_job solved0564
    (cons_job solved1710
    (cons_job solved1711
    (cons_job solved1602
    (cons_job solved0816
    (cons_job solved1701
    (cons_job solved1702
    (cons_job solved1260
    (cons_job solved1269
    (cons_job solved1686
    (cons_job solved1687
    (cons_job solved0813
    (cons_job solved1610
    (cons_job solved1703
    (cons_job solved1704
    (cons_job solved0559
    (cons_job solved2001
    (cons_job solved1712
    (cons_job solved1713
    (cons_job solved2258
    (cons_job solved1731
    (cons_job solved1732
    (cons_job solved2508
    (nil_jobs _)))))))))))))))))))))))))))))))

theorem solved1504 : Job ⟨12,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1504) (checked grid12x2x2 block1504_0_0)

theorem solved1505 : Job ⟨12,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1505) (checked grid12x2x2 block1505_0_0)

theorem solved2146 : Job ⟨12,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2146) (checked grid12x2x2 block2146_0_0)

theorem solved0137 : Job ⟨12,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0137) (checked grid12x2x2 block0137_0_0)

theorem solved1489 : Job ⟨12,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1489) (checked grid12x2x2 block1489_0_0)

theorem solved1490 : Job ⟨12,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1490) (checked grid12x2x2 block1490_0_0)

theorem solved1844 : Job ⟨12,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1844) (checked grid12x2x2 block1844_0_0)

theorem solved0274 : Job ⟨12,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0274) (checked grid12x2x2 block0274_0_0)

theorem solved1475 : Job ⟨12,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1475) (checked grid12x2x2 block1475_0_0)

theorem solved1476 : Job ⟨12,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1476) (checked grid12x2x2 block1476_0_0)

theorem solved1511 : Job ⟨12,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1511) (checked grid12x2x2 block1511_0_0)

theorem solved0448 : Job ⟨12,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0448) (checked grid12x2x2 block0448_0_0)

theorem solved1456 : Job ⟨12,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1456) (checked grid12x2x2 block1456_0_0)

theorem solved1457 : Job ⟨12,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1457) (checked grid12x2x2 block1457_0_0)

theorem solved1099 : Job ⟨12,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan1099) (checked grid12x2x2 block1099_0_0)

theorem solved0761 : Job ⟨12,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0761) (checked grid12x2x2 block0761_0_0)

theorem solved1449 : Job ⟨12,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1449) (checked grid12x2x2 block1449_0_0)

theorem solved1450 : Job ⟨12,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1450) (checked grid12x2x2 block1450_0_0)

theorem solved0756 : Job ⟨12,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0756) (checked grid12x2x2 block0756_0_0)

theorem solved1105 : Job ⟨12,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan1105) (checked grid12x2x2 block1105_0_0)

theorem solved1451 : Job ⟨12,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1451) (checked grid12x2x2 block1451_0_0)

theorem solved1452 : Job ⟨12,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1452) (checked grid12x2x2 block1452_0_0)

theorem solved0444 : Job ⟨12,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0444) (checked grid12x2x2 block0444_0_0)

theorem solved1531 : Job ⟨12,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan1531) (checked grid12x2x2 block1531_0_0)

theorem solved1458 : Job ⟨12,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1458) (checked grid12x2x2 block1458_0_0)

theorem solved1459 : Job ⟨12,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1459) (checked grid12x2x2 block1459_0_0)

theorem solved0269 : Job ⟨12,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0269) (checked grid12x2x2 block0269_0_0)

theorem solved1854 : Job ⟨12,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1854) (checked grid12x2x2 block1854_0_0)

theorem solved1477 : Job ⟨12,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan1477) (checked grid12x2x2 block1477_0_0)

theorem solved1478 : Job ⟨12,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1478) (checked grid12x2x2 block1478_0_0)

theorem solved2169 : Job ⟨12,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan2169) (checked grid12x2x2 block2169_0_0)

theorem solved1491 : Job ⟨12,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan1491) (checked grid12x2x2 block1491_0_0)

theorem solved1492 : Job ⟨12,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1492) (checked grid12x2x2 block1492_0_0)

theorem solved2439 : Job ⟨12,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan2439) (checked grid12x2x2 block2439_0_0)

theorem done12x2x2 : Done ⟨12,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨12,1,1⟩]) (by decide +kernel)
    (cons_job solved1504
    (cons_job solved1505
    (cons_job solved2146
    (cons_job solved0137
    (cons_job solved1489
    (cons_job solved1490
    (cons_job solved1844
    (cons_job solved0274
    (cons_job solved1475
    (cons_job solved1476
    (cons_job solved1511
    (cons_job solved0448
    (cons_job solved1456
    (cons_job solved1457
    (cons_job solved1099
    (cons_job solved0761
    (cons_job solved1449
    (cons_job solved1450
    (cons_job solved0756
    (cons_job solved1105
    (cons_job solved1451
    (cons_job solved1452
    (cons_job solved0444
    (cons_job solved1531
    (cons_job solved1458
    (cons_job solved1459
    (cons_job solved0269
    (cons_job solved1854
    (cons_job solved1477
    (cons_job solved1478
    (cons_job solved2169
    (cons_job solved1491
    (cons_job solved1492
    (cons_job solved2439
    (nil_jobs _)))))))))))))))))))))))))))))))))))

theorem solved1242 : Job ⟨13,2,2⟩ ⟨3,1,2⟩ :=
  branch_root (p := plan1242) (checked grid13x2x2 block1242_0_0)

theorem solved1243 : Job ⟨13,2,2⟩ ⟨3,2,1⟩ :=
  branch_root (p := plan1243) (checked grid13x2x2 block1243_0_0)

theorem solved2050 : Job ⟨13,2,2⟩ ⟨3,2,2⟩ :=
  branch_root (p := plan2050) (checked grid13x2x2 block2050_0_0)

theorem solved0070 : Job ⟨13,2,2⟩ ⟨4,1,1⟩ :=
  branch_root (p := plan0070) (checked grid13x2x2 block0070_0_0)

theorem solved1235 : Job ⟨13,2,2⟩ ⟨4,1,2⟩ :=
  branch_root (p := plan1235) (checked grid13x2x2 block1235_0_0)

theorem solved1236 : Job ⟨13,2,2⟩ ⟨4,2,1⟩ :=
  branch_root (p := plan1236) (checked grid13x2x2 block1236_0_0)

theorem solved1733 : Job ⟨13,2,2⟩ ⟨4,2,2⟩ :=
  branch_root (p := plan1733) (checked grid13x2x2 block1733_0_0)

theorem solved0120 : Job ⟨13,2,2⟩ ⟨5,1,1⟩ :=
  branch_root (p := plan0120) (checked grid13x2x2 block0120_0_0)

theorem solved1222 : Job ⟨13,2,2⟩ ⟨5,1,2⟩ :=
  branch_root (p := plan1222) (checked grid13x2x2 block1222_0_0)

theorem solved1223 : Job ⟨13,2,2⟩ ⟨5,2,1⟩ :=
  branch_root (p := plan1223) (checked grid13x2x2 block1223_0_0)

theorem solved1311 : Job ⟨13,2,2⟩ ⟨5,2,2⟩ :=
  branch_root (p := plan1311) (checked grid13x2x2 block1311_0_0)

theorem solved0177 : Job ⟨13,2,2⟩ ⟨6,1,1⟩ :=
  branch_root (p := plan0177) (checked grid13x2x2 block0177_0_0)

theorem solved1211 : Job ⟨13,2,2⟩ ⟨6,1,2⟩ :=
  branch_root (p := plan1211) (checked grid13x2x2 block1211_0_0)

theorem solved1212 : Job ⟨13,2,2⟩ ⟨6,2,1⟩ :=
  branch_root (p := plan1212) (checked grid13x2x2 block1212_0_0)

theorem solved0986 : Job ⟨13,2,2⟩ ⟨6,2,2⟩ :=
  branch_root (p := plan0986) (checked grid13x2x2 block0986_0_0)

theorem solved0394 : Job ⟨13,2,2⟩ ⟨7,1,1⟩ :=
  branch_root (p := plan0394) (checked grid13x2x2 block0394_0_0)

theorem solved1199 : Job ⟨13,2,2⟩ ⟨7,1,2⟩ :=
  branch_root (p := plan1199) (checked grid13x2x2 block1199_0_0)

theorem solved1200 : Job ⟨13,2,2⟩ ⟨7,2,1⟩ :=
  branch_root (p := plan1200) (checked grid13x2x2 block1200_0_0)

theorem solved0597 : Job ⟨13,2,2⟩ ⟨7,2,2⟩ :=
  branch_root (p := plan0597) (checked grid13x2x2 block0597_0_0)

theorem solved0604 : Job ⟨13,2,2⟩ ⟨8,1,1⟩ :=
  branch_root (p := plan0604) (checked grid13x2x2 block0604_0_0)

theorem solved1196 : Job ⟨13,2,2⟩ ⟨8,1,2⟩ :=
  branch_root (p := plan1196) (checked grid13x2x2 block1196_0_0)

theorem solved1197 : Job ⟨13,2,2⟩ ⟨8,2,1⟩ :=
  branch_root (p := plan1197) (checked grid13x2x2 block1197_0_0)

theorem solved0391 : Job ⟨13,2,2⟩ ⟨8,2,2⟩ :=
  branch_root (p := plan0391) (checked grid13x2x2 block0391_0_0)

theorem solved0994 : Job ⟨13,2,2⟩ ⟨9,1,1⟩ :=
  branch_root (p := plan0994) (checked grid13x2x2 block0994_0_0)

theorem solved1201 : Job ⟨13,2,2⟩ ⟨9,1,2⟩ :=
  branch_root (p := plan1201) (checked grid13x2x2 block1201_0_0)

theorem solved1202 : Job ⟨13,2,2⟩ ⟨9,2,1⟩ :=
  branch_root (p := plan1202) (checked grid13x2x2 block1202_0_0)

theorem solved0174 : Job ⟨13,2,2⟩ ⟨9,2,2⟩ :=
  branch_root (p := plan0174) (checked grid13x2x2 block0174_0_0)

theorem solved1315 : Job ⟨13,2,2⟩ ⟨10,1,1⟩ :=
  branch_root (p := plan1315) (checked grid13x2x2 block1315_0_0)

theorem solved1213 : Job ⟨13,2,2⟩ ⟨10,1,2⟩ :=
  branch_root (p := plan1213) (checked grid13x2x2 block1213_0_0)

theorem solved1214 : Job ⟨13,2,2⟩ ⟨10,2,1⟩ :=
  branch_root (p := plan1214) (checked grid13x2x2 block1214_0_0)

theorem solved0118 : Job ⟨13,2,2⟩ ⟨10,2,2⟩ :=
  branch_root (p := plan0118) (checked grid13x2x2 block0118_0_0)

theorem solved1744 : Job ⟨13,2,2⟩ ⟨11,1,1⟩ :=
  branch_root (p := plan1744) (checked grid13x2x2 block1744_0_0)

theorem solved1224 : Job ⟨13,2,2⟩ ⟨11,1,2⟩ :=
  branch_root (p := plan1224) (checked grid13x2x2 block1224_0_0)

theorem solved1225 : Job ⟨13,2,2⟩ ⟨11,2,1⟩ :=
  branch_root (p := plan1225) (checked grid13x2x2 block1225_0_0)

theorem solved2056 : Job ⟨13,2,2⟩ ⟨12,1,1⟩ :=
  branch_root (p := plan2056) (checked grid13x2x2 block2056_0_0)

theorem solved1237 : Job ⟨13,2,2⟩ ⟨12,1,2⟩ :=
  branch_root (p := plan1237) (checked grid13x2x2 block1237_0_0)

theorem solved1238 : Job ⟨13,2,2⟩ ⟨12,2,1⟩ :=
  branch_root (p := plan1238) (checked grid13x2x2 block1238_0_0)

theorem solved2394 : Job ⟨13,2,2⟩ ⟨13,1,1⟩ :=
  branch_root (p := plan2394) (checked grid13x2x2 block2394_0_0)

theorem done13x2x2 : Done ⟨13,2,2⟩ :=
  complete (vs := [⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨7,1,1⟩,⟨7,1,2⟩,⟨7,2,1⟩,⟨7,2,2⟩,⟨8,1,1⟩,⟨8,1,2⟩,⟨8,2,1⟩,⟨8,2,2⟩,⟨9,1,1⟩,⟨9,1,2⟩,⟨9,2,1⟩,⟨9,2,2⟩,⟨10,1,1⟩,⟨10,1,2⟩,⟨10,2,1⟩,⟨10,2,2⟩,⟨11,1,1⟩,⟨11,1,2⟩,⟨11,2,1⟩,⟨12,1,1⟩,⟨12,1,2⟩,⟨12,2,1⟩,⟨13,1,1⟩]) (by decide +kernel)
    (cons_job solved1242
    (cons_job solved1243
    (cons_job solved2050
    (cons_job solved0070
    (cons_job solved1235
    (cons_job solved1236
    (cons_job solved1733
    (cons_job solved0120
    (cons_job solved1222
    (cons_job solved1223
    (cons_job solved1311
    (cons_job solved0177
    (cons_job solved1211
    (cons_job solved1212
    (cons_job solved0986
    (cons_job solved0394
    (cons_job solved1199
    (cons_job solved1200
    (cons_job solved0597
    (cons_job solved0604
    (cons_job solved1196
    (cons_job solved1197
    (cons_job solved0391
    (cons_job solved0994
    (cons_job solved1201
    (cons_job solved1202
    (cons_job solved0174
    (cons_job solved1315
    (cons_job solved1213
    (cons_job solved1214
    (cons_job solved0118
    (cons_job solved1744
    (cons_job solved1224
    (cons_job solved1225
    (cons_job solved2056
    (cons_job solved1237
    (cons_job solved1238
    (cons_job solved2394
    (nil_jobs _)))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
