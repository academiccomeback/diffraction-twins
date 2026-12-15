import Diffraction.Family.SmallTest

/-! All planar boxes of area at most 36 with both dimensions at least
four, and all remaining two-dimensional factor splits in these boxes. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace Diffraction.Family.Small

private theorem small44_32 : Job 4 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,6,7,9,10,4,5],4,2,[32]⟩] (by decide +kernel)

private theorem small44_33 : Job 4 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,5,7,8,10,11],4,2,[32]⟩] (by decide +kernel)

private theorem small45_32 : Job 4 5 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,8,9,11,12,4,5,6,7],4,2,[40]⟩] (by decide +kernel)

private theorem small45_33 : Job 4 5 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,9,10,12,13],4,2,[40,340]⟩] (by decide +kernel)

private theorem small45_34 : Job 4 5 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,10,11,13,14,7,5,8],4,2,[40]⟩] (by decide +kernel)

private theorem small46_32 : Job 4 6 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,10,11,13,14,4,5,6,7,8,9],4,2,[48,504]⟩] (by decide +kernel)

private theorem small46_33 : Job 4 6 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,8,9,11,12,14,15,6,7],4,2,[48,336,528]⟩] (by decide +kernel)

private theorem small46_34 : Job 4 6 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,6,5,1,2,3,4,9,10,12,13,15,16,7],4,2,[48,336,528]⟩] (by decide +kernel)

private theorem small46_35 : Job 4 6 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,5,8,13,16,7,10,11,14,17],4,2,[24,384]⟩] (by decide +kernel)

private theorem small47_32 : Job 4 7 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,12,13,15,16,4,5,6,7,8,9,10,11],4,2,[56,560]⟩] (by decide +kernel)

private theorem small47_33 : Job 4 7 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,10,11,13,14,16,17,6,7,8,9],4,2,[56,392,338]⟩] (by decide +kernel)

private theorem small47_34 : Job 4 7 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,11,12,14,15,17,18],4,2,[56,392,700,588]⟩] (by decide +kernel)

private theorem small47_35 : Job 4 7 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,6,5,1,7,18,4,19,2,3,9,10,12,13,15,16],4,2,[448,224,476,449]⟩] (by decide +kernel)

private theorem small47_36 : Job 4 7 ⟨3,6,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,5,8,16,19,7,10,13,11,14,17,20],4,2,[168,224,674]⟩] (by decide +kernel)

private theorem small48_32 : Job 4 8 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,14,15,17,18,4,5,6,7,8,9],4,2,[]⟩,
    ⟨[10,11,12,13],4,2,[64,640,928]⟩] (by decide +kernel)

private theorem small48_33 : Job 4 8 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,12,13,15,16,18,19],4,2,[]⟩,
    ⟨[6,7,8,9,10,11],4,2,[64,448,386,898]⟩,
    ⟨[],0,6,[960]⟩] (by decide +kernel)

private theorem small48_34 : Job 4 8 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,10,11,13,14,16,17,19,20],4,2,[]⟩,
    ⟨[8,9],4,2,[64,448,800,672]⟩,
    ⟨[],0,6,[768,770]⟩] (by decide +kernel)

private theorem small48_35 : Job 4 8 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,8,7],4,2,[]⟩,
    ⟨[1,2,3,4,5,6,11,12,14,15,17,18,20,21],4,2,[]⟩,
    ⟨[9],4,2,[64,641,386,129,769,514]⟩,
    ⟨[],0,6,[768,770]⟩] (by decide +kernel)

private theorem small48_36 : Job 4 8 ⟨3,6,1⟩ :=
  checked [
    ⟨[0,6,5,1,7,21,4,22,2,3,12,13,15,16,18,19],4,2,[897,898,960,928]⟩,
    ⟨[9,10],4,2,[385,258,256,128]⟩] (by decide +kernel)

private theorem small48_37 : Job 4 8 ⟨3,7,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,5,8,19,22,7,10,13,16,11,14,17],4,2,[]⟩,
    ⟨[20,23],4,2,[448,416,256]⟩] (by decide +kernel)

private theorem small49_32 : Job 4 9 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,16,17,19,20,4,5,6,7,14,15,8,9],4,2,[]⟩,
    ⟨[10,11,12,13],4,2,[289,504,1008,756]⟩] (by decide +kernel)

private theorem small49_33 : Job 4 9 ⟨3,3,1⟩ :=
  checked [
    ⟨[14,15,17,18,20,21,0,12,2,10,4,8,6,1,13,3,11],4,2,[]⟩,
    ⟨[5,9,7],4,2,[72,1044,504,1154,792]⟩,
    ⟨[],0,6,[936]⟩] (by decide +kernel)

private theorem small49_34 : Job 4 9 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,12,13,15,16,18,19,21,22],4,2,[]⟩,
    ⟨[8,9,10,11],4,2,[72,504,900,756]⟩,
    ⟨[],0,6,[864,1008,866]⟩] (by decide +kernel)

private theorem small49_35 : Job 4 9 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,13,16,22,19,11,23],4,2,[]⟩,
    ⟨[14,20,17],4,2,[720,576,72,900]⟩,
    ⟨[],0,6,[864,216,865]⟩] (by decide +kernel)

private theorem small49_36 : Job 4 9 ⟨3,6,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,11,14,23,20,17,9,24,12],4,2,[]⟩,
    ⟨[21,15,18],4,2,[720,72,216,1010]⟩,
    ⟨[],0,6,[865,360,290]⟩] (by decide +kernel)

private theorem small49_37 : Job 4 9 ⟨3,7,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,9,12,15,24,21,18,7,25,10,22],4,2,[]⟩,
    ⟨[13,19,16],4,2,[577,360,290,468,900]⟩,
    ⟨[],0,6,[721]⟩] (by decide +kernel)

private theorem small49_38 : Job 4 9 ⟨3,8,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,5,8,22,25,7,10,13,16,19,11,14],4,2,[]⟩,
    ⟨[17,20,23,26],4,2,[146,900,722,36,72]⟩] (by decide +kernel)

private theorem small54_32 : Job 5 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,9,10,12,13,6,7,8],4,2,[60,320,300]⟩] (by decide +kernel)

private theorem small54_33 : Job 5 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,9,10,12,13],4,2,[300,160]⟩] (by decide +kernel)

private theorem small54_42 : Job 5 4 ⟨4,2,1⟩ :=
  checked [
    ⟨[0,6,5,1,3,10,2,4,7,8,11,12],4,2,[]⟩] (by decide +kernel)

private theorem small54_43 : Job 5 4 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,6,8,10,12,5,9,13,14],4,2,[220,103]⟩] (by decide +kernel)

private theorem small55_32 : Job 5 5 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,12,13,15,16,6,7,8,9,10,11],4,2,[250,200,375,500]⟩] (by decide +kernel)

private theorem small55_33 : Job 5 5 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,12,13,15,16],4,2,[375,200,50,253]⟩] (by decide +kernel)

private theorem small55_34 : Job 5 5 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,9,12,13,15,16,7,10],4,2,[200,250,375]⟩] (by decide +kernel)

private theorem small55_42 : Job 5 5 ⟨4,2,1⟩ :=
  checked [
    ⟨[0,8,7,1,2,3,10,12,14,4,5,6,9,13],4,2,[]⟩] (by decide +kernel)

private theorem small55_43 : Job 5 5 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,10,11,14,15,8,12,16],4,2,[275,25,200]⟩] (by decide +kernel)

private theorem small55_44 : Job 5 5 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,12,13,16,17,8,18,14,5,6,9,10],4,2,[250,375,500]⟩] (by decide +kernel)

private theorem small56_32 : Job 5 6 ⟨3,2,1⟩ :=
  checked [
    ⟨[15,16,18,19,0,12,3,9,6,2,14,5,11,8,1,13],4,2,[780,751]⟩,
    ⟨[4,10,7],4,2,[90,450,300,750]⟩,
    ⟨[],0,6,[240,540,602]⟩] (by decide +kernel)

private theorem small56_33 : Job 5 6 ⟨3,3,1⟩ :=
  checked [
    ⟨[12,13,15,16,18,19,0,9,3,6,2,11,5,8,1,10],4,2,[751]⟩,
    ⟨[4,7],4,2,[153,450,600,300,601]⟩,
    ⟨[],0,6,[90,660]⟩] (by decide +kernel)

private theorem small56_34 : Job 5 6 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,12,13,15,16,18,19],4,2,[]⟩,
    ⟨[10],4,2,[450,300,390,60,540,90]⟩] (by decide +kernel)

private theorem small56_35 : Job 5 6 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,9,10,15,18,12,13,16,19],4,2,[300,510,450,753]⟩] (by decide +kernel)

private theorem small56_42 : Job 5 6 ⟨4,2,1⟩ :=
  checked [
    ⟨[0,10,9,1,2,3,11,14,15,8,12,16,4,5,6,7],4,2,[]⟩] (by decide +kernel)

private theorem small56_43 : Job 5 6 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,8,7,1,3,5,12,16],4,2,[]⟩,
    ⟨[2,4,6,9,10,13,14,17,18],4,2,[330,302,360,153]⟩] (by decide +kernel)

private theorem small56_44 : Job 5 6 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,6,5,1,2,3,4,8,10,12,14,16,18,20,7],4,2,[]⟩,
    ⟨[11,15,19],4,2,[90,360,302,152,451,660]⟩,
    ⟨[],0,6,[603]⟩] (by decide +kernel)

private theorem small56_45 : Job 5 6 ⟨4,5,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,6,10,16,20,8,12,5,9,13,14],4,2,[]⟩,
    ⟨[17,18,21,22],4,2,[90,510,452,540]⟩,
    ⟨[],0,6,[303,451]⟩] (by decide +kernel)

private theorem small57_32 : Job 5 7 ⟨3,2,1⟩ :=
  checked [
    ⟨[18,19,21,22,0,2,1,15,17,16,3,5,4,12,14,13],4,2,[1052,1085,1053,1050]⟩,
    ⟨[6,8,7,9],4,2,[910,945,875,876,878,1120]⟩,
    ⟨[11,10],4,2,[105,560,525,735]⟩,
    ⟨[],0,6,[353,350,980]⟩] (by decide +kernel)

private theorem small57_33 : Job 5 7 ⟨3,3,1⟩ :=
  checked [
    ⟨[15,16,18,19,21,22,0,12,3,9,6,2,14,5,11,8,1],4,2,[]⟩,
    ⟨[13,4,10],4,2,[876,910,1051,1085,980,878]⟩,
    ⟨[7],4,2,[105,525,175,455,560,945]⟩,
    ⟨[],0,6,[353,1050,630]⟩] (by decide +kernel)

private theorem small57_34 : Job 5 7 ⟨3,4,1⟩ :=
  checked [
    ⟨[12,13,15,16,18,19,21,22,0,9,3,6,2,11,5,8,1],4,2,[]⟩,
    ⟨[10,4,7],4,2,[105,455,350,910,875,805]⟩,
    ⟨[],0,6,[352,525,877,595]⟩] (by decide +kernel)

private theorem small57_35 : Job 5 7 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,12,15,16,18,19,21,22],4,2,[]⟩,
    ⟨[10,13],4,2,[350,105,175,701,805,455]⟩,
    ⟨[],0,6,[70,703]⟩] (by decide +kernel)

private theorem small57_36 : Job 5 7 ⟨3,6,1⟩ :=
  checked [
    ⟨[6,7,9,10,12,13,15,16,18,19,21,22,0,3,2,5],4,2,[]⟩,
    ⟨[1,4],4,2,[700,455,105,350,525]⟩] (by decide +kernel)

private theorem small57_42 : Job 5 7 ⟨4,2,1⟩ :=
  checked [
    ⟨[0,12,11,1,2,3,13,16,17,10,14,18,4,5],4,2,[]⟩,
    ⟨[6,7,8,9],4,2,[]⟩] (by decide +kernel)

private theorem small57_43 : Job 5 7 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,14,18,11,19,15,12],4,2,[]⟩,
    ⟨[20,16],4,2,[105,595,352,176]⟩,
    ⟨[],0,6,[876]⟩] (by decide +kernel)

private theorem small57_44 : Job 5 7 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,12,20,16,9,21,13,17,10],4,2,[]⟩,
    ⟨[22,14,18],4,2,[595,385,105,701,876]⟩,
    ⟨[],0,6,[353,70]⟩] (by decide +kernel)

private theorem small57_45 : Job 5 7 ⟨4,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,10,14,22,18,7,23,11,19,15,8],4,2,[]⟩,
    ⟨[24,12,20],4,2,[]⟩,
    ⟨[16],4,2,[735,420,280,352,527,560]⟩,
    ⟨[],0,6,[178,455,420]⟩] (by decide +kernel)

private theorem small57_46 : Job 5 7 ⟨4,6,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,8,12,16,20,24,5,6,9,10],4,2,[]⟩,
    ⟨[13,14,17,18],4,2,[]⟩,
    ⟨[21,22,25,26],4,2,[245,560,35,455,805]⟩,
    ⟨[],0,6,[876,526,105]⟩] (by decide +kernel)

private theorem small64_32 : Job 6 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,12,11,3,7,15,4,8,1,2,5,6,13,16,9,10],4,2,[96,384,290,456,144]⟩] (by decide +kernel)

private theorem small64_33 : Job 6 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,8,7,3,11,14,4,1,2,5,6,12,15,9],4,2,[312,456,144]⟩] (by decide +kernel)

private theorem small64_42 : Job 6 4 ⟨4,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,9,10,11,13,14,15,6,7,8],4,2,[72,432,168]⟩] (by decide +kernel)

private theorem small64_43 : Job 6 4 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,6,5,2,10,14,3,1,4,7,8,11,12,15,16],4,2,[312,433,336,290,456]⟩] (by decide +kernel)

private theorem small64_52 : Job 6 4 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,6,5,1,3,11,2,4,7,12,8,9,13,14],4,2,[312,240]⟩] (by decide +kernel)

private theorem small64_53 : Job 6 4 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,9,10,14,15,5,6,7,11,12,16,17],4,2,[288,96,216,291,528]⟩] (by decide +kernel)

private theorem small65_32 : Job 6 5 ⟨3,2,1⟩ :=
  checked [
    ⟨[16,17,19,20,0,12,4,8,3,15,7,11,1,13,5,9,2],4,2,[]⟩,
    ⟨[14,6,10],4,2,[120,364,750,363]⟩,
    ⟨[],0,6,[90]⟩] (by decide +kernel)

private theorem small65_33 : Job 6 5 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,4,8,12,15,18,3,7,11],4,2,[]⟩,
    ⟨[1,2,5,6,9,10,13,16,19],4,2,[120,300,450,540,270,600]⟩,
    ⟨[],0,6,[543]⟩] (by decide +kernel)

private theorem small65_34 : Job 6 5 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,8,7,3,14,17,4,11,1,2,5,6,15,18,9,12],4,2,[90,450,750,181]⟩] (by decide +kernel)

private theorem small65_42 : Job 6 5 ⟨4,2,1⟩ :=
  checked [
    ⟨[12,13,14,16,17,18,0,9,3,6,2,11,5,8,1,10],4,2,[750,720,721,723,810]⟩,
    ⟨[4,7],4,2,[90,570,182,120,540]⟩] (by decide +kernel)

private theorem small65_43 : Job 6 5 ⟨4,3,1⟩ :=
  checked [
    ⟨[9,10,11,13,14,15,17,18,19,0,6,3,2,8,5,1],4,2,[]⟩,
    ⟨[7,4],4,2,[270,120,420,181,780,570]⟩,
    ⟨[],0,6,[363,722]⟩] (by decide +kernel)

private theorem small65_44 : Job 6 5 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,6,5,1,2,3,4,14,15,16,18,19,20,10],4,2,[]⟩,
    ⟨[7,8,11,12],4,2,[120,183,363,360,180]⟩,
    ⟨[],0,6,[780,722]⟩] (by decide +kernel)

private theorem small65_52 : Job 6 5 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,8,7,1,2,3,9,13,14,5,4,6,10,11,15,16],4,2,[120,390,570,750]⟩] (by decide +kernel)

private theorem small65_53 : Job 6 5 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,11,12,16,17],4,2,[]⟩,
    ⟨[8,9,13,14,18,19],4,2,[390,120,570,363,300,182]⟩,
    ⟨[],0,6,[750]⟩] (by decide +kernel)

private theorem small65_54 : Job 6 5 ⟨5,4,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,14,15,19,20,9,5,10,6,7,11,12],4,2,[544,724]⟩,
    ⟨[16,17,21,22],4,2,[360,183,363,182,90]⟩,
    ⟨[],0,6,[720,630]⟩] (by decide +kernel)

private theorem small66_32 : Job 6 6 ⟨3,2,1⟩ :=
  checked [
    ⟨[20,21,23,24,0,16,4,12,8,3,19,7,15,11,1,17,5],4,2,[]⟩,
    ⟨[13,9],4,2,[]⟩,
    ⟨[2,18],4,2,[]⟩,
    ⟨[6,14],4,2,[900]⟩,
    ⟨[10],4,2,[144,219,972,792]⟩,
    ⟨[],0,6,[108,436,1116,867,1081]⟩] (by decide +kernel)

private theorem small66_33 : Job 6 6 ⟨3,3,1⟩ :=
  checked [
    ⟨[16,17,19,20,22,23,0,12,4,8,3,15,7,11,1,13,5,9],4,2,[]⟩,
    ⟨[2,14,6],4,2,[868]⟩,
    ⟨[10],4,2,[144,432,220]⟩,
    ⟨[],0,6,[108,436,1081,504,1116]⟩] (by decide +kernel)

private theorem small66_34 : Job 6 6 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,12,11,3,7,15,18,21,4,8],4,2,[]⟩,
    ⟨[1,2,5,6,9,10,13,16,19],4,2,[]⟩,
    ⟨[22],4,2,[144,504,649,433,217,684]⟩,
    ⟨[],0,6,[936,108]⟩] (by decide +kernel)

private theorem small66_35 : Job 6 6 ⟨3,5,1⟩ :=
  checked [
    ⟨[0,8,7,3,11,14,4,17,20,1,2,5,6,9,12,15],4,2,[]⟩,
    ⟨[18,21],4,2,[324,218,216,220,1080]⟩,
    ⟨[],0,6,[504]⟩] (by decide +kernel)

private theorem small66_42 : Job 6 6 ⟨4,2,1⟩ :=
  checked [
    ⟨[15,16,17,19,20,21,0,12,3,9,6,2,14,5,11,8],4,2,[]⟩,
    ⟨[1,13,4,10],4,2,[900,864,865]⟩,
    ⟨[7],4,2,[144,217,252,72]⟩,
    ⟨[],0,6,[360,650]⟩] (by decide +kernel)

private theorem small66_43 : Job 6 6 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,16,20,13],4,2,[]⟩,
    ⟨[21,17,14,22],4,2,[]⟩,
    ⟨[18],4,2,[900,1116,432,540]⟩,
    ⟨[],0,6,[144,108,220,434,1081]⟩] (by decide +kernel)

private theorem small66_44 : Job 6 6 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,21,10,11,22,23,13,17],4,2,[1082,1152,1080,1224]⟩,
    ⟨[14,15,18],4,2,[868,1188,1083]⟩,
    ⟨[19],4,2,[324,144,576,504,651,435]⟩,
    ⟨[],0,6,[108,864,434,540]⟩] (by decide +kernel)

private theorem small66_45 : Job 6 6 ⟨4,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,10,14,22,18,7,23,11,19,15,8],4,2,[]⟩,
    ⟨[24,12,20],4,2,[900,1083,1152,1082,1188,936,866]⟩,
    ⟨[16],4,2,[324,144,720,504,576]⟩,
    ⟨[],0,6,[108]⟩] (by decide +kernel)

private theorem small66_52 : Job 6 6 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,10,9,1,2,3,11,15,16,8],4,2,[]⟩,
    ⟨[4,5,6,7,12,13,17,18],4,2,[468,435,217,1084]⟩] (by decide +kernel)

private theorem small66_53 : Job 6 6 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,13,18,9,19,14,11,21,16],4,2,[]⟩,
    ⟨[10,20,15],4,2,[144,218,288,936,868]⟩,
    ⟨[],0,6,[108,540,1084]⟩] (by decide +kernel)

private theorem small66_54 : Job 6 6 ⟨5,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,11,21,16,7,22,12,17,9,24],4,2,[]⟩,
    ⟨[14,19,8,23],4,2,[576,360,792,1224,1188]⟩,
    ⟨[13,18],4,2,[650,720,972,866,651]⟩,
    ⟨[],0,6,[108,432,220]⟩] (by decide +kernel)

private theorem small66_55 : Job 6 6 ⟨5,5,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,9,14,24,19,5,25,10,20,15,7,27,12],4,2,[1224]⟩,
    ⟨[22,17],4,2,[792,360]⟩,
    ⟨[6,26],4,2,[652,220]⟩,
    ⟨[11,21],4,2,[1084]⟩,
    ⟨[16],4,2,[219,324,720,252]⟩,
    ⟨[],0,6,[867,576,108,436]⟩] (by decide +kernel)

private theorem small74_32 : Job 7 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[0,15,14,4,9,18,5,10,1,2,3,6,7,8,16,19],4,2,[]⟩,
    ⟨[11,12,13],4,2,[112,395,201,448,28,616]⟩,
    ⟨[],0,6,[140]⟩] (by decide +kernel)

private theorem small74_33 : Job 7 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,10,9,4,13,16,5,1,2,3,6,7,8,11,14,17],4,2,[476,28,590]⟩] (by decide +kernel)

private theorem small74_42 : Job 7 4 ⟨4,2,1⟩ :=
  checked [
    ⟨[12,13,14,16,17,18,0,8,4,3,11,7,1,9,5,2],4,2,[]⟩,
    ⟨[10,6],4,2,[140,588,308,504,200,728]⟩,
    ⟨[],0,6,[112,336]⟩] (by decide +kernel)

private theorem small74_43 : Job 7 4 ⟨4,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,12,13,14,16],4,2,[]⟩,
    ⟨[17,18],4,2,[140,308,280,393,448]⟩,
    ⟨[],0,6,[588,336]⟩] (by decide +kernel)

private theorem small74_52 : Job 7 4 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,9,8,2,5,14,3,6,1,4,10,11,12,15,16,17],4,2,[]⟩,
    ⟨[7],4,2,[112,616,394,672]⟩] (by decide +kernel)

private theorem small74_53 : Job 7 4 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,6,5,2,11,16,3,1,4,7,8,9,12,13,14],4,2,[]⟩,
    ⟨[17,18,19],4,2,[200,199,395,644,112,672]⟩,
    ⟨[],0,6,[590]⟩] (by decide +kernel)

private theorem small74_62 : Job 7 4 ⟨6,2,1⟩ :=
  checked [
    ⟨[0,6,5,1,3,12,2,4,7,13,8,14,9,10,15,16],4,2,[420,504]⟩] (by decide +kernel)

private theorem small74_63 : Job 7 4 ⟨6,3,1⟩ :=
  checked [
    ⟨[0,4,3,1,2,8,10,14,16,20,5,6,7,11,17],4,2,[201,336,140,397,728,593]⟩,
    ⟨[12,13,18,19],4,2,[393,280,199]⟩] (by decide +kernel)

private theorem small75_32 : Job 7 5 ⟨3,2,1⟩ :=
  checked [
    ⟨[20,21,23,24,0,15,5,10,4,19,9,14,1,16,6,11,3],4,2,[]⟩,
    ⟨[18,8,13],4,2,[175,740,665]⟩,
    ⟨[2,17,7],4,2,[]⟩,
    ⟨[12],4,2,[595,493,494,140]⟩,
    ⟨[],0,6,[840,105,250,1015]⟩] (by decide +kernel)

private theorem small75_33 : Job 7 5 ⟨3,3,1⟩ :=
  checked [
    ⟨[15,16,18,19,21,22,0,10,5,4,14,9,1,11,6,3],4,2,[]⟩,
    ⟨[13,8,2,12],4,2,[175,420,250]⟩,
    ⟨[7],4,2,[385,494,492,805,985]⟩,
    ⟨[],0,6,[665]⟩] (by decide +kernel)

private theorem small75_34 : Job 7 5 ⟨3,4,1⟩ :=
  checked [
    ⟨[0,10,9,4,13,16,5,19,1,2,3,6,7,8,11,14],4,2,[]⟩,
    ⟨[17,20],4,2,[175,665,493,490,1120]⟩] (by decide +kernel)

private theorem small75_42 : Job 7 5 ⟨4,2,1⟩ :=
  checked [
    ⟨[16,17,18,20,21,22,0,12,4,8,3,15,7,11,1,13,5],4,2,[]⟩,
    ⟨[9,2,14],4,2,[981,1015,1050,982]⟩,
    ⟨[6,10],4,2,[175,350,385,249,910]⟩,
    ⟨[],0,6,[140,420,560,665,840]⟩] (by decide +kernel)

private theorem small75_43 : Job 7 5 ⟨4,3,1⟩ :=
  checked [
    ⟨[12,13,14,16,17,18,20,21,22,0,8,4,3,11,7,1],4,2,[]⟩,
    ⟨[9,5,2,10],4,2,[]⟩,
    ⟨[6],4,2,[175,665,595,495,981]⟩,
    ⟨[],0,6,[140,105,247,805]⟩] (by decide +kernel)

private theorem small75_44 : Job 7 5 ⟨4,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,20,9,10,21,22,12,16],4,2,[1015,1050,980,981,1120,982,985]⟩,
    ⟨[13,14,17,18],4,2,[175,770,525,315,420]⟩,
    ⟨[],0,6,[250,140]⟩] (by decide +kernel)

private theorem small75_52 : Job 7 5 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,17,13,18],4,2,[]⟩,
    ⟨[15,20,14,19],4,2,[140,737,560,495,1050]⟩,
    ⟨[],0,6,[175]⟩] (by decide +kernel)

private theorem small75_53 : Job 7 5 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,14,19,10,20,15,12],4,2,[]⟩,
    ⟨[22,17,11,21],4,2,[]⟩,
    ⟨[16],4,2,[175,250,560,630,1120]⟩,
    ⟨[],0,6,[140,248]⟩] (by decide +kernel)

private theorem small75_54 : Job 7 5 ⟨5,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,11,21,16,7,22,12,17,9,24],4,2,[1155]⟩,
    ⟨[14,19,8,23],4,2,[175,665,495,980,1085,983,1120,420,250]⟩,
    ⟨[13,18],4,2,[140,494,630,280]⟩] (by decide +kernel)

private theorem small75_62 : Job 7 5 ⟨6,2,1⟩ :=
  checked [
    ⟨[0,8,7,1,2,3,12,14,18,5,4,6,9,15],4,2,[665,175,495,420,1155,910,250]⟩,
    ⟨[10,11,16,17],4,2,[350]⟩] (by decide +kernel)

private theorem small75_63 : Job 7 5 ⟨6,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,12,13,18,19,10,16,22],4,2,[420,175,910,665,1155,250]⟩,
    ⟨[8,9,14,15,20,21],4,2,[140,248,350,494,980]⟩,
    ⟨[],0,6,[630]⟩] (by decide +kernel)

private theorem small75_64 : Job 7 5 ⟨6,4,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,10,22,16,5,23,11,17,8,26,14,20,6],4,2,[665,175,495,1155,985,420]⟩,
    ⟨[24,12,18],4,2,[250]⟩,
    ⟨[7,25,13],4,2,[980,984,739,1120]⟩,
    ⟨[19],4,2,[490,595,140,840,738]⟩,
    ⟨[],0,6,[248]⟩] (by decide +kernel)

private theorem small84_32 : Job 8 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[18,19,21,22,0,12,6,5,17,11,1,13,7,4,16,10],4,2,[192,448,704,960]⟩,
    ⟨[2,14,8,3],4,2,[518,262]⟩,
    ⟨[15,9],4,2,[160,672,517,640,773]⟩,
    ⟨[],0,6,[516]⟩] (by decide +kernel)

private theorem small84_33 : Job 8 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,12,11,5,15,18,6,1,2,3,7,8,9,16,19,13],4,2,[]⟩,
    ⟨[4,10],4,2,[160,416,261,448,768]⟩,
    ⟨[],0,6,[672]⟩] (by decide +kernel)

private theorem small84_42 : Job 8 4 ⟨4,2,1⟩ :=
  checked [
    ⟨[15,16,17,19,20,21,0,10,5,4,14,9,1,11,6,3],4,2,[]⟩,
    ⟨[13,8,2,12],4,2,[192,448,262]⟩,
    ⟨[7],4,2,[160,640,514,770,516,800]⟩,
    ⟨[],0,6,[896,928]⟩] (by decide +kernel)

private theorem small84_43 : Job 8 4 ⟨4,3,1⟩ :=
  checked [
    ⟨[10,11,12,14,15,16,18,19,20,0,5,4,9,1,6,3],4,2,[]⟩,
    ⟨[8,2,7],4,2,[514,416,515,608,772]⟩,
    ⟨[],0,6,[160,96]⟩] (by decide +kernel)

private theorem small84_52 : Job 8 4 ⟨5,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,17,13,18],4,2,[]⟩,
    ⟨[15,20,14,19],4,2,[800,128,262,672,518]⟩,
    ⟨[],0,6,[160,516,448]⟩] (by decide +kernel)

private theorem small84_53 : Job 8 4 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,13,18,9,19,14,11,21,16],4,2,[448,192,960,704]⟩,
    ⟨[10,20,15],4,2,[514,160,800,771]⟩,
    ⟨[],0,6,[261,512,672]⟩] (by decide +kernel)

private theorem small84_62 : Job 8 4 ⟨6,2,1⟩ :=
  checked [
    ⟨[0,9,8,2,5,15,3,6,1,4,11,12,13,17,18,19],4,2,[]⟩,
    ⟨[7,10,16],4,2,[192,160,259,576,517]⟩,
    ⟨[],0,6,[864,608]⟩] (by decide +kernel)

private theorem small84_63 : Job 8 4 ⟨6,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,12,18,7,19,13,10,22,16,8],4,2,[262,192,448,704,960,774,518]⟩,
    ⟨[20,14,9,21],4,2,[768,864,771,896,772]⟩,
    ⟨[15],4,2,[384,96,512]⟩] (by decide +kernel)

private theorem small84_72 : Job 8 4 ⟨7,2,1⟩ :=
  checked [
    ⟨[0,6,5,1,3,13,2,4,7,14,8,15,9,16],4,2,[]⟩,
    ⟨[10,11,17,18],4,2,[128,448,416,261,774]⟩] (by decide +kernel)

private theorem small84_73 : Job 8 4 ⟨7,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,11,18,5,19,12,9,23,16,6,20,13],4,2,[192,262,448,774,704,518]⟩,
    ⟨[8,22,15,7],4,2,[160,517,672,261,416]⟩,
    ⟨[21,14],4,2,[128,832,896]⟩] (by decide +kernel)

private theorem small94_32 : Job 9 4 ⟨3,2,1⟩ :=
  checked [
    ⟨[21,22,24,25,0,14,7,6,20,13,1,15,8,5,19,12,2],4,2,[252,576,900,1224]⟩,
    ⟨[16,9,4],4,2,[655,331]⟩,
    ⟨[18,11,3],4,2,[540,864]⟩,
    ⟨[17,10],4,2,[651,330,329,328,432,1116]⟩,
    ⟨[],0,6,[975,792]⟩] (by decide +kernel)

private theorem small94_33 : Job 9 4 ⟨3,3,1⟩ :=
  checked [
    ⟨[0,14,13,6,17,20,7,1,2,3,8,9,10,18,21,15],4,2,[]⟩,
    ⟨[4,5,11,12],4,2,[653,756,684,974,900]⟩,
    ⟨[],0,6,[864,976]⟩] (by decide +kernel)

private theorem small94_42 : Job 9 4 ⟨4,2,1⟩ :=
  checked [
    ⟨[18,19,20,22,23,24,0,12,6,5,17,11,1,13,7,4,16],4,2,[]⟩,
    ⟨[10,2,14],4,2,[252,331,576,900]⟩,
    ⟨[8,3,15],4,2,[1080,1008]⟩,
    ⟨[9],4,2,[216,650,792,324,652]⟩,
    ⟨[],0,6,[540]⟩] (by decide +kernel)

private theorem small94_43 : Job 9 4 ⟨4,3,1⟩ :=
  checked [
    ⟨[12,13,14,16,17,18,20,21,22,0,6,5,11,1,7,4,10],4,2,[331,252,576]⟩,
    ⟨[2,8,3],4,2,[]⟩,
    ⟨[9],4,2,[216,720,329,756,327]⟩] (by decide +kernel)

private theorem small94_52 : Job 9 4 ⟨5,2,1⟩ :=
  checked [
    ⟨[15,16,17,18,20,21,22,23,0,10,5,4,14,9,1,11,6],4,2,[]⟩,
    ⟨[3,13,8],4,2,[331,252]⟩,
    ⟨[2,12,7],4,2,[328,216,651,504]⟩,
    ⟨[],0,6,[972,864,648]⟩] (by decide +kernel)

private theorem small94_53 : Job 9 4 ⟨5,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,15,20,11,21,16],4,2,[]⟩,
    ⟨[13,23,18,12],4,2,[]⟩,
    ⟨[22,17],4,2,[252,720,216,1008,864]⟩,
    ⟨[],0,6,[653,144,972,1224]⟩] (by decide +kernel)

private theorem small94_62 : Job 9 4 ⟨6,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,18,13,19],4,2,[]⟩,
    ⟨[16,22,14,20],4,2,[]⟩,
    ⟨[15,21],4,2,[252,756,329,972,652]⟩,
    ⟨[],0,6,[216,468]⟩] (by decide +kernel)

private theorem small94_63 : Job 9 4 ⟨6,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,14,20,9,21,15,12,24,18],4,2,[576,252,1224,900]⟩,
    ⟨[10,22,16],4,2,[331,979,655]⟩,
    ⟨[11,23,17],4,2,[330,720,653,504,756,684]⟩,
    ⟨[],0,6,[1080]⟩] (by decide +kernel)

private theorem small94_72 : Job 9 4 ⟨7,2,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,7,8,9,16,10,17,14,21,11],4,2,[]⟩,
    ⟨[18,13,20,12],4,2,[864,576,216,654,540,900]⟩,
    ⟨[19],4,2,[684,328,756,1116,652]⟩] (by decide +kernel)

private theorem small94_73 : Job 9 4 ⟨7,3,1⟩ :=
  checked [
    ⟨[0,1,2,3,4,5,6,13,20,7,21,14,11,25,18,8,22],4,2,[331,252,576,900,1224,979,655]⟩,
    ⟨[15,10,24],4,2,[978,1188]⟩,
    ⟨[17,9,23],4,2,[1116,976,540]⟩,
    ⟨[16],4,2,[648,180,432,975]⟩,
    ⟨[],0,6,[504,329]⟩] (by decide +kernel)

private theorem small94_82 : Job 9 4 ⟨8,2,1⟩ :=
  checked [
    ⟨[0,6,5,1,3,14,2,4,7,15,8,16,9,17,10,18],4,2,[]⟩,
    ⟨[11,12,19,20],4,2,[684,649]⟩] (by decide +kernel)

private theorem small94_83 : Job 9 4 ⟨8,3,1⟩ :=
  checked [
    ⟨[1,20,2,0,3,4,12,18,26,10,5,13,21,6,14,22],4,2,[252,576,331,1224,900,655]⟩,
    ⟨[7,8,9,17,25],4,2,[216,654,864,330,540]⟩,
    ⟨[15,16,23,24],4,2,[684,649,648]⟩] (by decide +kernel)

def list36 : List Task := [
  (4,4,⟨3,2,1⟩),(4,4,⟨3,3,1⟩),(4,5,⟨3,2,1⟩),(4,5,⟨3,3,1⟩),
  (4,5,⟨3,4,1⟩),(4,6,⟨3,2,1⟩),(4,6,⟨3,3,1⟩),(4,6,⟨3,4,1⟩),
  (4,6,⟨3,5,1⟩),(4,7,⟨3,2,1⟩),(4,7,⟨3,3,1⟩),(4,7,⟨3,4,1⟩),
  (4,7,⟨3,5,1⟩),(4,7,⟨3,6,1⟩),(4,8,⟨3,2,1⟩),(4,8,⟨3,3,1⟩),
  (4,8,⟨3,4,1⟩),(4,8,⟨3,5,1⟩),(4,8,⟨3,6,1⟩),(4,8,⟨3,7,1⟩),
  (4,9,⟨3,2,1⟩),(4,9,⟨3,3,1⟩),(4,9,⟨3,4,1⟩),(4,9,⟨3,5,1⟩),
  (4,9,⟨3,6,1⟩),(4,9,⟨3,7,1⟩),(4,9,⟨3,8,1⟩),(5,4,⟨3,2,1⟩),
  (5,4,⟨3,3,1⟩),(5,4,⟨4,2,1⟩),(5,4,⟨4,3,1⟩),(5,5,⟨3,2,1⟩),
  (5,5,⟨3,3,1⟩),(5,5,⟨3,4,1⟩),(5,5,⟨4,2,1⟩),(5,5,⟨4,3,1⟩),
  (5,5,⟨4,4,1⟩),(5,6,⟨3,2,1⟩),(5,6,⟨3,3,1⟩),(5,6,⟨3,4,1⟩),
  (5,6,⟨3,5,1⟩),(5,6,⟨4,2,1⟩),(5,6,⟨4,3,1⟩),(5,6,⟨4,4,1⟩),
  (5,6,⟨4,5,1⟩),(5,7,⟨3,2,1⟩),(5,7,⟨3,3,1⟩),(5,7,⟨3,4,1⟩),
  (5,7,⟨3,5,1⟩),(5,7,⟨3,6,1⟩),(5,7,⟨4,2,1⟩),(5,7,⟨4,3,1⟩),
  (5,7,⟨4,4,1⟩),(5,7,⟨4,5,1⟩),(5,7,⟨4,6,1⟩),(6,4,⟨3,2,1⟩),
  (6,4,⟨3,3,1⟩),(6,4,⟨4,2,1⟩),(6,4,⟨4,3,1⟩),(6,4,⟨5,2,1⟩),
  (6,4,⟨5,3,1⟩),(6,5,⟨3,2,1⟩),(6,5,⟨3,3,1⟩),(6,5,⟨3,4,1⟩),
  (6,5,⟨4,2,1⟩),(6,5,⟨4,3,1⟩),(6,5,⟨4,4,1⟩),(6,5,⟨5,2,1⟩),
  (6,5,⟨5,3,1⟩),(6,5,⟨5,4,1⟩),(6,6,⟨3,2,1⟩),(6,6,⟨3,3,1⟩),
  (6,6,⟨3,4,1⟩),(6,6,⟨3,5,1⟩),(6,6,⟨4,2,1⟩),(6,6,⟨4,3,1⟩),
  (6,6,⟨4,4,1⟩),(6,6,⟨4,5,1⟩),(6,6,⟨5,2,1⟩),(6,6,⟨5,3,1⟩),
  (6,6,⟨5,4,1⟩),(6,6,⟨5,5,1⟩),(7,4,⟨3,2,1⟩),(7,4,⟨3,3,1⟩),
  (7,4,⟨4,2,1⟩),(7,4,⟨4,3,1⟩),(7,4,⟨5,2,1⟩),(7,4,⟨5,3,1⟩),
  (7,4,⟨6,2,1⟩),(7,4,⟨6,3,1⟩),(7,5,⟨3,2,1⟩),(7,5,⟨3,3,1⟩),
  (7,5,⟨3,4,1⟩),(7,5,⟨4,2,1⟩),(7,5,⟨4,3,1⟩),(7,5,⟨4,4,1⟩),
  (7,5,⟨5,2,1⟩),(7,5,⟨5,3,1⟩),(7,5,⟨5,4,1⟩),(7,5,⟨6,2,1⟩),
  (7,5,⟨6,3,1⟩),(7,5,⟨6,4,1⟩),(8,4,⟨3,2,1⟩),(8,4,⟨3,3,1⟩),
  (8,4,⟨4,2,1⟩),(8,4,⟨4,3,1⟩),(8,4,⟨5,2,1⟩),(8,4,⟨5,3,1⟩),
  (8,4,⟨6,2,1⟩),(8,4,⟨6,3,1⟩),(8,4,⟨7,2,1⟩),(8,4,⟨7,3,1⟩),
  (9,4,⟨3,2,1⟩),(9,4,⟨3,3,1⟩),(9,4,⟨4,2,1⟩),(9,4,⟨4,3,1⟩),
  (9,4,⟨5,2,1⟩),(9,4,⟨5,3,1⟩),(9,4,⟨6,2,1⟩),(9,4,⟨6,3,1⟩),
  (9,4,⟨7,2,1⟩),(9,4,⟨7,3,1⟩),(9,4,⟨8,2,1⟩),(9,4,⟨8,3,1⟩)]

theorem tasks36 : tasks = list36 := by decide +kernel

theorem verified36 : Verified list36 := by
  unfold list36
  refine cons_task small44_32 ?_
  refine cons_task small44_33 ?_
  refine cons_task small45_32 ?_
  refine cons_task small45_33 ?_
  refine cons_task small45_34 ?_
  refine cons_task small46_32 ?_
  refine cons_task small46_33 ?_
  refine cons_task small46_34 ?_
  refine cons_task small46_35 ?_
  refine cons_task small47_32 ?_
  refine cons_task small47_33 ?_
  refine cons_task small47_34 ?_
  refine cons_task small47_35 ?_
  refine cons_task small47_36 ?_
  refine cons_task small48_32 ?_
  refine cons_task small48_33 ?_
  refine cons_task small48_34 ?_
  refine cons_task small48_35 ?_
  refine cons_task small48_36 ?_
  refine cons_task small48_37 ?_
  refine cons_task small49_32 ?_
  refine cons_task small49_33 ?_
  refine cons_task small49_34 ?_
  refine cons_task small49_35 ?_
  refine cons_task small49_36 ?_
  refine cons_task small49_37 ?_
  refine cons_task small49_38 ?_
  refine cons_task small54_32 ?_
  refine cons_task small54_33 ?_
  refine cons_task small54_42 ?_
  refine cons_task small54_43 ?_
  refine cons_task small55_32 ?_
  refine cons_task small55_33 ?_
  refine cons_task small55_34 ?_
  refine cons_task small55_42 ?_
  refine cons_task small55_43 ?_
  refine cons_task small55_44 ?_
  refine cons_task small56_32 ?_
  refine cons_task small56_33 ?_
  refine cons_task small56_34 ?_
  refine cons_task small56_35 ?_
  refine cons_task small56_42 ?_
  refine cons_task small56_43 ?_
  refine cons_task small56_44 ?_
  refine cons_task small56_45 ?_
  refine cons_task small57_32 ?_
  refine cons_task small57_33 ?_
  refine cons_task small57_34 ?_
  refine cons_task small57_35 ?_
  refine cons_task small57_36 ?_
  refine cons_task small57_42 ?_
  refine cons_task small57_43 ?_
  refine cons_task small57_44 ?_
  refine cons_task small57_45 ?_
  refine cons_task small57_46 ?_
  refine cons_task small64_32 ?_
  refine cons_task small64_33 ?_
  refine cons_task small64_42 ?_
  refine cons_task small64_43 ?_
  refine cons_task small64_52 ?_
  refine cons_task small64_53 ?_
  refine cons_task small65_32 ?_
  refine cons_task small65_33 ?_
  refine cons_task small65_34 ?_
  refine cons_task small65_42 ?_
  refine cons_task small65_43 ?_
  refine cons_task small65_44 ?_
  refine cons_task small65_52 ?_
  refine cons_task small65_53 ?_
  refine cons_task small65_54 ?_
  refine cons_task small66_32 ?_
  refine cons_task small66_33 ?_
  refine cons_task small66_34 ?_
  refine cons_task small66_35 ?_
  refine cons_task small66_42 ?_
  refine cons_task small66_43 ?_
  refine cons_task small66_44 ?_
  refine cons_task small66_45 ?_
  refine cons_task small66_52 ?_
  refine cons_task small66_53 ?_
  refine cons_task small66_54 ?_
  refine cons_task small66_55 ?_
  refine cons_task small74_32 ?_
  refine cons_task small74_33 ?_
  refine cons_task small74_42 ?_
  refine cons_task small74_43 ?_
  refine cons_task small74_52 ?_
  refine cons_task small74_53 ?_
  refine cons_task small74_62 ?_
  refine cons_task small74_63 ?_
  refine cons_task small75_32 ?_
  refine cons_task small75_33 ?_
  refine cons_task small75_34 ?_
  refine cons_task small75_42 ?_
  refine cons_task small75_43 ?_
  refine cons_task small75_44 ?_
  refine cons_task small75_52 ?_
  refine cons_task small75_53 ?_
  refine cons_task small75_54 ?_
  refine cons_task small75_62 ?_
  refine cons_task small75_63 ?_
  refine cons_task small75_64 ?_
  refine cons_task small84_32 ?_
  refine cons_task small84_33 ?_
  refine cons_task small84_42 ?_
  refine cons_task small84_43 ?_
  refine cons_task small84_52 ?_
  refine cons_task small84_53 ?_
  refine cons_task small84_62 ?_
  refine cons_task small84_63 ?_
  refine cons_task small84_72 ?_
  refine cons_task small84_73 ?_
  refine cons_task small94_32 ?_
  refine cons_task small94_33 ?_
  refine cons_task small94_42 ?_
  refine cons_task small94_43 ?_
  refine cons_task small94_52 ?_
  refine cons_task small94_53 ?_
  refine cons_task small94_62 ?_
  refine cons_task small94_63 ?_
  refine cons_task small94_72 ?_
  refine cons_task small94_73 ?_
  refine cons_task small94_82 ?_
  refine cons_task small94_83 ?_
  exact nil_tasks

end Diffraction.Family.Small
