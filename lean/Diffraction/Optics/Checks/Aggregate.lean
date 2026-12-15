import Diffraction.Optics.Sweep
import Diffraction.Optics.Checks.Radius3Part00
import Diffraction.Optics.Checks.Radius3Part01
import Diffraction.Optics.Checks.Radius3Part02
import Diffraction.Optics.Checks.Radius3Part03
import Diffraction.Optics.Checks.Radius3Part04
import Diffraction.Optics.Checks.Radius3Part05
import Diffraction.Optics.Checks.Radius3Part06
import Diffraction.Optics.Checks.Radius3Part07
import Diffraction.Optics.Checks.Radius3Part08
import Diffraction.Optics.Checks.Radius3Part09
import Diffraction.Optics.Checks.Radius3Part10
import Diffraction.Optics.Checks.Radius3Part11
import Diffraction.Optics.Checks.Radius3Part12
import Diffraction.Optics.Checks.Radius3Part13
import Diffraction.Optics.Checks.Radius3Part14
import Diffraction.Optics.Checks.Radius3Part15
import Diffraction.Optics.Checks.Radius3Part16
import Diffraction.Optics.Checks.Radius3Part17
import Diffraction.Optics.Checks.Radius3Part18
import Diffraction.Optics.Checks.Radius3Part19
import Diffraction.Optics.Checks.Radius3Part20
import Diffraction.Optics.Checks.Radius3Part21
import Diffraction.Optics.Checks.Radius3Part22
import Diffraction.Optics.Checks.Radius3Part23
import Diffraction.Optics.Checks.Radius3Part24
import Diffraction.Optics.Checks.Radius3Part25
import Diffraction.Optics.Checks.Radius3Part26
import Diffraction.Optics.Checks.Radius3Part27
import Diffraction.Optics.Checks.Radius3Part28
import Diffraction.Optics.Checks.Radius3Part29
import Diffraction.Optics.Checks.Radius3Part30
import Diffraction.Optics.Checks.Radius3Part31
import Diffraction.Optics.Checks.Radius3Part32
import Diffraction.Optics.Checks.Radius3Part33
import Diffraction.Optics.Checks.Radius4Part00
import Diffraction.Optics.Checks.Radius4Part01
import Diffraction.Optics.Checks.Radius4Part02
import Diffraction.Optics.Checks.Radius4Part03
import Diffraction.Optics.Checks.Radius4Part04
import Diffraction.Optics.Checks.Radius4Part05
import Diffraction.Optics.Checks.Radius4Part06
import Diffraction.Optics.Checks.Radius4Part07

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

def remaining : List ℕ := [1, 2, 5, 82, 85, 97, 146, 149, 150]

def Additional := ∀ j ∈ remaining, Atlas.Covers (Atlas.get j)

private theorem through16 (extra : Additional) : Span 1 17 :=
  (together
    (together
    (together
    (together
    (one (i:=1) (extra 1 (by decide))) (one (i:=2) (extra 2 (by decide)))) (together
    (twinLayer 3 (by decide) (by decide +kernel) (done_ok checked3)) (twinLayer 4 (by decide) (by decide +kernel) (done_ok checked4)))) (together
    (together
    (one (i:=5) (extra 5 (by decide))) (twinLayer 6 (by decide) (by decide +kernel) (done_ok checked6))) (together
    (twinLayer 7 (by decide) (by decide +kernel) (done_ok checked7)) (twinLayer 8 (by decide) (by decide +kernel) (done_ok checked8))))) (together
    (together
    (together
    (twinLayer 9 (by decide) (by decide +kernel) (done_ok checked9)) (twinLayer 10 (by decide) (by decide +kernel) (done_ok checked10))) (together
    (twinLayer 11 (by decide) (by decide +kernel) (done_ok checked11)) (twinLayer 12 (by decide) (by decide +kernel) (done_ok checked12)))) (together
    (together
    (twinLayer 13 (by decide) (by decide +kernel) (done_ok checked13)) (twinLayer 14 (by decide) (by decide +kernel) (done_ok checked14))) (together
    (twinLayer 15 (by decide) (by decide +kernel) (done_ok checked15)) (twinLayer 16 (by decide) (by decide +kernel) (done_ok checked16))))))

private theorem through32 (_extra : Additional) : Span 17 33 :=
  (together
    (together
    (together
    (together
    (twinLayer 17 (by decide) (by decide +kernel) (done_ok checked17)) (twinLayer 18 (by decide) (by decide +kernel) (done_ok checked18))) (together
    (twinLayer 19 (by decide) (by decide +kernel) (done_ok checked19)) (twinLayer 20 (by decide) (by decide +kernel) (done_ok checked20)))) (together
    (together
    (twinLayer 21 (by decide) (by decide +kernel) (done_ok checked21)) (twinLayer 22 (by decide) (by decide +kernel) (done_ok checked22))) (together
    (twinLayer 23 (by decide) (by decide +kernel) (done_ok checked23)) (twinLayer 24 (by decide) (by decide +kernel) (done_ok checked24))))) (together
    (together
    (together
    (twinLayer 25 (by decide) (by decide +kernel) (done_ok checked25)) (twinLayer 26 (by decide) (by decide +kernel) (done_ok checked26))) (together
    (twinLayer 27 (by decide) (by decide +kernel) (done_ok checked27)) (twinLayer 28 (by decide) (by decide +kernel) (done_ok checked28)))) (together
    (together
    (twinLayer 29 (by decide) (by decide +kernel) (done_ok checked29)) (twinLayer 30 (by decide) (by decide +kernel) (done_ok checked30))) (together
    (twinLayer 31 (by decide) (by decide +kernel) (done_ok checked31)) (twinLayer 32 (by decide) (by decide +kernel) (done_ok checked32))))))

private theorem through48 (_extra : Additional) : Span 33 49 :=
  (together
    (together
    (together
    (together
    (twinLayer 33 (by decide) (by decide +kernel) (done_ok checked33)) (twinLayer 34 (by decide) (by decide +kernel) (done_ok checked34))) (together
    (twinLayer 35 (by decide) (by decide +kernel) (done_ok checked35)) (twinLayer 36 (by decide) (by decide +kernel) (done_ok checked36)))) (together
    (together
    (twinLayer 37 (by decide) (by decide +kernel) (done_ok checked37)) (twinLayer 38 (by decide) (by decide +kernel) (done_ok checked38))) (together
    (twinLayer 39 (by decide) (by decide +kernel) (done_ok checked39)) (twinLayer 40 (by decide) (by decide +kernel) (done_ok checked40))))) (together
    (together
    (together
    (twinLayer 41 (by decide) (by decide +kernel) (done_ok checked41)) (twinLayer 42 (by decide) (by decide +kernel) (done_ok checked42))) (together
    (twinLayer 43 (by decide) (by decide +kernel) (done_ok checked43)) (twinLayer 44 (by decide) (by decide +kernel) (done_ok checked44)))) (together
    (together
    (twinLayer 45 (by decide) (by decide +kernel) (done_ok checked45)) (twinLayer 46 (by decide) (by decide +kernel) (done_ok checked46))) (together
    (twinLayer 47 (by decide) (by decide +kernel) (done_ok checked47)) (twinLayer 48 (by decide) (by decide +kernel) (done_ok checked48))))))

private theorem through64 (_extra : Additional) : Span 49 65 :=
  (together
    (together
    (together
    (together
    (twinLayer 49 (by decide) (by decide +kernel) (done_ok checked49)) (twinLayer 50 (by decide) (by decide +kernel) (done_ok checked50))) (together
    (twinLayer 51 (by decide) (by decide +kernel) (done_ok checked51)) (twinLayer 52 (by decide) (by decide +kernel) (done_ok checked52)))) (together
    (together
    (twinLayer 53 (by decide) (by decide +kernel) (done_ok checked53)) (twinLayer 54 (by decide) (by decide +kernel) (done_ok checked54))) (together
    (twinLayer 55 (by decide) (by decide +kernel) (done_ok checked55)) (twinLayer 56 (by decide) (by decide +kernel) (done_ok checked56))))) (together
    (together
    (together
    (twinLayer 57 (by decide) (by decide +kernel) (done_ok checked57)) (twinLayer 58 (by decide) (by decide +kernel) (done_ok checked58))) (together
    (twinLayer 59 (by decide) (by decide +kernel) (done_ok checked59)) (twinLayer 60 (by decide) (by decide +kernel) (done_ok checked60)))) (together
    (together
    (twinLayer 61 (by decide) (by decide +kernel) (done_ok checked61)) (twinLayer 62 (by decide) (by decide +kernel) (done_ok checked62))) (together
    (twinLayer 63 (by decide) (by decide +kernel) (done_ok checked63)) (twinLayer 64 (by decide) (by decide +kernel) (done_ok checked64))))))

private theorem through80 (_extra : Additional) : Span 65 81 :=
  (together
    (together
    (together
    (together
    (twinLayer 65 (by decide) (by decide +kernel) (done_ok checked65)) (twinLayer 66 (by decide) (by decide +kernel) (done_ok checked66))) (together
    (twinLayer 67 (by decide) (by decide +kernel) (done_ok checked67)) (twinLayer 68 (by decide) (by decide +kernel) (done_ok checked68)))) (together
    (together
    (twinLayer 69 (by decide) (by decide +kernel) (done_ok checked69)) (twinLayer 70 (by decide) (by decide +kernel) (done_ok checked70))) (together
    (twinLayer 71 (by decide) (by decide +kernel) (done_ok checked71)) (twinLayer 72 (by decide) (by decide +kernel) (done_ok checked72))))) (together
    (together
    (together
    (twinLayer 73 (by decide) (by decide +kernel) (done_ok checked73)) (twinLayer 74 (by decide) (by decide +kernel) (done_ok checked74))) (together
    (twinLayer 75 (by decide) (by decide +kernel) (done_ok checked75)) (twinLayer 76 (by decide) (by decide +kernel) (done_ok checked76)))) (together
    (together
    (twinLayer 77 (by decide) (by decide +kernel) (done_ok checked77)) (twinLayer 78 (by decide) (by decide +kernel) (done_ok checked78))) (together
    (twinLayer 79 (by decide) (by decide +kernel) (done_ok checked79)) (twinLayer 80 (by decide) (by decide +kernel) (done_ok checked80))))))

private theorem through96 (extra : Additional) : Span 81 97 :=
  (together
    (together
    (together
    (together
    (twinLayer 81 (by decide) (by decide +kernel) (done_ok checked81)) (one (i:=82) (extra 82 (by decide)))) (together
    (twinLayer 83 (by decide) (by decide +kernel) (done_ok checked83)) (twinLayer 84 (by decide) (by decide +kernel) (done_ok checked84)))) (together
    (together
    (one (i:=85) (extra 85 (by decide))) (twinLayer 86 (by decide) (by decide +kernel) (done_ok checked86))) (together
    (twinLayer 87 (by decide) (by decide +kernel) (done_ok checked87)) (twinLayer 88 (by decide) (by decide +kernel) (done_ok checked88))))) (together
    (together
    (together
    (twinLayer 89 (by decide) (by decide +kernel) (done_ok checked89)) (twinLayer 90 (by decide) (by decide +kernel) (done_ok checked90))) (together
    (twinLayer 91 (by decide) (by decide +kernel) (done_ok checked91)) (twinLayer 92 (by decide) (by decide +kernel) (done_ok checked92)))) (together
    (together
    (twinLayer 93 (by decide) (by decide +kernel) (done_ok checked93)) (twinLayer 94 (by decide) (by decide +kernel) (done_ok checked94))) (together
    (twinLayer 95 (by decide) (by decide +kernel) (done_ok checked95)) (twinLayer 96 (by decide) (by decide +kernel) (done_ok checked96))))))

private theorem through112 (extra : Additional) : Span 97 113 :=
  (together
    (together
    (together
    (together
    (one (i:=97) (extra 97 (by decide))) (twinLayer 98 (by decide) (by decide +kernel) (done_ok checked98))) (together
    (twinLayer 99 (by decide) (by decide +kernel) (done_ok checked99)) (twinLayer 100 (by decide) (by decide +kernel) (done_ok checked100)))) (together
    (together
    (twinLayer 101 (by decide) (by decide +kernel) (done_ok checked101)) (twinLayer 102 (by decide) (by decide +kernel) (done_ok checked102))) (together
    (twinLayer 103 (by decide) (by decide +kernel) (done_ok checked103)) (twinLayer 104 (by decide) (by decide +kernel) (done_ok checked104))))) (together
    (together
    (together
    (twinLayer 105 (by decide) (by decide +kernel) (done_ok checked105)) (twinLayer 106 (by decide) (by decide +kernel) (done_ok checked106))) (together
    (twinLayer 107 (by decide) (by decide +kernel) (done_ok checked107)) (twinLayer 108 (by decide) (by decide +kernel) (done_ok checked108)))) (together
    (together
    (twinLayer 109 (by decide) (by decide +kernel) (done_ok checked109)) (twinLayer 110 (by decide) (by decide +kernel) (done_ok checked110))) (together
    (twinLayer 111 (by decide) (by decide +kernel) (done_ok checked111)) (twinLayer 112 (by decide) (by decide +kernel) (done_ok checked112))))))

private theorem through128 (_extra : Additional) : Span 113 129 :=
  (together
    (together
    (together
    (together
    (twinLayer 113 (by decide) (by decide +kernel) (done_ok checked113)) (twinLayer 114 (by decide) (by decide +kernel) (done_ok checked114))) (together
    (twinLayer 115 (by decide) (by decide +kernel) (done_ok checked115)) (twinLayer 116 (by decide) (by decide +kernel) (done_ok checked116)))) (together
    (together
    (twinLayer 117 (by decide) (by decide +kernel) (done_ok checked117)) (twinLayer 118 (by decide) (by decide +kernel) (done_ok checked118))) (together
    (twinLayer 119 (by decide) (by decide +kernel) (done_ok checked119)) (twinLayer 120 (by decide) (by decide +kernel) (done_ok checked120))))) (together
    (together
    (together
    (twinLayer 121 (by decide) (by decide +kernel) (done_ok checked121)) (twinLayer 122 (by decide) (by decide +kernel) (done_ok checked122))) (together
    (twinLayer 123 (by decide) (by decide +kernel) (done_ok checked123)) (twinLayer 124 (by decide) (by decide +kernel) (done_ok checked124)))) (together
    (together
    (twinLayer 125 (by decide) (by decide +kernel) (done_ok checked125)) (twinLayer 126 (by decide) (by decide +kernel) (done_ok checked126))) (together
    (twinLayer 127 (by decide) (by decide +kernel) (done_ok checked127)) (twinLayer 128 (by decide) (by decide +kernel) (done_ok checked128))))))

private theorem through144 (_extra : Additional) : Span 129 145 :=
  (together
    (together
    (together
    (together
    (twinLayer 129 (by decide) (by decide +kernel) (done_ok checked129)) (twinLayer 130 (by decide) (by decide +kernel) (done_ok checked130))) (together
    (twinLayer 131 (by decide) (by decide +kernel) (done_ok checked131)) (twinLayer 132 (by decide) (by decide +kernel) (done_ok checked132)))) (together
    (together
    (twinLayer 133 (by decide) (by decide +kernel) (done_ok checked133)) (twinLayer 134 (by decide) (by decide +kernel) (done_ok checked134))) (together
    (twinLayer 135 (by decide) (by decide +kernel) (done_ok checked135)) (twinLayer 136 (by decide) (by decide +kernel) (done_ok checked136))))) (together
    (together
    (together
    (twinLayer 137 (by decide) (by decide +kernel) (done_ok checked137)) (twinLayer 138 (by decide) (by decide +kernel) (done_ok checked138))) (together
    (twinLayer 139 (by decide) (by decide +kernel) (done_ok checked139)) (twinLayer 140 (by decide) (by decide +kernel) (done_ok checked140)))) (together
    (together
    (twinLayer 141 (by decide) (by decide +kernel) (done_ok checked141)) (twinLayer 142 (by decide) (by decide +kernel) (done_ok checked142))) (together
    (twinLayer 143 (by decide) (by decide +kernel) (done_ok checked143)) (twinLayer 144 (by decide) (by decide +kernel) (done_ok checked144))))))

private theorem through160 (extra : Additional) : Span 145 161 :=
  (together
    (together
    (together
    (together
    (twinLayer 145 (by decide) (by decide +kernel) (done_ok checked145)) (one (i:=146) (extra 146 (by decide)))) (together
    (twinLayer 147 (by decide) (by decide +kernel) (done_ok checked147)) (twinLayer 148 (by decide) (by decide +kernel) (done_ok checked148)))) (together
    (together
    (one (i:=149) (extra 149 (by decide))) (one (i:=150) (extra 150 (by decide)))) (together
    (twinLayer 151 (by decide) (by decide +kernel) (done_ok checked151)) (twinLayer 152 (by decide) (by decide +kernel) (done_ok checked152))))) (together
    (together
    (together
    (twinLayer 153 (by decide) (by decide +kernel) (done_ok checked153)) (twinLayer 154 (by decide) (by decide +kernel) (done_ok checked154))) (together
    (twinLayer 155 (by decide) (by decide +kernel) (done_ok checked155)) (twinLayer 156 (by decide) (by decide +kernel) (done_ok checked156)))) (together
    (together
    (twinLayer 157 (by decide) (by decide +kernel) (done_ok checked157)) (twinLayer 158 (by decide) (by decide +kernel) (done_ok checked158))) (together
    (twinLayer 159 (by decide) (by decide +kernel) (done_ok checked159)) (twinLayer 160 (by decide) (by decide +kernel) (done_ok checked160))))))

private theorem through176 (_extra : Additional) : Span 161 177 :=
  (together
    (together
    (together
    (together
    (twinLayer 161 (by decide) (by decide +kernel) (done_ok checked161)) (twinLayer 162 (by decide) (by decide +kernel) (done_ok checked162))) (together
    (twinLayer 163 (by decide) (by decide +kernel) (done_ok checked163)) (twinLayer 164 (by decide) (by decide +kernel) (done_ok checked164)))) (together
    (together
    (twinLayer 165 (by decide) (by decide +kernel) (done_ok checked165)) (twinLayer 166 (by decide) (by decide +kernel) (done_ok checked166))) (together
    (twinLayer 167 (by decide) (by decide +kernel) (done_ok checked167)) (twinLayer 168 (by decide) (by decide +kernel) (done_ok checked168))))) (together
    (together
    (together
    (twinLayer 169 (by decide) (by decide +kernel) (done_ok checked169)) (twinLayer 170 (by decide) (by decide +kernel) (done_ok checked170))) (together
    (twinLayer 171 (by decide) (by decide +kernel) (done_ok checked171)) (twinLayer 172 (by decide) (by decide +kernel) (done_ok checked172)))) (together
    (together
    (twinLayer 173 (by decide) (by decide +kernel) (done_ok checked173)) (twinLayer 174 (by decide) (by decide +kernel) (done_ok checked174))) (together
    (twinLayer 175 (by decide) (by decide +kernel) (done_ok checked175)) (twinLayer 176 (by decide) (by decide +kernel) (done_ok checked176))))))

private theorem through192 (_extra : Additional) : Span 177 193 :=
  (together
    (together
    (together
    (together
    (twinLayer 177 (by decide) (by decide +kernel) (done_ok checked177)) (twinLayer 178 (by decide) (by decide +kernel) (done_ok checked178))) (together
    (twinLayer 179 (by decide) (by decide +kernel) (done_ok checked179)) (twinLayer 180 (by decide) (by decide +kernel) (done_ok checked180)))) (together
    (together
    (twinLayer 181 (by decide) (by decide +kernel) (done_ok checked181)) (twinLayer 182 (by decide) (by decide +kernel) (done_ok checked182))) (together
    (twinLayer 183 (by decide) (by decide +kernel) (done_ok checked183)) (twinLayer 184 (by decide) (by decide +kernel) (done_ok checked184))))) (together
    (together
    (together
    (twinLayer 185 (by decide) (by decide +kernel) (done_ok checked185)) (twinLayer 186 (by decide) (by decide +kernel) (done_ok checked186))) (together
    (twinLayer 187 (by decide) (by decide +kernel) (done_ok checked187)) (twinLayer 188 (by decide) (by decide +kernel) (done_ok checked188)))) (together
    (together
    (twinLayer 189 (by decide) (by decide +kernel) (done_ok checked189)) (twinLayer 190 (by decide) (by decide +kernel) (done_ok checked190))) (together
    (twinLayer 191 (by decide) (by decide +kernel) (done_ok checked191)) (twinLayer 192 (by decide) (by decide +kernel) (done_ok checked192))))))

private theorem through208 (_extra : Additional) : Span 193 209 :=
  (together
    (together
    (together
    (together
    (twinLayer 193 (by decide) (by decide +kernel) (done_ok checked193)) (twinLayer 194 (by decide) (by decide +kernel) (done_ok checked194))) (together
    (twinLayer 195 (by decide) (by decide +kernel) (done_ok checked195)) (twinLayer 196 (by decide) (by decide +kernel) (done_ok checked196)))) (together
    (together
    (twinLayer 197 (by decide) (by decide +kernel) (done_ok checked197)) (twinLayer 198 (by decide) (by decide +kernel) (done_ok checked198))) (together
    (twinLayer 199 (by decide) (by decide +kernel) (done_ok checked199)) (twinLayer 200 (by decide) (by decide +kernel) (done_ok checked200))))) (together
    (together
    (together
    (twinLayer 201 (by decide) (by decide +kernel) (done_ok checked201)) (twinLayer 202 (by decide) (by decide +kernel) (done_ok checked202))) (together
    (twinLayer 203 (by decide) (by decide +kernel) (done_ok checked203)) (twinLayer 204 (by decide) (by decide +kernel) (done_ok checked204)))) (together
    (together
    (twinLayer 205 (by decide) (by decide +kernel) (done_ok checked205)) (twinLayer 206 (by decide) (by decide +kernel) (done_ok checked206))) (together
    (twinLayer 207 (by decide) (by decide +kernel) (done_ok checked207)) (twinLayer 208 (by decide) (by decide +kernel) (done_ok checked208))))))

private theorem through224 (_extra : Additional) : Span 209 225 :=
  (together
    (together
    (together
    (together
    (twinLayer 209 (by decide) (by decide +kernel) (done_ok checked209)) (twinLayer 210 (by decide) (by decide +kernel) (done_ok checked210))) (together
    (twinLayer 211 (by decide) (by decide +kernel) (done_ok checked211)) (twinLayer 212 (by decide) (by decide +kernel) (done_ok checked212)))) (together
    (together
    (twinLayer 213 (by decide) (by decide +kernel) (done_ok checked213)) (twinLayer 214 (by decide) (by decide +kernel) (done_ok checked214))) (together
    (twinLayer 215 (by decide) (by decide +kernel) (done_ok checked215)) (twinLayer 216 (by decide) (by decide +kernel) (done_ok checked216))))) (together
    (together
    (together
    (twinLayer 217 (by decide) (by decide +kernel) (done_ok checked217)) (twinLayer 218 (by decide) (by decide +kernel) (done_ok checked218))) (together
    (twinLayer 219 (by decide) (by decide +kernel) (done_ok checked219)) (twinLayer 220 (by decide) (by decide +kernel) (done_ok checked220)))) (together
    (together
    (twinLayer 221 (by decide) (by decide +kernel) (done_ok checked221)) (twinLayer 222 (by decide) (by decide +kernel) (done_ok checked222))) (together
    (twinLayer 223 (by decide) (by decide +kernel) (done_ok checked223)) (twinLayer 224 (by decide) (by decide +kernel) (done_ok checked224))))))

private theorem through240 (_extra : Additional) : Span 225 241 :=
  (together
    (together
    (together
    (together
    (twinLayer 225 (by decide) (by decide +kernel) (done_ok checked225)) (twinLayer 226 (by decide) (by decide +kernel) (done_ok checked226))) (together
    (twinLayer 227 (by decide) (by decide +kernel) (done_ok checked227)) (twinLayer 228 (by decide) (by decide +kernel) (done_ok checked228)))) (together
    (together
    (twinLayer 229 (by decide) (by decide +kernel) (done_ok checked229)) (twinLayer 230 (by decide) (by decide +kernel) (done_ok checked230))) (together
    (twinLayer 231 (by decide) (by decide +kernel) (done_ok checked231)) (twinLayer 232 (by decide) (by decide +kernel) (done_ok checked232))))) (together
    (together
    (together
    (twinLayer 233 (by decide) (by decide +kernel) (done_ok checked233)) (twinLayer 234 (by decide) (by decide +kernel) (done_ok checked234))) (together
    (twinLayer 235 (by decide) (by decide +kernel) (done_ok checked235)) (twinLayer 236 (by decide) (by decide +kernel) (done_ok checked236)))) (together
    (together
    (twinLayer 237 (by decide) (by decide +kernel) (done_ok checked237)) (twinLayer 238 (by decide) (by decide +kernel) (done_ok checked238))) (together
    (twinLayer 239 (by decide) (by decide +kernel) (done_ok checked239)) (twinLayer 240 (by decide) (by decide +kernel) (done_ok checked240))))))

private theorem through256 (_extra : Additional) : Span 241 257 :=
  (together
    (together
    (together
    (together
    (twinLayer 241 (by decide) (by decide +kernel) (done_ok checked241)) (twinLayer 242 (by decide) (by decide +kernel) (done_ok checked242))) (together
    (twinLayer 243 (by decide) (by decide +kernel) (done_ok checked243)) (twinLayer 244 (by decide) (by decide +kernel) (done_ok checked244)))) (together
    (together
    (twinLayer 245 (by decide) (by decide +kernel) (done_ok checked245)) (twinLayer 246 (by decide) (by decide +kernel) (done_ok checked246))) (together
    (twinLayer 247 (by decide) (by decide +kernel) (done_ok checked247)) (twinLayer 248 (by decide) (by decide +kernel) (done_ok checked248))))) (together
    (together
    (together
    (twinLayer 249 (by decide) (by decide +kernel) (done_ok checked249)) (twinLayer 250 (by decide) (by decide +kernel) (done_ok checked250))) (together
    (twinLayer 251 (by decide) (by decide +kernel) (done_ok checked251)) (twinLayer 252 (by decide) (by decide +kernel) (done_ok checked252)))) (together
    (together
    (twinLayer 253 (by decide) (by decide +kernel) (done_ok checked253)) (twinLayer 254 (by decide) (by decide +kernel) (done_ok checked254))) (together
    (twinLayer 255 (by decide) (by decide +kernel) (done_ok checked255)) (twinLayer 256 (by decide) (by decide +kernel) (done_ok checked256))))))

private theorem through262 (_extra : Additional) : Span 257 263 :=
  (together
    (together
    (twinLayer 257 (by decide) (by decide +kernel) (done_ok checked257)) (together
    (twinLayer 258 (by decide) (by decide +kernel) (done_ok checked258)) (twinLayer 259 (by decide) (by decide +kernel) (done_ok checked259)))) (together
    (twinLayer 260 (by decide) (by decide +kernel) (done_ok checked260)) (together
    (twinLayer 261 (by decide) (by decide +kernel) (done_ok checked261)) (twinLayer 262 (by decide) (by decide +kernel) (done_ok checked262)))))

theorem gathered (extra : Additional) : Span 1 263 :=
  (together
    (together
    (together
    (together
    (through16 extra) (through32 extra)) (together
    (through48 extra) (through64 extra))) (together
    (together
    (through80 extra) (through96 extra)) (together
    (through112 extra) (through128 extra)))) (together
    (together
    (together
    (through144 extra) (through160 extra)) (together
    (through176 extra) (through192 extra))) (together
    (together
    (through208 extra) (through224 extra)) (together
    (through240 extra) (together
    (through256 extra) (through262 extra))))))

end Diffraction.Optics.Checks
