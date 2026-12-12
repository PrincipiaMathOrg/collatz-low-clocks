import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 height 43 by a cofactor split: part 1 of 2 (classes 1 to 28)

The 55 classes of `ThreeSplit314A43` are split across 2 files only for the server's file size
limit. Each part is self contained and proves `cls<j>`, the label link on one class;
the assembly file `ThreeSplit314A43` proves the row callback from them and contains the Lean proof
that the classes partition the odd cofactors. See `ThreeSplit314A43` for the construction. -/

namespace CollatzConjecture.ThreeSplit314A43p1
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

set_option maxRecDepth 8000

/-! ## The forced words, checked by `decide`: `326` runs -/

/-- One forced run, checked by `decide`: `k` shortcut steps from `c` reach `v` with `o` odd
letters. Written as an `abbrev` so each run below costs one short line. -/
abbrev Rn (k c v o : ℕ) : Prop := shortcutStep^[k] c = v ∧ oddc k c = o

theorem d1 : Rn 41 37108517437972 726413417 16 := by decide
theorem d2 : Rn 41 333976656941747 529555380911 20 := by decide
theorem d3 : Rn 23 928760461867 726413417 8 := by decide
theorem d4 : Rn 23 8358844156802 19613162225 9 := by decide
theorem d5 : Rn 26 30576476107 58839486767 17 := by decide
theorem d6 : Rn 26 275188284962 19613162225 14 := by decide
theorem d7 : Rn 32 52836150804571 1158137618034451 23 := by decide
theorem d8 : Rn 32 475525357241138 58839486767 12 := by decide
theorem d9 : Rn 43 49478023250002 1158137618034451 30 := by decide
theorem d10 : Rn 43 445302209250017 42893985853126 25 := by decide
theorem d11 : Rn 24 50153065021522 42893985853126 15 := by decide
theorem d12 : Rn 24 451377585193697 128681957559368 14 := by decide
theorem d13 : Rn 21 56422198149211 128681957559368 14 := by decide
theorem d14 : Rn 21 507799783342898 4765998428126 9 := by decide
theorem d15 : Rn 3 156905298047 529555380911 3 := by decide
theorem d16 : Rn 3 1412147682407 4765998428126 3 := by decide
theorem d17 : Rn 41 139156940390491 1447672022541476 28 := by decide
theorem d18 : Rn 41 1252412463514418 661944226130 19 := by decide
theorem d19 : Rn 36 352241005363435 53617482316352 21 := by decide
theorem d20 : Rn 36 3170169048270914 1447672022541476 22 := by decide
theorem d21 : Rn 44 123695058124882 1447672022541526 30 := by decide
theorem d22 : Rn 44 1113255523123937 53617482316352 25 := by decide
theorem d23 : Rn 33 132090377011291 1447672022541526 23 := by decide
theorem d24 : Rn 33 1188813393101618 220648075376 13 := by decide
theorem d25 : Rn 5 2353579470676 220648075376 1 := by decide
theorem d26 : Rn 5 21182215236083 17872494105446 3 := by decide
theorem d27 : Rn 5 784526490227 661944226130 3 := by decide
theorem d28 : Rn 5 7060738412027 17872494105446 4 := by decide
theorem d29 : Rn 39 112717121716756 8825923016 16 := by decide
theorem d30 : Rn 39 1014454095450803 238299921407 17 := by decide
theorem d31 : Rn 34 3522410051851 8825923016 16 := by decide
theorem d32 : Rn 34 31701690466658 26477769032 15 := by decide
theorem d33 : Rn 34 391378894642 238299921406 21 := by decide
theorem d34 : Rn 34 3522410051777 26477769032 17 := by decide
theorem d35 : Rn 34 285315214344283 4690457353032761 24 := by decide
theorem d36 : Rn 34 2567836929098546 238299921406 13 := by decide
theorem d37 : Rn 45 267181325549650 4690457353032761 31 := by decide
theorem d38 : Rn 45 2404631929946849 1563485784344243 28 := by decide
theorem d39 : Rn 26 270826551115858 1563485784344243 18 := by decide
theorem d40 : Rn 26 2437438960042721 1563485784344219 16 := by decide
theorem d41 : Rn 23 304679870005339 1563485784344219 16 := by decide
theorem d42 : Rn 23 2742118830048050 6434097877961 9 := by decide
theorem d43 : Rn 5 847288609445 238299921407 2 := by decide
theorem d44 : Rn 5 7625597484989 6434097877961 3 := by decide
theorem d45 : Rn 41 83494164234619 397166535679 21 := by decide
theorem d46 : Rn 41 751447478111570 32170489389938 23 := by decide
theorem d47 : Rn 45 148434069750427 32170489389938 27 := by decide
theorem d48 : Rn 45 1335906627753842 1634430188 16 := by decide
theorem d49 : Rn 38 3478923508267 397166535677 22 := by decide
theorem d50 : Rn 38 31310311574402 1634430188 15 := by decide
theorem d51 : Rn 34 158508452413531 289534404508271 22 := by decide
theorem d52 : Rn 34 1426576071721778 397166535677 14 := by decide
theorem d53 : Rn 45 148434069749842 289534404508271 29 := by decide
theorem d54 : Rn 45 1335906627748577 868603213524802 28 := by decide
theorem d55 : Rn 26 150459195064402 868603213524802 18 := by decide
theorem d56 : Rn 26 1354132755579617 868603213524779 16 := by decide
theorem d57 : Rn 23 169266594447451 868603213524779 16 := by decide
theorem d58 : Rn 23 1523399350027058 1191499607030 8 := by decide
theorem d59 : Rn 5 470715894137 397166535679 3 := by decide
theorem d60 : Rn 5 4236443047217 1191499607030 2 := by decide
theorem d61 : Rn 26 310949003133172 2462432521202 12 := by decide
theorem d62 : Rn 26 2798541028198547 7387297563587 11 := by decide
theorem d63 : Rn 45 306763744149739 199457034216851 28 := by decide
theorem d64 : Rn 45 2760873697347650 7387297563587 23 := by decide
theorem d65 : Rn 23 116605876174939 199457034216851 15 := by decide
theorem d66 : Rn 23 1049452885574450 2462432521196 9 := by decide
theorem d67 : Rn 34 327584134987867 1795113307950734 23 := by decide
theorem d68 : Rn 34 2948257214890802 2462432521196 15 := by decide
theorem d69 : Rn 45 306763744149586 1795113307950734 30 := by decide
theorem d70 : Rn 45 2760873697346273 5385339923852168 29 := by decide
theorem d71 : Rn 26 310949003133010 5385339923852168 19 := by decide
theorem d72 : Rn 26 2798541028197089 598371102650233 15 := by decide
theorem d73 : Rn 23 349817628524635 598371102650233 15 := by decide
theorem d74 : Rn 23 3148358656721714 7387297563584 9 := by decide
theorem d75 : Rn 5 972812847881 2462432521202 4 := by decide
theorem d76 : Rn 5 8755315630913 7387297563584 3 := by decide
theorem d77 : Rn 29 120367356051700 39716653568 11 := by decide
theorem d78 : Rn 29 1083306204465299 1072349646329 12 := by decide
theorem d79 : Rn 33 71328803586139 7035686029556063 25 := by decide
theorem d80 : Rn 33 641959232275250 1072349646329 15 := by decide
theorem d81 : Rn 44 66795331387474 7035686029556063 32 := by decide
theorem d82 : Rn 44 601157982487265 3217048938983 23 := by decide
theorem d83 : Rn 6 282429536483 39716653568 2 := by decide
theorem d84 : Rn 6 2541865828331 3217048938983 4 := by decide
theorem d85 : Rn 29 40122452017396 13238884523 11 := by decide
theorem d86 : Rn 29 361102068156563 357449882111 12 := by decide
theorem d87 : Rn 6 94143178829 13238884523 2 := by decide
theorem d88 : Rn 6 847288609445 357449882111 3 := by decide
theorem d89 : Rn 38 109586090557531 1013370415779217 26 := by decide
theorem d90 : Rn 38 986274815017778 463360958291 17 := by decide
theorem d91 : Rn 33 277389791723755 112596712864361 20 := by decide
theorem d92 : Rn 33 2496508125513794 1013370415779217 20 := by decide
theorem d93 : Rn 40 438344362230139 1390082874869 20 := by decide
theorem d94 : Rn 40 3945099260071250 112596712864361 22 := by decide
theorem d95 : Rn 35 369853055631451 27361001226022388 26 := by decide
theorem d96 : Rn 35 3328677500683058 1390082874869 15 := by decide
theorem d97 : Rn 46 346346162749522 27361001226022388 33 := by decide
theorem d98 : Rn 46 3117115464745697 112596712864289 26 := by decide
theorem d99 : Rn 27 351071455150162 112596712864289 16 := by decide
theorem d100 : Rn 27 3159643096351457 3040111247335769 17 := by decide
theorem d101 : Rn 24 394955387043931 3040111247335769 17 := by decide
theorem d102 : Rn 24 3554598483395378 1390082874868 8 := by decide
theorem d103 : Rn 6 1098337086317 463360958291 3 := by decide
theorem d104 : Rn 6 9885033776837 1390082874868 2 := by decide
theorem d105 : Rn 37 89234388025435 20374643280221 22 := by decide
theorem d106 : Rn 37 803109492228914 251538805930 16 := by decide
theorem d107 : Rn 21 241204897087723 20374643280221 11 := by decide
theorem d108 : Rn 21 2170844073789506 61123929840659 10 := by decide
theorem d109 : Rn 26 95290823540827 61123929840659 16 := by decide
theorem d110 : Rn 26 857617411867442 754616417786 10 := by decide
theorem d111 : Rn 6 596240132573 251538805930 3 := by decide
theorem d112 : Rn 6 5366161193141 754616417786 2 := by decide
theorem d113 : Rn 26 165505114570996 16180858861 8 := by decide
theorem d114 : Rn 26 1489546031138963 11795846109607 12 := by decide
theorem d115 : Rn 23 62064417964123 11795846109607 13 := by decide
theorem d116 : Rn 23 558579761677106 11795846109608 11 := by decide
theorem d117 : Rn 28 73557828698203 35387538328813 17 := by decide
theorem d118 : Rn 28 662020458283826 11795846109608 14 := by decide
theorem d119 : Rn 39 68882685493330 35387538328813 24 := by decide
theorem d120 : Rn 39 619944169439969 11795846109605 21 := by decide
theorem d121 : Rn 31 65384736620626 955463534878004 22 := by decide
theorem d122 : Rn 31 588462629585633 11795846109605 16 := by decide
theorem d123 : Rn 20 69822470209627 955463534878004 15 := by decide
theorem d124 : Rn 20 628402231886642 1310649567734 7 := by decide
theorem d125 : Rn 6 345191655701 16180858861 1 := by decide
theorem d126 : Rn 6 3106724901293 1310649567734 3 := by decide
theorem d127 : Rn 44 319133249962516 7028049809 18 := by decide
theorem d128 : Rn 44 2872199249662643 189757344824 19 := by decide
theorem d129 : Rn 37 7479685544203 7028049809 17 := by decide
theorem d130 : Rn 37 67317169897826 63252448262 17 := by decide
theorem d131 : Rn 34 103884521428 1707816103409 24 := by decide
theorem d132 : Rn 34 934960692851 63252448262 19 := by decide
theorem d133 : Rn 6 1349385563189 189757344824 2 := by decide
theorem d134 : Rn 6 12144470068685 1707816103409 2 := by decide
theorem d135 : Rn 29 307605465465076 304494344020 12 := by decide
theorem d136 : Rn 29 2768449189185683 73992125596576 15 := by decide
theorem d137 : Rn 29 102535155155026 221976376789733 19 := by decide
theorem d138 : Rn 29 922816396395233 73992125596576 16 := by decide
theorem d139 : Rn 18 109494328283227 221976376789733 12 := by decide
theorem d140 : Rn 18 985448954549042 2740449096170 6 := by decide
theorem d141 : Rn 9 51967034712532 2740449096170 3 := by decide
theorem d142 : Rn 9 467703312412787 221976376789664 5 := by decide
theorem d143 : Rn 36 162030862467154 221976376789664 23 := by decide
theorem d144 : Rn 36 1458277762204385 8221347288506 18 := by decide
theorem d145 : Rn 6 721764371009 304494344020 3 := by decide
theorem d146 : Rn 6 6495879339065 8221347288506 4 := by decide
theorem d147 : Rn 43 361808045015131 104554090516841 26 := by decide
theorem d148 : Rn 43 3256272405136178 3872373722851 21 := by decide
theorem d149 : Rn 24 366744287969371 104554090516841 14 := by decide
theorem d150 : Rn 24 3300698591724338 3872373722846 9 := by decide
theorem d151 : Rn 7 2039768874587 3872373722851 5 := by decide
theorem d152 : Rn 7 18357919871267 3872373722846 3 := by decide
theorem d153 : Rn 7 1014654260692 23780959235 1 := by decide
theorem d154 : Rn 7 9131888346227 5778773094098 4 := by decide
theorem d155 : Rn 38 1366695100809460 23780959235 14 := by decide
theorem d156 : Rn 38 12300255907285139 156026873540506 20 := by decide
theorem d157 : Rn 38 455565033603154 468080620621519 24 := by decide
theorem d158 : Rn 38 4100085302428385 156026873540506 21 := by decide
theorem d159 : Rn 22 1231414474604779 52008957846836 11 := by decide
theorem d160 : Rn 22 11082730271443010 468080620621519 11 := by decide
theorem d161 : Rn 24 547295322046555 156026873540503 14 := by decide
theorem d162 : Rn 24 4925657898418994 52008957846836 11 := by decide
theorem d163 : Rn 35 512510662803538 156026873540503 21 := by decide
theorem d164 : Rn 35 4612595965231841 17336319282278 17 := by decide
theorem d165 : Rn 7 3043962782075 5778773094098 5 := by decide
theorem d166 : Rn 7 27395665038659 17336319282278 4 := by decide
theorem d167 : Rn 37 39920647274587 9114971993795 22 := by decide
theorem d168 : Rn 37 359285825471282 337591555327 17 := by decide
theorem d169 : Rn 27 255780631609867 1012774665977 12 := by decide
theorem d170 : Rn 27 2302025684488802 9114971993795 12 := by decide
theorem d171 : Rn 29 113680280715355 3038323997927 15 := by decide
theorem d172 : Rn 29 1023122526438194 1012774665977 12 := by decide
theorem d173 : Rn 7 533478013355 337591555327 4 := by decide
theorem d174 : Rn 7 4801302120179 3038323997927 4 := by decide
theorem d175 : Rn 25 191835473707540 12503390938 7 := by decide
theorem d176 : Rn 25 1726519263367859 3038323997933 10 := by decide
theorem d177 : Rn 29 341040842144299 12503390938 9 := by decide
theorem d178 : Rn 29 3069367579298690 337591555325 10 := by decide
theorem d179 : Rn 7 1600434040061 3038323997933 5 := by decide
theorem d180 : Rn 7 14403906360533 337591555325 1 := by decide
theorem d181 : Rn 34 911423601378226 2283707580146 16 := by decide
theorem d182 : Rn 34 8202812412404033 2283707580142 14 := by decide
theorem d183 : Rn 34 911423601377524 2283707580146 16 := by decide
theorem d184 : Rn 34 8202812412397715 554940941974013 19 := by decide
theorem d185 : Rn 33 1367135402066299 2283707580140 15 := by decide
theorem d186 : Rn 33 12304218618596690 554940941974013 18 := by decide
theorem d187 : Rn 7 3608821855037 2283707580142 4 := by decide
theorem d188 : Rn 7 32479396695317 2283707580140 2 := by decide
theorem d189 : Rn 26 534130142478580 156660133517 9 := by decide
theorem d190 : Rn 26 4807171282307219 12689470814867 11 := by decide
theorem d191 : Rn 36 750273341423707 9250624224034955 25 := by decide
theorem d192 : Rn 36 6752460072813362 12689470814867 17 := by decide
theorem d193 : Rn 47 702587930148946 9250624224034955 32 := by decide
theorem d194 : Rn 47 6323291371340513 1027847136003881 28 := by decide
theorem d195 : Rn 17 760509519271003 1027847136003881 11 := by decide
theorem d196 : Rn 17 6844585673439026 342615712001294 8 := by decide
theorem d197 : Rn 10 160419976721227 12689470814863 4 := by decide
theorem d198 : Rn 10 1443779790491042 342615712001294 5 := by decide
theorem d199 : Rn 27 1068260284956763 3083541408011537 18 := by decide
theorem d200 : Rn 27 9614342564610866 12689470814863 11 := by decide
theorem d201 : Rn 38 1000364455231570 3083541408011537 25 := by decide
theorem d202 : Rn 38 9003280097084129 38068412444587 19 := by decide
theorem d203 : Rn 8 13368331393435 38068412444590 6 := by decide
theorem d204 : Rn 8 120314982540914 38068412444587 4 := by decide
theorem d205 : Rn 7 2228055232241 156660133517 2 := by decide
theorem d206 : Rn 7 20052497090153 38068412444590 5 := by decide
theorem d207 : Rn 8 815907549835 774474744572 5 := by decide
theorem d208 : Rn 8 7343167948514 258158248190 2 := by decide
theorem d209 : Rn 31 347727917480491 2323424233709 15 := by decide
theorem d210 : Rn 31 3129551257324418 258158248190 11 := by decide
theorem d211 : Rn 10 88118015382100 2323424233709 3 := by decide
theorem d212 : Rn 10 793062138438899 564592088790976 6 := by decide
theorem d213 : Rn 37 274747984183378 564592088790976 24 := by decide
theorem d214 : Rn 37 2472731857650401 62732454310109 20 := by decide
theorem d215 : Rn 31 347727917482075 188197362930316 19 := by decide
theorem d216 : Rn 31 3129551257338674 62732454310109 16 := by decide
theorem d217 : Rn 42 325627240513618 188197362930316 26 := by decide
theorem d218 : Rn 42 2930645164622561 62732454310106 23 := by decide
theorem d219 : Rn 28 391193907167323 188197362930310 17 := by decide
theorem d220 : Rn 28 3520745164505906 62732454310106 14 := by decide
theorem d221 : Rn 39 366330645577810 188197362930310 24 := by decide
theorem d222 : Rn 39 3296975810200289 62732454310103 21 := by decide
theorem d223 : Rn 20 371328591568978 62732454310103 11 := by decide
theorem d224 : Rn 20 3341957324120801 188197362930307 10 := by decide
theorem d225 : Rn 10 88118015382091 6970272701123 4 := by decide
theorem d226 : Rn 10 793062138438818 188197362930307 5 := by decide
theorem d227 : Rn 7 1223861324753 774474744572 4 := by decide
theorem d228 : Rn 7 11014751922761 6970272701123 4 := by decide
theorem d229 : Rn 32 204079632482548 75755839213 13 := by decide
theorem d230 : Rn 32 1836716692342931 681802552912 13 := by decide
theorem d231 : Rn 42 286663297205620 2805771824 16 := by decide
theorem d232 : Rn 42 2579969674850579 75755839213 17 := by decide
theorem d233 : Rn 32 93314875348 2045407658734 23 := by decide
theorem d234 : Rn 32 839833878131 2805771824 15 := by decide
theorem d235 : Rn 10 232721938060372 2045407658734 2 := by decide
theorem d236 : Rn 10 2094497442543347 4473306549650690 7 := by decide
theorem d237 : Rn 37 725616471048274 4473306549650690 25 := by decide
theorem d238 : Rn 37 6530548239434465 55226006785811 19 := by decide
theorem d239 : Rn 7 3232249139729 681802552912 3 := by decide
theorem d240 : Rn 7 29090242257545 55226006785811 5 := by decide
theorem d241 : Rn 43 662387036258395 5168189120470319 29 := by decide
theorem d242 : Rn 43 5961483326325554 2363140887277 20 := by decide
theorem d243 : Rn 38 1676667185529067 5168189120470343 25 := by decide
theorem d244 : Rn 38 15090004669761602 5168189120470319 23 := by decide
theorem d245 : Rn 27 596821473755218 5168189120470343 19 := by decide
theorem d246 : Rn 27 5371393263796961 63804803956424 13 := by decide
theorem d247 : Rn 24 671424157974619 63804803956424 13 := by decide
theorem d248 : Rn 24 6042817421771570 191414411869274 12 := by decide
theorem d249 : Rn 29 795761965006939 574243235607800 18 := by decide
theorem d250 : Rn 29 7161857685062450 191414411869274 15 := by decide
theorem d251 : Rn 40 745185415790674 574243235607800 25 := by decide
theorem d252 : Rn 40 6706668742116065 21268267985474 20 := by decide
theorem d253 : Rn 7 3734346093473 2363140887277 4 := by decide
theorem d254 : Rn 7 33609114841241 21268267985474 4 := by decide
theorem d255 : Rn 28 15045919507954 1103240377 9 := by decide
theorem d256 : Rn 28 135413275571585 268087411610 12 := by decide
theorem d257 : Rn 43 8349416421940 9929163392 21 := by decide
theorem d258 : Rn 43 75144747797459 1103240377 17 := by decide
theorem d259 : Rn 8 31381059611 268087411610 7 := by decide
theorem d260 : Rn 8 282429536483 9929163392 2 := by decide
theorem d261 : Rn 29 1293949077553396 11527758698017 14 := by decide
theorem d262 : Rn 29 11645541697980563 933748454538803 16 := by decide
theorem d263 : Rn 29 431316359184466 933748454538812 19 := by decide
theorem d264 : Rn 29 3881847232660193 933748454538803 17 := by decide
theorem d265 : Rn 18 460590272234587 933748454538812 12 := by decide
theorem d266 : Rn 18 4145312450111282 3842586232670 5 := by decide
theorem d267 : Rn 8 4048156689563 11527758698017 6 := by decide
theorem d268 : Rn 8 36433410206051 3842586232670 3 := by decide
theorem d269 : Rn 8 345191655700 12135644146 2 := by decide
theorem d270 : Rn 8 3106724901299 327662391934 3 := by decide
theorem d271 : Rn 32 294231314792692 12135644146 11 := by decide
theorem d272 : Rn 32 2648081833134227 982987175800 13 := by decide
theorem d273 : Rn 28 165505114570843 716597651157956 19 := by decide
theorem d274 : Rn 28 1489546031137586 982987175800 11 := by decide
theorem d275 : Rn 23 418934821257451 2948961527399 10 := by decide
theorem d276 : Rn 23 3770413391317058 716597651157956 13 := by decide
theorem d277 : Rn 8 1035574967099 327662391934 4 := by decide
theorem d278 : Rn 8 9320174703875 2948961527399 4 := by decide
theorem d279 : Rn 8 1684116865684 177621700679 3 := by decide
theorem d280 : Rn 8 15157051791155 4795785918296 4 := by decide
theorem d281 : Rn 42 2016384066257428 177621700679 18 := by decide
theorem d282 : Rn 42 18147456596316851 1598595306098 18 := by decide
theorem d283 : Rn 37 1701324055904347 10488383803306505 25 := by decide
theorem d284 : Rn 37 15311916503139122 1598595306098 15 := by decide
theorem d285 : Rn 48 1593192348647506 10488383803306505 32 := by decide
theorem d286 : Rn 48 14338731137827553 388458659381722 27 := by decide
theorem d287 : Rn 18 1724535670459483 388458659381722 10 := by decide
theorem d288 : Rn 18 15520821034135346 388458659381723 8 := by decide
theorem d289 : Rn 13 1455076971950194 43162073264636 5 := by decide
theorem d290 : Rn 13 13095692747551745 388458659381723 5 := by decide
theorem d291 : Rn 32 1435492172169298 3496127934435521 21 := by decide
theorem d292 : Rn 32 12919429549523681 43162073264636 15 := by decide
theorem d293 : Rn 21 1532920595963995 3496127934435521 14 := by decide
theorem d294 : Rn 21 13796285363675954 388458659381726 10 := by decide
theorem d295 : Rn 43 1344256044171346 3496127934435538 28 := by decide
theorem d296 : Rn 43 12098304397542113 388458659381726 24 := by decide
theorem d297 : Rn 32 1435492172169307 3496127934435538 21 := by decide
theorem d298 : Rn 32 12919429549523762 4795785918293 13 := by decide
theorem d299 : Rn 8 5052350597051 4795785918296 5 := by decide
theorem d300 : Rn 8 45471155373443 4795785918293 3 := by decide
theorem d301 : Rn 44 450868486864987 586307169129025 28 := by decide
theorem d302 : Rn 44 4057816381784882 7238360112713 22 := by decide
theorem d303 : Rn 39 1141260857377003 195435723043010 23 := by decide
theorem d304 : Rn 39 10271347716393026 586307169129025 22 := by decide
theorem d305 : Rn 28 406239826673746 195435723043010 17 := by decide
theorem d306 : Rn 28 3656158440063713 7238360112704 12 := by decide
theorem d307 : Rn 8 2541865828331 7238360112713 6 := by decide
theorem d308 : Rn 8 22876792454963 7238360112704 4 := by decide
theorem d309 : Rn 38 115065395085403 354679645522715 25 := by decide
theorem d310 : Rn 38 1035588555768626 486529006205 17 := by decide
theorem d311 : Rn 33 291259281309931 486529006204 15 := by decide
theorem d312 : Rn 33 2621333531789378 354679645522715 19 := by decide
theorem d313 : Rn 30 327666691473499 13136283167501 16 := by decide
theorem d314 : Rn 30 2949000223261490 486529006204 11 := by decide
theorem d315 : Rn 8 1537671920843 486529006205 4 := by decide
theorem d316 : Rn 8 13839047287571 13136283167501 5 := by decide
theorem d317 : Rn 32 1578149779339819 1757461920371 14 := by decide
theorem d318 : Rn 32 14203348014058370 585820640123 11 := by decide
theorem d319 : Rn 47 2627283034570843 142354415549821 27 := by decide
theorem d320 : Rn 47 23645547311137586 1757461920371 21 := by decide
theorem d321 : Rn 39 2493866317971538 3843569219845166 25 := by decide
theorem d322 : Rn 39 22444796861743841 142354415549821 20 := by decide
theorem d323 : Rn 28 2663127752638555 3843569219845166 18 := by decide
theorem d324 : Rn 28 23968149773746994 15817157283314 11 := by decide
theorem d325 : Rn 8 5554447550795 585820640123 3 := by decide
theorem d326 : Rn 8 49990027957139 15817157283314 4 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {k m c S E Q R : ℕ} (hsrc : 736 + 2592*k = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 9*c ≤ 1 + Q) (hR : 9*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (82 + 288*k) (Or.inr (Or.inr (by omega)))]
  have h1 : 9*(2^S*3^E*m) ≤ R*m := by
    calc 9*(2^S*3^E*m) = (9*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-- **The folded helper step.** One parent `c + 2^S 3^E m` of the class, bought by `below` and
run on both arms in a single lemma: the whole `q` / `lo` / `up` block of one helper, with the
numeral side conditions bundled into `hn` so a call site is one line. `hlo` and `hup` are the
two `decide` facts of the helper's centre and of `9c - 1`. -/
theorem link {k m : ℕ} (c S E : ℕ) {u Q R vl vu ol ou Dl Du : ℕ}
    (hsrc : 736 + 2592*k = Q + R*m) (hb : Bottom c)
    (hlo : shortcutStep^[S] c = vl ∧ oddc S c = ol)
    (hup : shortcutStep^[S] u = vu ∧ oddc S u = ou)
    (hn : 5 ≤ S ∧ 2 ≤ E ∧ c % 9 = 1 ∧ 0 < c ∧ 9*c ≤ 1 + Q ∧ 9*(2^S*3^E) ≤ R ∧ 9*c - 1 = u
      ∧ E + ol = Dl ∧ E + 2 + ou = Du)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (vl + 3^Dl*m) ↔ P (vu + 3^Du*m) := by
  obtain ⟨hS, hE, hc9, hc0, hQ, hR, hu, hDl, hDu⟩ := hn
  obtain ⟨m288, m144, m9⟩ := facts c S E m hS hE
  have hbot : Bottom (c + 2^S*3^E*m) := by
    rcases hb with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have q := buyC hp hsrc hbot (by omega) hc0 hQ hR below
  have hl2 : P (c + 2^S*3^E*m) ↔ P (vl + 3^Dl*m) := arm hp hlo.1 hlo.2 hDl
  have hu2 : P (9*(c + 2^S*3^E*m) - 1) ↔ P (vu + 3^Du*m) :=
    up hp (by omega) hu hup.1 hup.2 hDu
  exact hl2.symm.trans (q.trans hu2)

/-! ## The classes -/

/-- The class `n = 5 mod 8` of height 43: 7 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^43*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(5 + 8*m)) ↔ P (1 + 2^47*(5 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^47*5 + 2^50*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (726413417 + 3^19*m) ↔ P (529555380911 + 3^25*m) :=
    link hp 37108517437972 41 3 hsrc (Or.inl (by norm_num)) d1 d2 (by norm_num) below
  have e2 : P (726413417 + 3^19*m) ↔ P (19613162225 + 3^22*m) :=
    link hp 928760461867 23 11 hsrc (Or.inr (Or.inl (by norm_num))) d3 d4 (by norm_num) below
  have e3 : P (58839486767 + 3^23*m) ↔ P (19613162225 + 3^22*m) :=
    link hp 30576476107 26 6 hsrc (Or.inr (Or.inl (by norm_num))) d5 d6 (by norm_num) below
  have e4 : P (1158137618034451 + 3^32*m) ↔ P (58839486767 + 3^23*m) :=
    link hp 52836150804571 32 9 hsrc (Or.inr (Or.inl (by norm_num))) d7 d8 (by norm_num) below
  have e5 : P (1158137618034451 + 3^32*m) ↔ P (42893985853126 + 3^29*m) :=
    link hp 49478023250002 43 2 hsrc (Or.inr (Or.inr (by norm_num))) d9 d10 (by norm_num) below
  have e6 : P (42893985853126 + 3^29*m) ↔ P (128681957559368 + 3^30*m) :=
    link hp 50153065021522 24 14 hsrc (Or.inr (Or.inr (by norm_num))) d11 d12 (by norm_num) below
  have e7 : P (128681957559368 + 3^30*m) ↔ P (4765998428126 + 3^27*m) :=
    link hp 56422198149211 21 16 hsrc (Or.inr (Or.inl (by norm_num))) d13 d14 (by norm_num) below
  have L10 := lab_odd hp 21 (5 + 8*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(5 + 8*m)) ↔ P (529555380911 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(5 + 8*m) = 156905298047 + 2^3*3^22*m by ring]
    exact arm hp d15.1 d15.2 (by norm_num)
  have L20 := lab_odd hp 23 (5 + 8*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(5 + 8*m)) ↔ P (4765998428126 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(5 + 8*m) = 1412147682407 + 2^3*3^24*m by ring]
    exact arm hp d16.1 d16.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 25 mod 32` of height 43: 5 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^43*(25 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(25 + 32*m)) ↔ P (1 + 2^47*(25 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^47*25 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1447672022541476 + 3^32*m) ↔ P (661944226130 + 3^25*m) :=
    link hp 139156940390491 41 4 hsrc (Or.inr (Or.inl (by norm_num))) d17 d18 (by norm_num) below
  have e2 : P (53617482316352 + 3^29*m) ↔ P (1447672022541476 + 3^32*m) :=
    link hp 352241005363435 36 8 hsrc (Or.inr (Or.inl (by norm_num))) d19 d20 (by norm_num) below
  have e3 : P (1447672022541526 + 3^32*m) ↔ P (53617482316352 + 3^29*m) :=
    link hp 123695058124882 44 2 hsrc (Or.inr (Or.inr (by norm_num))) d21 d22 (by norm_num) below
  have e4 : P (1447672022541526 + 3^32*m) ↔ P (220648075376 + 3^24*m) :=
    link hp 132090377011291 33 9 hsrc (Or.inr (Or.inl (by norm_num))) d23 d24 (by norm_num) below
  have e5 : P (220648075376 + 3^24*m) ↔ P (17872494105446 + 3^28*m) :=
    link hp 2353579470676 5 23 hsrc (Or.inl (by norm_num)) d25 d26 (by norm_num) below
  have L10 := lab_odd hp 21 (25 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(25 + 32*m)) ↔ P (661944226130 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(25 + 32*m) = 784526490227 + 2^5*3^22*m by ring]
    exact arm hp d27.1 d27.2 (by norm_num)
  have L20 := lab_odd hp 23 (25 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(25 + 32*m)) ↔ P (17872494105446 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(25 + 32*m) = 7060738412027 + 2^5*3^24*m by ring]
    exact arm hp d28.1 d28.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 27 mod 32` of height 43: 7 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^43*(27 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(27 + 32*m)) ↔ P (1 + 2^47*(27 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^47*27 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (8825923016 + 3^21*m) ↔ P (238299921407 + 3^24*m) :=
    link hp 112717121716756 39 5 hsrc (Or.inl (by norm_num)) d29 d30 (by norm_num) below
  have e2 : P (8825923016 + 3^21*m) ↔ P (26477769032 + 3^22*m) :=
    link hp 3522410051851 34 5 hsrc (Or.inr (Or.inl (by norm_num))) d31 d32 (by norm_num) below
  have e3 : P (238299921406 + 3^24*m) ↔ P (26477769032 + 3^22*m) :=
    link hp 391378894642 34 3 hsrc (Or.inr (Or.inr (by norm_num))) d33 d34 (by norm_num) below
  have e4 : P (4690457353032761 + 3^33*m) ↔ P (238299921406 + 3^24*m) :=
    link hp 285315214344283 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d35 d36 (by norm_num) below
  have e5 : P (4690457353032761 + 3^33*m) ↔ P (1563485784344243 + 3^32*m) :=
    link hp 267181325549650 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d37 d38 (by norm_num) below
  have e6 : P (1563485784344243 + 3^32*m) ↔ P (1563485784344219 + 3^32*m) :=
    link hp 270826551115858 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d39 d40 (by norm_num) below
  have e7 : P (1563485784344219 + 3^32*m) ↔ P (6434097877961 + 3^27*m) :=
    link hp 304679870005339 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d41 d42 (by norm_num) below
  have L10 := lab_odd hp 21 (27 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(27 + 32*m)) ↔ P (238299921407 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(27 + 32*m) = 847288609445 + 2^5*3^22*m by ring]
    exact arm hp d43.1 d43.2 (by norm_num)
  have L20 := lab_odd hp 23 (27 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(27 + 32*m)) ↔ P (6434097877961 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(27 + 32*m) = 7625597484989 + 2^5*3^24*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 15 mod 32` of height 43: 7 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^43*(15 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(15 + 32*m)) ↔ P (1 + 2^47*(15 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^47*15 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (397166535679 + 3^25*m) ↔ P (32170489389938 + 3^29*m) :=
    link hp 83494164234619 41 4 hsrc (Or.inr (Or.inl (by norm_num))) d45 d46 (by norm_num) below
  have e2 : P (32170489389938 + 3^29*m) ↔ P (1634430188 + 3^20*m) :=
    link hp 148434069750427 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d47 d48 (by norm_num) below
  have e3 : P (397166535677 + 3^25*m) ↔ P (1634430188 + 3^20*m) :=
    link hp 3478923508267 38 3 hsrc (Or.inr (Or.inl (by norm_num))) d49 d50 (by norm_num) below
  have e4 : P (289534404508271 + 3^31*m) ↔ P (397166535677 + 3^25*m) :=
    link hp 158508452413531 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d51 d52 (by norm_num) below
  have e5 : P (289534404508271 + 3^31*m) ↔ P (868603213524802 + 3^32*m) :=
    link hp 148434069749842 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d53 d54 (by norm_num) below
  have e6 : P (868603213524802 + 3^32*m) ↔ P (868603213524779 + 3^32*m) :=
    link hp 150459195064402 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d55 d56 (by norm_num) below
  have e7 : P (868603213524779 + 3^32*m) ↔ P (1191499607030 + 3^26*m) :=
    link hp 169266594447451 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d57 d58 (by norm_num) below
  have L10 := lab_odd hp 21 (15 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(15 + 32*m)) ↔ P (397166535679 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(15 + 32*m) = 470715894137 + 2^5*3^22*m by ring]
    exact arm hp d59.1 d59.2 (by norm_num)
  have L20 := lab_odd hp 23 (15 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(15 + 32*m)) ↔ P (1191499607030 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(15 + 32*m) = 4236443047217 + 2^5*3^24*m by ring]
    exact arm hp d60.1 d60.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 31 mod 32` of height 43: 7 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^43*(31 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(31 + 32*m)) ↔ P (1 + 2^47*(31 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^47*31 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2462432521202 + 3^26*m) ↔ P (7387297563587 + 3^27*m) :=
    link hp 310949003133172 26 14 hsrc (Or.inl (by norm_num)) d61 d62 (by norm_num) below
  have e2 : P (199457034216851 + 3^30*m) ↔ P (7387297563587 + 3^27*m) :=
    link hp 306763744149739 45 2 hsrc (Or.inr (Or.inl (by norm_num))) d63 d64 (by norm_num) below
  have e3 : P (199457034216851 + 3^30*m) ↔ P (2462432521196 + 3^26*m) :=
    link hp 116605876174939 23 15 hsrc (Or.inr (Or.inl (by norm_num))) d65 d66 (by norm_num) below
  have e4 : P (1795113307950734 + 3^32*m) ↔ P (2462432521196 + 3^26*m) :=
    link hp 327584134987867 34 9 hsrc (Or.inr (Or.inl (by norm_num))) d67 d68 (by norm_num) below
  have e5 : P (1795113307950734 + 3^32*m) ↔ P (5385339923852168 + 3^33*m) :=
    link hp 306763744149586 45 2 hsrc (Or.inr (Or.inr (by norm_num))) d69 d70 (by norm_num) below
  have e6 : P (5385339923852168 + 3^33*m) ↔ P (598371102650233 + 3^31*m) :=
    link hp 310949003133010 26 14 hsrc (Or.inr (Or.inr (by norm_num))) d71 d72 (by norm_num) below
  have e7 : P (598371102650233 + 3^31*m) ↔ P (7387297563584 + 3^27*m) :=
    link hp 349817628524635 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d73 d74 (by norm_num) below
  have L10 := lab_odd hp 21 (31 + 32*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(31 + 32*m)) ↔ P (2462432521202 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(31 + 32*m) = 972812847881 + 2^5*3^22*m by ring]
    exact arm hp d75.1 d75.2 (by norm_num)
  have L20 := lab_odd hp 23 (31 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(31 + 32*m)) ↔ P (7387297563584 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(31 + 32*m) = 8755315630913 + 2^5*3^24*m by ring]
    exact arm hp d76.1 d76.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 9 mod 64` of height 43: 3 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^43*(9 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(9 + 64*m)) ↔ P (1 + 2^47*(9 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*9 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (39716653568 + 3^24*m) ↔ P (1072349646329 + 3^27*m) :=
    link hp 120367356051700 29 13 hsrc (Or.inl (by norm_num)) d77 d78 (by norm_num) below
  have e2 : P (7035686029556063 + 3^35*m) ↔ P (1072349646329 + 3^27*m) :=
    link hp 71328803586139 33 10 hsrc (Or.inr (Or.inl (by norm_num))) d79 d80 (by norm_num) below
  have e3 : P (7035686029556063 + 3^35*m) ↔ P (3217048938983 + 3^28*m) :=
    link hp 66795331387474 44 3 hsrc (Or.inr (Or.inr (by norm_num))) d81 d82 (by norm_num) below
  have L10 := lab_odd hp 21 (9 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(9 + 64*m)) ↔ P (39716653568 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(9 + 64*m) = 282429536483 + 2^6*3^22*m by ring]
    exact arm hp d83.1 d83.2 (by norm_num)
  have L20 := lab_odd hp 23 (9 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(9 + 64*m)) ↔ P (3217048938983 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(9 + 64*m) = 2541865828331 + 2^6*3^24*m by ring]
    exact arm hp d84.1 d84.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 3 mod 64` of height 43: 1 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^43*(3 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(3 + 64*m)) ↔ P (1 + 2^47*(3 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*3 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (13238884523 + 3^24*m) ↔ P (357449882111 + 3^27*m) :=
    link hp 40122452017396 29 13 hsrc (Or.inl (by norm_num)) d85 d86 (by norm_num) below
  have L10 := lab_odd hp 21 (3 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(3 + 64*m)) ↔ P (13238884523 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(3 + 64*m) = 94143178829 + 2^6*3^22*m by ring]
    exact arm hp d87.1 d87.2 (by norm_num)
  have L20 := lab_odd hp 23 (3 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(3 + 64*m)) ↔ P (357449882111 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(3 + 64*m) = 847288609445 + 2^6*3^24*m by ring]
    exact arm hp d88.1 d88.2 (by norm_num)
  exact L1.trans ((e1).trans L2.symm)

/-- The class `n = 35 mod 64` of height 43: 7 parents link the two labels. -/
theorem cls8 (k m : ℕ) (h : 46 + 162*k = 2^43*(35 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(35 + 64*m)) ↔ P (1 + 2^47*(35 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*35 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1013370415779217 + 3^32*m) ↔ P (463360958291 + 3^25*m) :=
    link hp 109586090557531 38 6 hsrc (Or.inr (Or.inl (by norm_num))) d89 d90 (by norm_num) below
  have e2 : P (112596712864361 + 3^30*m) ↔ P (1013370415779217 + 3^32*m) :=
    link hp 277389791723755 33 10 hsrc (Or.inr (Or.inl (by norm_num))) d91 d92 (by norm_num) below
  have e3 : P (1390082874869 + 3^26*m) ↔ P (112596712864361 + 3^30*m) :=
    link hp 438344362230139 40 6 hsrc (Or.inr (Or.inl (by norm_num))) d93 d94 (by norm_num) below
  have e4 : P (27361001226022388 + 3^35*m) ↔ P (1390082874869 + 3^26*m) :=
    link hp 369853055631451 35 9 hsrc (Or.inr (Or.inl (by norm_num))) d95 d96 (by norm_num) below
  have e5 : P (27361001226022388 + 3^35*m) ↔ P (112596712864289 + 3^30*m) :=
    link hp 346346162749522 46 2 hsrc (Or.inr (Or.inr (by norm_num))) d97 d98 (by norm_num) below
  have e6 : P (112596712864289 + 3^30*m) ↔ P (3040111247335769 + 3^33*m) :=
    link hp 351071455150162 27 14 hsrc (Or.inr (Or.inr (by norm_num))) d99 d100 (by norm_num) below
  have e7 : P (3040111247335769 + 3^33*m) ↔ P (1390082874868 + 3^26*m) :=
    link hp 394955387043931 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d101 d102 (by norm_num) below
  have L10 := lab_odd hp 21 (35 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(35 + 64*m)) ↔ P (463360958291 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(35 + 64*m) = 1098337086317 + 2^6*3^22*m by ring]
    exact arm hp d103.1 d103.2 (by norm_num)
  have L20 := lab_odd hp 23 (35 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(35 + 64*m)) ↔ P (1390082874868 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(35 + 64*m) = 9885033776837 + 2^6*3^24*m by ring]
    exact arm hp d104.1 d104.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.trans
    (e6.trans
    (e7))))))).trans L2.symm)

/-- The class `n = 19 mod 64` of height 43: 3 parents link the two labels. -/
theorem cls9 (k m : ℕ) (h : 46 + 162*k = 2^43*(19 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(19 + 64*m)) ↔ P (1 + 2^47*(19 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*19 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (20374643280221 + 3^29*m) ↔ P (251538805930 + 3^25*m) :=
    link hp 89234388025435 37 7 hsrc (Or.inr (Or.inl (by norm_num))) d105 d106 (by norm_num) below
  have e2 : P (20374643280221 + 3^29*m) ↔ P (61123929840659 + 3^30*m) :=
    link hp 241204897087723 21 18 hsrc (Or.inr (Or.inl (by norm_num))) d107 d108 (by norm_num) below
  have e3 : P (61123929840659 + 3^30*m) ↔ P (754616417786 + 3^26*m) :=
    link hp 95290823540827 26 14 hsrc (Or.inr (Or.inl (by norm_num))) d109 d110 (by norm_num) below
  have L10 := lab_odd hp 21 (19 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(19 + 64*m)) ↔ P (251538805930 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(19 + 64*m) = 596240132573 + 2^6*3^22*m by ring]
    exact arm hp d111.1 d111.2 (by norm_num)
  have L20 := lab_odd hp 23 (19 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(19 + 64*m)) ↔ P (754616417786 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(19 + 64*m) = 5366161193141 + 2^6*3^24*m by ring]
    exact arm hp d112.1 d112.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3))).trans L2.symm)

/-- The class `n = 11 mod 64` of height 43: 6 parents link the two labels. -/
theorem cls10 (k m : ℕ) (h : 46 + 162*k = 2^43*(11 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(11 + 64*m)) ↔ P (1 + 2^47*(11 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*11 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (16180858861 + 3^23*m) ↔ P (11795846109607 + 3^29*m) :=
    link hp 165505114570996 26 15 hsrc (Or.inl (by norm_num)) d113 d114 (by norm_num) below
  have e2 : P (11795846109607 + 3^29*m) ↔ P (11795846109608 + 3^29*m) :=
    link hp 62064417964123 23 16 hsrc (Or.inr (Or.inl (by norm_num))) d115 d116 (by norm_num) below
  have e3 : P (35387538328813 + 3^30*m) ↔ P (11795846109608 + 3^29*m) :=
    link hp 73557828698203 28 13 hsrc (Or.inr (Or.inl (by norm_num))) d117 d118 (by norm_num) below
  have e4 : P (35387538328813 + 3^30*m) ↔ P (11795846109605 + 3^29*m) :=
    link hp 68882685493330 39 6 hsrc (Or.inr (Or.inr (by norm_num))) d119 d120 (by norm_num) below
  have e5 : P (955463534878004 + 3^33*m) ↔ P (11795846109605 + 3^29*m) :=
    link hp 65384736620626 31 11 hsrc (Or.inr (Or.inr (by norm_num))) d121 d122 (by norm_num) below
  have e6 : P (955463534878004 + 3^33*m) ↔ P (1310649567734 + 3^27*m) :=
    link hp 69822470209627 20 18 hsrc (Or.inr (Or.inl (by norm_num))) d123 d124 (by norm_num) below
  have L10 := lab_odd hp 21 (11 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(11 + 64*m)) ↔ P (16180858861 + 3^23*m) := by
    rw [L10, show 2 + 3^22*(11 + 64*m) = 345191655701 + 2^6*3^22*m by ring]
    exact arm hp d125.1 d125.2 (by norm_num)
  have L20 := lab_odd hp 23 (11 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(11 + 64*m)) ↔ P (1310649567734 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(11 + 64*m) = 3106724901293 + 2^6*3^24*m by ring]
    exact arm hp d126.1 d126.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 43 mod 64` of height 43: 3 parents link the two labels. -/
theorem cls11 (k m : ℕ) (h : 46 + 162*k = 2^43*(43 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(43 + 64*m)) ↔ P (1 + 2^47*(43 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*43 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (7028049809 + 3^21*m) ↔ P (189757344824 + 3^24*m) :=
    link hp 319133249962516 44 3 hsrc (Or.inl (by norm_num)) d127 d128 (by norm_num) below
  have e2 : P (7028049809 + 3^21*m) ↔ P (63252448262 + 3^23*m) :=
    link hp 7479685544203 37 4 hsrc (Or.inr (Or.inl (by norm_num))) d129 d130 (by norm_num) below
  have e3 : P (1707816103409 + 3^26*m) ↔ P (63252448262 + 3^23*m) :=
    link hp 103884521428 34 2 hsrc (Or.inl (by norm_num)) d131 d132 (by norm_num) below
  have L10 := lab_odd hp 21 (43 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(43 + 64*m)) ↔ P (189757344824 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(43 + 64*m) = 1349385563189 + 2^6*3^22*m by ring]
    exact arm hp d133.1 d133.2 (by norm_num)
  have L20 := lab_odd hp 23 (43 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(43 + 64*m)) ↔ P (1707816103409 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(43 + 64*m) = 12144470068685 + 2^6*3^24*m by ring]
    exact arm hp d134.1 d134.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 23 mod 64` of height 43: 5 parents link the two labels. -/
theorem cls12 (k m : ℕ) (h : 46 + 162*k = 2^43*(23 + 64*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(23 + 64*m)) ↔ P (1 + 2^47*(23 + 64*m)) := by
  have hsrc : 736 + 2592*k = 2^47*23 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (304494344020 + 3^25*m) ↔ P (73992125596576 + 3^30*m) :=
    link hp 307605465465076 29 13 hsrc (Or.inl (by norm_num)) d135 d136 (by norm_num) below
  have e2 : P (221976376789733 + 3^31*m) ↔ P (73992125596576 + 3^30*m) :=
    link hp 102535155155026 29 12 hsrc (Or.inr (Or.inr (by norm_num))) d137 d138 (by norm_num) below
  have e3 : P (221976376789733 + 3^31*m) ↔ P (2740449096170 + 3^27*m) :=
    link hp 109494328283227 18 19 hsrc (Or.inr (Or.inl (by norm_num))) d139 d140 (by norm_num) below
  have e4 : P (2740449096170 + 3^27*m) ↔ P (221976376789664 + 3^31*m) :=
    link hp 51967034712532 9 24 hsrc (Or.inl (by norm_num)) d141 d142 (by norm_num) below
  have e5 : P (221976376789664 + 3^31*m) ↔ P (8221347288506 + 3^28*m) :=
    link hp 162030862467154 36 8 hsrc (Or.inr (Or.inr (by norm_num))) d143 d144 (by norm_num) below
  have L10 := lab_odd hp 21 (23 + 64*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(23 + 64*m)) ↔ P (304494344020 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(23 + 64*m) = 721764371009 + 2^6*3^22*m by ring]
    exact arm hp d145.1 d145.2 (by norm_num)
  have L20 := lab_odd hp 23 (23 + 64*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(23 + 64*m)) ↔ P (8221347288506 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(23 + 64*m) = 6495879339065 + 2^6*3^24*m by ring]
    exact arm hp d146.1 d146.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 65 mod 128` of height 43: 2 parents link the two labels. -/
theorem cls13 (k m : ℕ) (h : 46 + 162*k = 2^43*(65 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(65 + 128*m)) ↔ P (1 + 2^47*(65 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*65 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (104554090516841 + 3^30*m) ↔ P (3872373722851 + 3^27*m) :=
    link hp 361808045015131 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d147 d148 (by norm_num) below
  have e2 : P (104554090516841 + 3^30*m) ↔ P (3872373722846 + 3^27*m) :=
    link hp 366744287969371 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d149 d150 (by norm_num) below
  have L10 := lab_odd hp 21 (65 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(65 + 128*m)) ↔ P (3872373722851 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(65 + 128*m) = 2039768874587 + 2^7*3^22*m by ring]
    exact arm hp d151.1 d151.2 (by norm_num)
  have L20 := lab_odd hp 23 (65 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(65 + 128*m)) ↔ P (3872373722846 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(65 + 128*m) = 18357919871267 + 2^7*3^24*m by ring]
    exact arm hp d152.1 d152.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 97 mod 128` of height 43: 6 parents link the two labels. -/
theorem cls14 (k m : ℕ) (h : 46 + 162*k = 2^43*(97 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(97 + 128*m)) ↔ P (1 + 2^47*(97 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*97 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (23780959235 + 3^22*m) ↔ P (5778773094098 + 3^27*m) :=
    link hp 1014654260692 7 21 hsrc (Or.inl (by norm_num)) d153 d154 (by norm_num) below
  have e2 : P (23780959235 + 3^22*m) ↔ P (156026873540506 + 3^30*m) :=
    link hp 1366695100809460 38 8 hsrc (Or.inl (by norm_num)) d155 d156 (by norm_num) below
  have e3 : P (468080620621519 + 3^31*m) ↔ P (156026873540506 + 3^30*m) :=
    link hp 455565033603154 38 7 hsrc (Or.inr (Or.inr (by norm_num))) d157 d158 (by norm_num) below
  have e4 : P (52008957846836 + 3^29*m) ↔ P (468080620621519 + 3^31*m) :=
    link hp 1231414474604779 22 18 hsrc (Or.inr (Or.inl (by norm_num))) d159 d160 (by norm_num) below
  have e5 : P (156026873540503 + 3^30*m) ↔ P (52008957846836 + 3^29*m) :=
    link hp 547295322046555 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d161 d162 (by norm_num) below
  have e6 : P (156026873540503 + 3^30*m) ↔ P (17336319282278 + 3^28*m) :=
    link hp 512510662803538 35 9 hsrc (Or.inr (Or.inr (by norm_num))) d163 d164 (by norm_num) below
  have L10 := lab_odd hp 21 (97 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(97 + 128*m)) ↔ P (5778773094098 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(97 + 128*m) = 3043962782075 + 2^7*3^22*m by ring]
    exact arm hp d165.1 d165.2 (by norm_num)
  have L20 := lab_odd hp 23 (97 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(97 + 128*m)) ↔ P (17336319282278 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(97 + 128*m) = 27395665038659 + 2^7*3^24*m by ring]
    exact arm hp d166.1 d166.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 17 mod 128` of height 43: 3 parents link the two labels. -/
theorem cls15 (k m : ℕ) (h : 46 + 162*k = 2^43*(17 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(17 + 128*m)) ↔ P (1 + 2^47*(17 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*17 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (9114971993795 + 3^29*m) ↔ P (337591555327 + 3^26*m) :=
    link hp 39920647274587 37 7 hsrc (Or.inr (Or.inl (by norm_num))) d167 d168 (by norm_num) below
  have e2 : P (1012774665977 + 3^27*m) ↔ P (9114971993795 + 3^29*m) :=
    link hp 255780631609867 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d169 d170 (by norm_num) below
  have e3 : P (3038323997927 + 3^28*m) ↔ P (1012774665977 + 3^27*m) :=
    link hp 113680280715355 29 13 hsrc (Or.inr (Or.inl (by norm_num))) d171 d172 (by norm_num) below
  have L10 := lab_odd hp 21 (17 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(17 + 128*m)) ↔ P (337591555327 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(17 + 128*m) = 533478013355 + 2^7*3^22*m by ring]
    exact arm hp d173.1 d173.2 (by norm_num)
  have L20 := lab_odd hp 23 (17 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(17 + 128*m)) ↔ P (3038323997927 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(17 + 128*m) = 4801302120179 + 2^7*3^24*m by ring]
    exact arm hp d174.1 d174.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 51 mod 128` of height 43: 2 parents link the two labels. -/
theorem cls16 (k m : ℕ) (h : 46 + 162*k = 2^43*(51 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(51 + 128*m)) ↔ P (1 + 2^47*(51 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*51 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (12503390938 + 3^22*m) ↔ P (3038323997933 + 3^27*m) :=
    link hp 191835473707540 25 15 hsrc (Or.inl (by norm_num)) d175 d176 (by norm_num) below
  have e2 : P (12503390938 + 3^22*m) ↔ P (337591555325 + 3^25*m) :=
    link hp 341040842144299 29 13 hsrc (Or.inr (Or.inl (by norm_num))) d177 d178 (by norm_num) below
  have L10 := lab_odd hp 21 (51 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(51 + 128*m)) ↔ P (3038323997933 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(51 + 128*m) = 1600434040061 + 2^7*3^22*m by ring]
    exact arm hp d179.1 d179.2 (by norm_num)
  have L20 := lab_odd hp 23 (51 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(51 + 128*m)) ↔ P (337591555325 + 3^25*m) := by
    rw [L20, show 2 + 3^24*(51 + 128*m) = 14403906360533 + 2^7*3^24*m by ring]
    exact arm hp d180.1 d180.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2)).trans L2.symm)

/-- The class `n = 115 mod 128` of height 43: 3 parents link the two labels. -/
theorem cls17 (k m : ℕ) (h : 46 + 162*k = 2^43*(115 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(115 + 128*m)) ↔ P (1 + 2^47*(115 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*115 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (2283707580146 + 3^26*m) ↔ P (2283707580142 + 3^26*m) :=
    link hp 911423601378226 34 10 hsrc (Or.inr (Or.inr (by norm_num))) d181 d182 (by norm_num) below
  have e2 : P (2283707580146 + 3^26*m) ↔ P (554940941974013 + 3^31*m) :=
    link hp 911423601377524 34 10 hsrc (Or.inl (by norm_num)) d183 d184 (by norm_num) below
  have e3 : P (2283707580140 + 3^26*m) ↔ P (554940941974013 + 3^31*m) :=
    link hp 1367135402066299 33 11 hsrc (Or.inr (Or.inl (by norm_num))) d185 d186 (by norm_num) below
  have L10 := lab_odd hp 21 (115 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(115 + 128*m)) ↔ P (2283707580142 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(115 + 128*m) = 3608821855037 + 2^7*3^22*m by ring]
    exact arm hp d187.1 d187.2 (by norm_num)
  have L20 := lab_odd hp 23 (115 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(115 + 128*m)) ↔ P (2283707580140 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(115 + 128*m) = 32479396695317 + 2^7*3^24*m by ring]
    exact arm hp d188.1 d188.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 71 mod 128` of height 43: 8 parents link the two labels. -/
theorem cls18 (k m : ℕ) (h : 46 + 162*k = 2^43*(71 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(71 + 128*m)) ↔ P (1 + 2^47*(71 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*71 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (156660133517 + 3^24*m) ↔ P (12689470814867 + 3^28*m) :=
    link hp 534130142478580 26 15 hsrc (Or.inl (by norm_num)) d189 d190 (by norm_num) below
  have e2 : P (9250624224034955 + 3^34*m) ↔ P (12689470814867 + 3^28*m) :=
    link hp 750273341423707 36 9 hsrc (Or.inr (Or.inl (by norm_num))) d191 d192 (by norm_num) below
  have e3 : P (9250624224034955 + 3^34*m) ↔ P (1027847136003881 + 3^32*m) :=
    link hp 702587930148946 47 2 hsrc (Or.inr (Or.inr (by norm_num))) d193 d194 (by norm_num) below
  have e4 : P (1027847136003881 + 3^32*m) ↔ P (342615712001294 + 3^31*m) :=
    link hp 760509519271003 17 21 hsrc (Or.inr (Or.inl (by norm_num))) d195 d196 (by norm_num) below
  have e5 : P (12689470814863 + 3^28*m) ↔ P (342615712001294 + 3^31*m) :=
    link hp 160419976721227 10 24 hsrc (Or.inr (Or.inl (by norm_num))) d197 d198 (by norm_num) below
  have e6 : P (3083541408011537 + 3^33*m) ↔ P (12689470814863 + 3^28*m) :=
    link hp 1068260284956763 27 15 hsrc (Or.inr (Or.inl (by norm_num))) d199 d200 (by norm_num) below
  have e7 : P (3083541408011537 + 3^33*m) ↔ P (38068412444587 + 3^29*m) :=
    link hp 1000364455231570 38 8 hsrc (Or.inr (Or.inr (by norm_num))) d201 d202 (by norm_num) below
  have e8 : P (38068412444590 + 3^29*m) ↔ P (38068412444587 + 3^29*m) :=
    link hp 13368331393435 8 23 hsrc (Or.inr (Or.inl (by norm_num))) d203 d204 (by norm_num) below
  have L10 := lab_odd hp 21 (71 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(71 + 128*m)) ↔ P (156660133517 + 3^24*m) := by
    rw [L10, show 2 + 3^22*(71 + 128*m) = 2228055232241 + 2^7*3^22*m by ring]
    exact arm hp d205.1 d205.2 (by norm_num)
  have L20 := lab_odd hp 23 (71 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(71 + 128*m)) ↔ P (38068412444590 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(71 + 128*m) = 20052497090153 + 2^7*3^24*m by ring]
    exact arm hp d206.1 d206.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.symm.trans
    (e7.trans
    (e8.symm)))))))).trans L2.symm)

/-- The class `n = 39 mod 128` of height 43: 10 parents link the two labels. -/
theorem cls19 (k m : ℕ) (h : 46 + 162*k = 2^43*(39 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(39 + 128*m)) ↔ P (1 + 2^47*(39 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*39 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (774474744572 + 3^26*m) ↔ P (258158248190 + 3^25*m) :=
    link hp 815907549835 8 21 hsrc (Or.inr (Or.inl (by norm_num))) d207 d208 (by norm_num) below
  have e2 : P (2323424233709 + 3^27*m) ↔ P (258158248190 + 3^25*m) :=
    link hp 347727917480491 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d209 d210 (by norm_num) below
  have e3 : P (2323424233709 + 3^27*m) ↔ P (564592088790976 + 3^32*m) :=
    link hp 88118015382100 10 24 hsrc (Or.inl (by norm_num)) d211 d212 (by norm_num) below
  have e4 : P (564592088790976 + 3^32*m) ↔ P (62732454310109 + 3^30*m) :=
    link hp 274747984183378 37 8 hsrc (Or.inr (Or.inr (by norm_num))) d213 d214 (by norm_num) below
  have e5 : P (188197362930316 + 3^31*m) ↔ P (62732454310109 + 3^30*m) :=
    link hp 347727917482075 31 12 hsrc (Or.inr (Or.inl (by norm_num))) d215 d216 (by norm_num) below
  have e6 : P (188197362930316 + 3^31*m) ↔ P (62732454310106 + 3^30*m) :=
    link hp 325627240513618 42 5 hsrc (Or.inr (Or.inr (by norm_num))) d217 d218 (by norm_num) below
  have e7 : P (188197362930310 + 3^31*m) ↔ P (62732454310106 + 3^30*m) :=
    link hp 391193907167323 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d219 d220 (by norm_num) below
  have e8 : P (188197362930310 + 3^31*m) ↔ P (62732454310103 + 3^30*m) :=
    link hp 366330645577810 39 7 hsrc (Or.inr (Or.inr (by norm_num))) d221 d222 (by norm_num) below
  have e9 : P (62732454310103 + 3^30*m) ↔ P (188197362930307 + 3^31*m) :=
    link hp 371328591568978 20 19 hsrc (Or.inr (Or.inr (by norm_num))) d223 d224 (by norm_num) below
  have e10 : P (6970272701123 + 3^28*m) ↔ P (188197362930307 + 3^31*m) :=
    link hp 88118015382091 10 24 hsrc (Or.inr (Or.inl (by norm_num))) d225 d226 (by norm_num) below
  have L10 := lab_odd hp 21 (39 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(39 + 128*m)) ↔ P (774474744572 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(39 + 128*m) = 1223861324753 + 2^7*3^22*m by ring]
    exact arm hp d227.1 d227.2 (by norm_num)
  have L20 := lab_odd hp 23 (39 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(39 + 128*m)) ↔ P (6970272701123 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(39 + 128*m) = 11014751922761 + 2^7*3^24*m by ring]
    exact arm hp d228.1 d228.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6.trans
    (e7.symm.trans
    (e8.trans
    (e9.trans
    (e10.symm)))))))))).trans L2.symm)

/-- The class `n = 103 mod 128` of height 43: 5 parents link the two labels. -/
theorem cls20 (k m : ℕ) (h : 46 + 162*k = 2^43*(103 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(103 + 128*m)) ↔ P (1 + 2^47*(103 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*103 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (75755839213 + 3^23*m) ↔ P (681802552912 + 3^25*m) :=
    link hp 204079632482548 32 10 hsrc (Or.inl (by norm_num)) d229 d230 (by norm_num) below
  have e2 : P (2805771824 + 3^20*m) ↔ P (75755839213 + 3^23*m) :=
    link hp 286663297205620 42 4 hsrc (Or.inl (by norm_num)) d231 d232 (by norm_num) below
  have e3 : P (2045407658734 + 3^26*m) ↔ P (2805771824 + 3^20*m) :=
    link hp 93314875348 32 3 hsrc (Or.inl (by norm_num)) d233 d234 (by norm_num) below
  have e4 : P (2045407658734 + 3^26*m) ↔ P (4473306549650690 + 3^33*m) :=
    link hp 232721938060372 10 24 hsrc (Or.inl (by norm_num)) d235 d236 (by norm_num) below
  have e5 : P (4473306549650690 + 3^33*m) ↔ P (55226006785811 + 3^29*m) :=
    link hp 725616471048274 37 8 hsrc (Or.inr (Or.inr (by norm_num))) d237 d238 (by norm_num) below
  have L10 := lab_odd hp 21 (103 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(103 + 128*m)) ↔ P (681802552912 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(103 + 128*m) = 3232249139729 + 2^7*3^22*m by ring]
    exact arm hp d239.1 d239.2 (by norm_num)
  have L20 := lab_odd hp 23 (103 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(103 + 128*m)) ↔ P (55226006785811 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(103 + 128*m) = 29090242257545 + 2^7*3^24*m by ring]
    exact arm hp d240.1 d240.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4.trans
    (e5))))).trans L2.symm)

/-- The class `n = 119 mod 128` of height 43: 6 parents link the two labels. -/
theorem cls21 (k m : ℕ) (h : 46 + 162*k = 2^43*(119 + 128*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(119 + 128*m)) ↔ P (1 + 2^47*(119 + 128*m)) := by
  have hsrc : 736 + 2592*k = 2^47*119 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (5168189120470319 + 3^33*m) ↔ P (2363140887277 + 3^26*m) :=
    link hp 662387036258395 43 4 hsrc (Or.inr (Or.inl (by norm_num))) d241 d242 (by norm_num) below
  have e2 : P (5168189120470343 + 3^33*m) ↔ P (5168189120470319 + 3^33*m) :=
    link hp 1676667185529067 38 8 hsrc (Or.inr (Or.inl (by norm_num))) d243 d244 (by norm_num) below
  have e3 : P (5168189120470343 + 3^33*m) ↔ P (63804803956424 + 3^29*m) :=
    link hp 596821473755218 27 14 hsrc (Or.inr (Or.inr (by norm_num))) d245 d246 (by norm_num) below
  have e4 : P (63804803956424 + 3^29*m) ↔ P (191414411869274 + 3^30*m) :=
    link hp 671424157974619 24 16 hsrc (Or.inr (Or.inl (by norm_num))) d247 d248 (by norm_num) below
  have e5 : P (574243235607800 + 3^31*m) ↔ P (191414411869274 + 3^30*m) :=
    link hp 795761965006939 29 13 hsrc (Or.inr (Or.inl (by norm_num))) d249 d250 (by norm_num) below
  have e6 : P (574243235607800 + 3^31*m) ↔ P (21268267985474 + 3^28*m) :=
    link hp 745185415790674 40 6 hsrc (Or.inr (Or.inr (by norm_num))) d251 d252 (by norm_num) below
  have L10 := lab_odd hp 21 (119 + 128*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(119 + 128*m)) ↔ P (2363140887277 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(119 + 128*m) = 3734346093473 + 2^7*3^22*m by ring]
    exact arm hp d253.1 d253.2 (by norm_num)
  have L20 := lab_odd hp 23 (119 + 128*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(119 + 128*m)) ↔ P (21268267985474 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(119 + 128*m) = 33609114841241 + 2^7*3^24*m by ring]
    exact arm hp d254.1 d254.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.trans
    (e4.trans
    (e5.symm.trans
    (e6)))))).trans L2.symm)

/-- The class `n = 1 mod 256` of height 43: 2 parents link the two labels. -/
theorem cls22 (k m : ℕ) (h : 46 + 162*k = 2^43*(1 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(1 + 256*m)) ↔ P (1 + 2^47*(1 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*1 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1103240377 + 3^24*m) ↔ P (268087411610 + 3^29*m) :=
    link hp 15045919507954 28 15 hsrc (Or.inr (Or.inr (by norm_num))) d255 d256 (by norm_num) below
  have e2 : P (9929163392 + 3^26*m) ↔ P (1103240377 + 3^24*m) :=
    link hp 8349416421940 43 5 hsrc (Or.inl (by norm_num)) d257 d258 (by norm_num) below
  have L10 := lab_odd hp 21 (1 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(1 + 256*m)) ↔ P (268087411610 + 3^29*m) := by
    rw [L10, show 2 + 3^22*(1 + 256*m) = 31381059611 + 2^8*3^22*m by ring]
    exact arm hp d259.1 d259.2 (by norm_num)
  have L20 := lab_odd hp 23 (1 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(1 + 256*m)) ↔ P (9929163392 + 3^26*m) := by
    rw [L20, show 2 + 3^24*(1 + 256*m) = 282429536483 + 2^8*3^24*m by ring]
    exact arm hp d260.1 d260.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm)).trans L2.symm)

/-- The class `n = 129 mod 256` of height 43: 3 parents link the two labels. -/
theorem cls23 (k m : ℕ) (h : 46 + 162*k = 2^43*(129 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(129 + 256*m)) ↔ P (1 + 2^47*(129 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*129 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (11527758698017 + 3^28*m) ↔ P (933748454538803 + 3^32*m) :=
    link hp 1293949077553396 29 14 hsrc (Or.inl (by norm_num)) d261 d262 (by norm_num) below
  have e2 : P (933748454538812 + 3^32*m) ↔ P (933748454538803 + 3^32*m) :=
    link hp 431316359184466 29 13 hsrc (Or.inr (Or.inr (by norm_num))) d263 d264 (by norm_num) below
  have e3 : P (933748454538812 + 3^32*m) ↔ P (3842586232670 + 3^27*m) :=
    link hp 460590272234587 18 20 hsrc (Or.inr (Or.inl (by norm_num))) d265 d266 (by norm_num) below
  have L10 := lab_odd hp 21 (129 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(129 + 256*m)) ↔ P (11527758698017 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(129 + 256*m) = 4048156689563 + 2^8*3^22*m by ring]
    exact arm hp d267.1 d267.2 (by norm_num)
  have L20 := lab_odd hp 23 (129 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(129 + 256*m)) ↔ P (3842586232670 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(129 + 256*m) = 36433410206051 + 2^8*3^24*m by ring]
    exact arm hp d268.1 d268.2 (by norm_num)
  exact L1.trans ((e1.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 33 mod 256` of height 43: 4 parents link the two labels. -/
theorem cls24 (k m : ℕ) (h : 46 + 162*k = 2^43*(33 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(33 + 256*m)) ↔ P (1 + 2^47*(33 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*33 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (12135644146 + 3^23*m) ↔ P (327662391934 + 3^26*m) :=
    link hp 345191655700 8 21 hsrc (Or.inl (by norm_num)) d269 d270 (by norm_num) below
  have e2 : P (12135644146 + 3^23*m) ↔ P (982987175800 + 3^27*m) :=
    link hp 294231314792692 32 12 hsrc (Or.inl (by norm_num)) d271 d272 (by norm_num) below
  have e3 : P (716597651157956 + 3^33*m) ↔ P (982987175800 + 3^27*m) :=
    link hp 165505114570843 28 14 hsrc (Or.inr (Or.inl (by norm_num))) d273 d274 (by norm_num) below
  have e4 : P (2948961527399 + 3^28*m) ↔ P (716597651157956 + 3^33*m) :=
    link hp 418934821257451 23 18 hsrc (Or.inr (Or.inl (by norm_num))) d275 d276 (by norm_num) below
  have L10 := lab_odd hp 21 (33 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(33 + 256*m)) ↔ P (327662391934 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(33 + 256*m) = 1035574967099 + 2^8*3^22*m by ring]
    exact arm hp d277.1 d277.2 (by norm_num)
  have L20 := lab_odd hp 23 (33 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(33 + 256*m)) ↔ P (2948961527399 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(33 + 256*m) = 9320174703875 + 2^8*3^24*m by ring]
    exact arm hp d278.1 d278.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.symm)))).trans L2.symm)

/-- The class `n = 161 mod 256` of height 43: 10 parents link the two labels. -/
theorem cls25 (k m : ℕ) (h : 46 + 162*k = 2^43*(161 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(161 + 256*m)) ↔ P (1 + 2^47*(161 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*161 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (177621700679 + 3^24*m) ↔ P (4795785918296 + 3^27*m) :=
    link hp 1684116865684 8 21 hsrc (Or.inl (by norm_num)) d279 d280 (by norm_num) below
  have e2 : P (177621700679 + 3^24*m) ↔ P (1598595306098 + 3^26*m) :=
    link hp 2016384066257428 42 6 hsrc (Or.inl (by norm_num)) d281 d282 (by norm_num) below
  have e3 : P (10488383803306505 + 3^34*m) ↔ P (1598595306098 + 3^26*m) :=
    link hp 1701324055904347 37 9 hsrc (Or.inr (Or.inl (by norm_num))) d283 d284 (by norm_num) below
  have e4 : P (10488383803306505 + 3^34*m) ↔ P (388458659381722 + 3^31*m) :=
    link hp 1593192348647506 48 2 hsrc (Or.inr (Or.inr (by norm_num))) d285 d286 (by norm_num) below
  have e5 : P (388458659381722 + 3^31*m) ↔ P (388458659381723 + 3^31*m) :=
    link hp 1724535670459483 18 21 hsrc (Or.inr (Or.inl (by norm_num))) d287 d288 (by norm_num) below
  have e6 : P (43162073264636 + 3^29*m) ↔ P (388458659381723 + 3^31*m) :=
    link hp 1455076971950194 13 24 hsrc (Or.inr (Or.inr (by norm_num))) d289 d290 (by norm_num) below
  have e7 : P (3496127934435521 + 3^33*m) ↔ P (43162073264636 + 3^29*m) :=
    link hp 1435492172169298 32 12 hsrc (Or.inr (Or.inr (by norm_num))) d291 d292 (by norm_num) below
  have e8 : P (3496127934435521 + 3^33*m) ↔ P (388458659381726 + 3^31*m) :=
    link hp 1532920595963995 21 19 hsrc (Or.inr (Or.inl (by norm_num))) d293 d294 (by norm_num) below
  have e9 : P (3496127934435538 + 3^33*m) ↔ P (388458659381726 + 3^31*m) :=
    link hp 1344256044171346 43 5 hsrc (Or.inr (Or.inr (by norm_num))) d295 d296 (by norm_num) below
  have e10 : P (3496127934435538 + 3^33*m) ↔ P (4795785918293 + 3^27*m) :=
    link hp 1435492172169307 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d297 d298 (by norm_num) below
  have L10 := lab_odd hp 21 (161 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(161 + 256*m)) ↔ P (4795785918296 + 3^27*m) := by
    rw [L10, show 2 + 3^22*(161 + 256*m) = 5052350597051 + 2^8*3^22*m by ring]
    exact arm hp d299.1 d299.2 (by norm_num)
  have L20 := lab_odd hp 23 (161 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(161 + 256*m)) ↔ P (4795785918293 + 3^27*m) := by
    rw [L20, show 2 + 3^24*(161 + 256*m) = 45471155373443 + 2^8*3^24*m by ring]
    exact arm hp d300.1 d300.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.trans
    (e3.symm.trans
    (e4.trans
    (e5.trans
    (e6.symm.trans
    (e7.symm.trans
    (e8.trans
    (e9.symm.trans
    (e10)))))))))).trans L2.symm)

/-- The class `n = 81 mod 256` of height 43: 3 parents link the two labels. -/
theorem cls26 (k m : ℕ) (h : 46 + 162*k = 2^43*(81 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(81 + 256*m)) ↔ P (1 + 2^47*(81 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*81 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (586307169129025 + 3^32*m) ↔ P (7238360112713 + 3^28*m) :=
    link hp 450868486864987 44 4 hsrc (Or.inr (Or.inl (by norm_num))) d301 d302 (by norm_num) below
  have e2 : P (195435723043010 + 3^31*m) ↔ P (586307169129025 + 3^32*m) :=
    link hp 1141260857377003 39 8 hsrc (Or.inr (Or.inl (by norm_num))) d303 d304 (by norm_num) below
  have e3 : P (195435723043010 + 3^31*m) ↔ P (7238360112704 + 3^28*m) :=
    link hp 406239826673746 28 14 hsrc (Or.inr (Or.inr (by norm_num))) d305 d306 (by norm_num) below
  have L10 := lab_odd hp 21 (81 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(81 + 256*m)) ↔ P (7238360112713 + 3^28*m) := by
    rw [L10, show 2 + 3^22*(81 + 256*m) = 2541865828331 + 2^8*3^22*m by ring]
    exact arm hp d307.1 d307.2 (by norm_num)
  have L20 := lab_odd hp 23 (81 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(81 + 256*m)) ↔ P (7238360112704 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(81 + 256*m) = 22876792454963 + 2^8*3^24*m by ring]
    exact arm hp d308.1 d308.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3))).trans L2.symm)

/-- The class `n = 49 mod 256` of height 43: 3 parents link the two labels. -/
theorem cls27 (k m : ℕ) (h : 46 + 162*k = 2^43*(49 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(49 + 256*m)) ↔ P (1 + 2^47*(49 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*49 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (354679645522715 + 3^32*m) ↔ P (486529006205 + 3^26*m) :=
    link hp 115065395085403 38 7 hsrc (Or.inr (Or.inl (by norm_num))) d309 d310 (by norm_num) below
  have e2 : P (486529006204 + 3^26*m) ↔ P (354679645522715 + 3^32*m) :=
    link hp 291259281309931 33 11 hsrc (Or.inr (Or.inl (by norm_num))) d311 d312 (by norm_num) below
  have e3 : P (13136283167501 + 3^29*m) ↔ P (486529006204 + 3^26*m) :=
    link hp 327666691473499 30 13 hsrc (Or.inr (Or.inl (by norm_num))) d313 d314 (by norm_num) below
  have L10 := lab_odd hp 21 (49 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(49 + 256*m)) ↔ P (486529006205 + 3^26*m) := by
    rw [L10, show 2 + 3^22*(49 + 256*m) = 1537671920843 + 2^8*3^22*m by ring]
    exact arm hp d315.1 d315.2 (by norm_num)
  have L20 := lab_odd hp 23 (49 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(49 + 256*m)) ↔ P (13136283167501 + 3^29*m) := by
    rw [L20, show 2 + 3^24*(49 + 256*m) = 13839047287571 + 2^8*3^24*m by ring]
    exact arm hp d316.1 d316.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm))).trans L2.symm)

/-- The class `n = 177 mod 256` of height 43: 4 parents link the two labels. -/
theorem cls28 (k m : ℕ) (h : 46 + 162*k = 2^43*(177 + 256*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^43*(177 + 256*m)) ↔ P (1 + 2^47*(177 + 256*m)) := by
  have hsrc : 736 + 2592*k = 2^47*177 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have e1 : P (1757461920371 + 3^26*m) ↔ P (585820640123 + 3^25*m) :=
    link hp 1578149779339819 32 12 hsrc (Or.inr (Or.inl (by norm_num))) d317 d318 (by norm_num) below
  have e2 : P (142354415549821 + 3^30*m) ↔ P (1757461920371 + 3^26*m) :=
    link hp 2627283034570843 47 3 hsrc (Or.inr (Or.inl (by norm_num))) d319 d320 (by norm_num) below
  have e3 : P (3843569219845166 + 3^33*m) ↔ P (142354415549821 + 3^30*m) :=
    link hp 2493866317971538 39 8 hsrc (Or.inr (Or.inr (by norm_num))) d321 d322 (by norm_num) below
  have e4 : P (3843569219845166 + 3^33*m) ↔ P (15817157283314 + 3^28*m) :=
    link hp 2663127752638555 28 15 hsrc (Or.inr (Or.inl (by norm_num))) d323 d324 (by norm_num) below
  have L10 := lab_odd hp 21 (177 + 256*m)
  rw [show 2*21+1 = 43 by norm_num, show 21+1 = 22 by norm_num] at L10
  have L1 : P (1 + 2^43*(177 + 256*m)) ↔ P (585820640123 + 3^25*m) := by
    rw [L10, show 2 + 3^22*(177 + 256*m) = 5554447550795 + 2^8*3^22*m by ring]
    exact arm hp d325.1 d325.2 (by norm_num)
  have L20 := lab_odd hp 23 (177 + 256*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L20
  have L2 : P (1 + 2^47*(177 + 256*m)) ↔ P (15817157283314 + 3^28*m) := by
    rw [L20, show 2 + 3^24*(177 + 256*m) = 49990027957139 + 2^8*3^24*m by ring]
    exact arm hp d326.1 d326.2 (by norm_num)
  exact L1.trans ((e1.symm.trans
    (e2.symm.trans
    (e3.symm.trans
    (e4)))).trans L2.symm)

end CollatzConjecture.ThreeSplit314A43p1
