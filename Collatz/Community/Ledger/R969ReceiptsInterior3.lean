-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior3
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_184 (z : Nat) :
    Floor LowDonors (13607006876132059664434 + 14360384937416422588416 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 352014241018) (alpha := 371504185344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_185 (z : Nat) :
    Floor LowDonors (223983652280688988210 + 236384937241422594048 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5794473102) (alpha := 6115295232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_186 (z : Nat) :
    Floor LowDonors (895934609142632960050 + 945539748965690376192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23177892412) (alpha := 24461180928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_187 (z : Nat) :
    Floor LowDonors (145141406678668578934834 + 153177439332441840943104 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3754818570868) (alpha := 3962711310336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_188 (z : Nat) :
    Floor LowDonors (10751215309526779842610 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 278134708952) (alpha := 293534171136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_189 (z : Nat) :
    Floor LowDonors (7167476873019939639346 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 185423139301) (alpha := 195689447424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_190 (z : Nat) :
    Floor LowDonors (1592772638449448800306 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142066) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_191 (z : Nat) :
    Floor LowDonors (4778317915335827935282 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426200) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_192 (z : Nat) :
    Floor LowDonors (43004861238126996377650 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1112538835812) (alpha := 1174136684544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_193 (z : Nat) :
    Floor LowDonors (353949475211561947186 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9156698236) (alpha := 9663676416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_194 (z : Nat) :
    Floor LowDonors (9556635830704051343410 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852402) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_195 (z : Nat) :
    Floor LowDonors (157310877879577628722 + 166020696663385964544 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4069643660) (alpha := 4294967296)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_196 (z : Nat) :
    Floor LowDonors (16989574810131372462130 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515382) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_197 (z : Nat) :
    Floor LowDonors (33979149620256485691442 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030765) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_198 (z : Nat) :
    Floor LowDonors (305812346582219642654770 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7911387276892) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_199 (z : Nat) :
    Floor LowDonors (10067896183782672453682 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194300) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_200 (z : Nat) :
    Floor LowDonors (30203688551335498895410 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582902) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_201 (z : Nat) :
    Floor LowDonors (20135792367559085674546 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_202 (z : Nat) :
    Floor LowDonors (60407377102664738558002 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165805) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_203 (z : Nat) :
    Floor LowDonors (724888525231908011135026 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989671) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_204 (z : Nat) :
    Floor LowDonors (8698662302783097864998962 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 225035015876070) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_205 (z : Nat) :
    Floor LowDonors (17717456870158837042 + 18698417887260966912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 229175936) (alpha := 241864704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_206 (z : Nat) :
    Floor LowDonors (6047558611615713535282 + 6382393305518410039296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 78225386891) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_207 (z : Nat) :
    Floor LowDonors (64507291857213269681458 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 834404126858) (alpha := 880602513408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_208 (z : Nat) :
    Floor LowDonors (14334953746040197424434 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 185423139300) (alpha := 195689447424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_209 (z : Nat) :
    Floor LowDonors (43004861238094919050546 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417904) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_210 (z : Nat) :
    Floor LowDonors (3185545276899215746354 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142065) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_211 (z : Nat) :
    Floor LowDonors (12742181107558353151282 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568266) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_212 (z : Nat) :
    Floor LowDonors (11326383206737142293810 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_213 (z : Nat) :
    Floor LowDonors (90611065653961900893490 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_214 (z : Nat) :
    Floor LowDonors (966518033642548505814322 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_215 (z : Nat) :
    Floor LowDonors (9332652178333813042 + 9849372385059274752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 965745516) (alpha := 1019215872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_216 (z : Nat) :
    Floor LowDonors (755944826452202801458 + 797799163189801254912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 78225386892) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_217 (z : Nat) :
    Floor LowDonors (335975478423151495474 + 354577405862133891072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 34766838618) (alpha := 36691771392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_218 (z : Nat) :
    Floor LowDonors (290282813357336146266418 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30038548566952) (alpha := 31701690482688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_219 (z : Nat) :
    Floor LowDonors (796386319223437969714 + 840479776858391445504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284133) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_220 (z : Nat) :
    Floor LowDonors (76453086645555189041458 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7911387276892) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_221 (z : Nat) :
    Floor LowDonors (22652766413498772932914 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748708) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_222 (z : Nat) :
    Floor LowDonors (30203688551331082848562 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331611) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_223 (z : Nat) :
    Floor LowDonors (20135792367554669627698 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554407) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_224 (z : Nat) :
    Floor LowDonors (40271584735107496069426 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108815) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_225 (z : Nat) :
    Floor LowDonors (1087332787847893125744946 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 112517507938035) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_226 (z : Nat) :
    Floor LowDonors (80543169470213148952882 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217631) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_227 (z : Nat) :
    Floor LowDonors (161086338940424454719794 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435263) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_228 (z : Nat) :
    Floor LowDonors (3023779305791512341298 + 3191196652759205019648 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30903856548) (alpha := 32614907904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_229 (z : Nat) :
    Floor LowDonors (4031705741080804420402 + 4254928870345606692864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142065) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_230 (z : Nat) :
    Floor LowDonors (4778317915325682379570 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723929) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_231 (z : Nat) :
    Floor LowDonors (895934609131664033074 + 945539748965690376192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5794473101) (alpha := 6115295232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_232 (z : Nat) :
    Floor LowDonors (398193159615751374130 + 420239888429195722752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2575321377) (alpha := 2717908992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_233 (z : Nat) :
    Floor LowDonors (32253645928634161546546 + 34039430962764853542912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 208601031713) (alpha := 220150628352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_234 (z : Nat) :
    Floor LowDonors (58991579202616542514 + 62257761248769736704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 381529091) (alpha := 402653184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_235 (z : Nat) :
    Floor LowDonors (14334953746061305824562 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 92711569649) (alpha := 97844723712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_236 (z : Nat) :
    Floor LowDonors (6371090553806703281458 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142065) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_237 (z : Nat) :
    Floor LowDonors (172019444952516893590834 + 181543631801412552228864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1112538835811) (alpha := 1174136684544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_238 (z : Nat) :
    Floor LowDonors (9289050027434886262408498 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 60077097133905) (alpha := 63403380965376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_239 (z : Nat) :
    Floor LowDonors (33979149620206862058802 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_240 (z : Nat) :
    Floor LowDonors (67958299240534397928754 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515381) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_241 (z : Nat) :
    Floor LowDonors (815499590885884761195826 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5274258184593) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_242 (z : Nat) :
    Floor LowDonors (60407377102615114925362 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791449) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_243 (z : Nat) :
    Floor LowDonors (644345355761724391146802 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108814) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_244 (z : Nat) :
    Floor LowDonors (5225090640436396941502258 + 5514387815967906273951744 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 417202063428) (alpha := 440301256704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_245 (z : Nat) :
    Floor LowDonors (688077779814794464192306 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189421) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_246 (z : Nat) :
    Floor LowDonors (3261998363546719746385714 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_247 (z : Nat) :
    Floor LowDonors (16989574810241838622258 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189421) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_248 (z : Nat) :
    Floor LowDonors (61231530942527637556018 + 64621732218373901647872 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 792032042290) (alpha := 835884417024)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_249 (z : Nat) :
    Floor LowDonors (244926123770283925441330 + 258486928873495606591488 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3168128169169) (alpha := 3343537668096)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_250 (z : Nat) :
    Floor LowDonors (78655438936849517362 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1017410913) (alpha := 1073741824)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_251 (z : Nat) :
    Floor LowDonors (6371090553792275942194 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 82410284132) (alpha := 86973087744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_252 (z : Nat) :
    Floor LowDonors (4247393702560459655986 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189421) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_253 (z : Nat) :
    Floor LowDonors (25484362215187860163378 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 329641136535) (alpha := 347892350976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_254 (z : Nat) :
    Floor LowDonors (76453086645524545145650 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409609) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_255 (z : Nat) :
    Floor LowDonors (101937448860770197048114 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1318564546147) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_256 (z : Nat) :
    Floor LowDonors (5033948091888396929842 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_257 (z : Nat) :
    Floor LowDonors (30203688551310102629170 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791449) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_258 (z : Nat) :
    Floor LowDonors (20135792367572344113970 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_259 (z : Nat) :
    Floor LowDonors (543666393923945831598898 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7032344246125) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_260 (z : Nat) :
    Floor LowDonors (120814754205336476322610 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165804) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_261 (z : Nat) :
    Floor LowDonors (80543169470230823439154 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_262 (z : Nat) :
    Floor LowDonors (38226543322541191107634 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27470094709) (alpha := 28991029248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_263 (z : Nat) :
    Floor LowDonors (8698662302783189520782386 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663222) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_264 (z : Nat) :
    Floor LowDonors (5375607654761405060914 + 5673238493794142257152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677236) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_265 (z : Nat) :
    Floor LowDonors (43004861238102554548018 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417904) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_266 (z : Nat) :
    Floor LowDonors (135916598481021377943346 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061530) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_267 (z : Nat) :
    Floor LowDonors (120814754205337430759218 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165804) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_268 (z : Nat) :
    Floor LowDonors (80543169470231777875762 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_269 (z : Nat) :
    Floor LowDonors (241629508410654389409586 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331610) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_270 (z : Nat) :
    Floor LowDonors (188986206612845555506 + 199449790797450313728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1629695559) (alpha := 1719926784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_271 (z : Nat) :
    Floor LowDonors (290282813357312036380978 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123062) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_272 (z : Nat) :
    Floor LowDonors (125990804408563703602 + 132966527198300209152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1629695559) (alpha := 1719926784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_273 (z : Nat) :
    Floor LowDonors (9071337917386769080114 + 9573589958277615058944 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 117338080338) (alpha := 123834728448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_274 (z : Nat) :
    Floor LowDonors (344038889904987005558578 + 363087263602825104457728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4450155343251) (alpha := 4696546738176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_275 (z : Nat) :
    Floor LowDonors (271833196961945610657586 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123062) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_184
end CollatzConjecture.R969ReceiptsInterior3
