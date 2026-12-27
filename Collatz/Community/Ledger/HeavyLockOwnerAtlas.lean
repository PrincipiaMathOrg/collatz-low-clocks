import Mathlib.Data.Nat.GCD.Basic
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Row314FootData000
import Collatz.Community.Ledger.Row314FootData001
import Collatz.Community.Ledger.Row314FootData002
import Collatz.Community.Ledger.Row314FootData003
import Collatz.Community.Ledger.Row314FootData004
import Collatz.Community.Ledger.Row314FootData005
import Collatz.Community.Ledger.Row314FootData006
import Collatz.Community.Ledger.Row314FootData007
import Collatz.Community.Ledger.Row314FootData008
import Collatz.Community.Ledger.Row314FootData009
import Collatz.Community.Ledger.Row314FootData010
import Collatz.Community.Ledger.Row314FootData011
import Collatz.Community.Ledger.Row314FootData012
import Collatz.Community.Ledger.Row314FootData013
import Collatz.Community.Ledger.Row314FootData014
import Collatz.Community.Ledger.Row314FootData015
import Collatz.Community.Ledger.Row314FootData016
import Collatz.Community.Ledger.Row314FootData017
import Collatz.Community.Ledger.Row314FootData018
import Collatz.Community.Ledger.Row314FootData019
import Collatz.Community.Ledger.Row314FootData020
import Collatz.Community.Ledger.Row314FootData021
import Collatz.Community.Ledger.Row314FootData022
import Collatz.Community.Ledger.Row314FootData023
import Collatz.Community.Ledger.Row314FootData024
import Collatz.Community.Ledger.Row314FootData025

namespace CollatzConjecture.HeavyLockOwnerCover
set_option maxRecDepth 10000
inductive Mask where
  | leaf (a m : ℕ)
  | fork (a m : ℕ) (l r : Mask)
def Mask.hit : Mask → ℕ → Bool
  | .leaf a m, b => decide (b%m=a%m)
  | .fork a m l r, b => decide (b%m=a%m) && (l.hit b || r.hit b)
def apart (a m c d : ℕ) := decide (a%(m.gcd d) ≠ c%(m.gcd d))
def Mask.clear : Mask → ℕ → ℕ → Bool
  | .leaf a m, c,d => apart a m c d
  | .fork a m l r, c,d => apart a m c d || (l.clear c d && r.clear c d)
theorem apart_sound {a m c d b : ℕ} (one : b%m=a%m) (two : b%d=c%d) : apart a m c d=false := by
  have h₁:=congrArg (fun x=>x%(m.gcd d)) one
  have h₂:=congrArg (fun x=>x%(m.gcd d)) two
  simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m d)] at h₁
  simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m d)] at h₂
  simp [apart,h₁.symm.trans h₂]
theorem clear_sound (t : Mask) {b c d : ℕ} (h : t.hit b=true) (e : b%d=c%d) : t.clear c d=false := by
  induction t with
  | leaf a m => exact apart_sound (of_decide_eq_true h) e
  | fork a m l r il ir =>
    obtain ⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h
    rw [Mask.clear,apart_sound (of_decide_eq_true h₀) e]
    rcases Bool.or_eq_true_iff.mp h₁ with hl|hr
    · simp [il hl]
    · simp [ir hr]
def cells : Mask := (.fork 18 32 (.fork 50 256 (.fork 50 512 (.fork 50 2048 (.fork 6194 8192 (.leaf 55346 131072) (.leaf 243762 262144)) (.fork 20530 36864 (.fork 57394 73728 (.fork 352306 442368 (.leaf 1237042 1769472) (.leaf 794674 7077888)) (.fork 1163314 1327104 (.leaf 9125938 10616832) (.leaf 18415666 84934656))) (.fork 20530 73728 (.fork 20530 147456 (.fork 1052722 1179648 (.leaf 3412018 3538944) (.leaf 227545138 286654464)) (.leaf 61362226 113246208)) (.fork 241714 884736 (.leaf 1126450 14155776) (.leaf 10858546 21233664))))) (.fork 15922 18432 (.fork 34354 36864 (.fork 34354 663552 (.leaf 1361458 2654208) (.leaf 108193330 339738624)) (.fork 439858 1327104 (.leaf 40252978 42467328) (.leaf 129168946 169869312))) (.fork 605746 1769472 (.leaf 4144690 7077888) (.leaf 12992050 14155776)))) (.fork 306 512 (.fork 818 1024 (.fork 818 2048 (.fork 818 4096 (.fork 9010 16384 (.leaf 140082 524288) (.leaf 58162 1048576)) (.leaf 13095730 21233664)) (.fork 2866 4096 (.leaf 449330 524288) (.fork 2866 8192 (.fork 2866 32768 (.leaf 35634 2097152) (.leaf 98306866 113246208)) (.leaf 1747762 4194304)))) (.fork 18226 147456 (.fork 165682 294912 (.leaf 2819890 3538944) (.leaf 7833394 10616832)) (.leaf 3852082 5308416))) (.fork 4402 9216 (.fork 4402 55296 (.fork 114994 221184 (.fork 336178 442368 (.leaf 2548018 3538944) (.leaf 5644594 14155776)) (.fork 114994 442368 (.leaf 4981042 7077888) (.leaf 2769202 28311552))) (.fork 170290 221184 (.fork 170290 442368 (.leaf 1497394 5308416) (.leaf 116070706 191102976)) (.leaf 686946610 764411904))) (.fork 4402 9216 (.fork 22834 55296 (.fork 78130 110592 (.fork 188722 221184 (.leaf 2842930 5308416) (.fork 2621746 7077888 (.leaf 16777522 21233664) (.leaf 2621746 21233664))) (.leaf 3838258 10616832)) (.fork 465202 7077888 (.leaf 14620978 21233664) (.leaf 465202 21233664))) (.fork 13618 27648 (.fork 41266 55296 (.fork 41266 221184 (.fork 262450 442368 (.leaf 5128498 7077888) (.leaf 14418226 21233664)) (.leaf 926002 42467328)) (.fork 5183794 7077888 (.leaf 19339570 21233664) (.fork 33495346 63700992 (.leaf 160897330 191102976) (.leaf 288299314 573308928)))) (.leaf 50222386 56623104)))))) (.fork 65170 147456 (.leaf 1539730 1769472) (.leaf 507538 2654208)))
def safeForm (c d : ℕ) := cells.clear c d
def Mask.covers : Mask → ℕ → ℕ → Bool
  | .leaf a m, b,d => decide (b%m=a%m ∧ d%m=0)
  | .fork a m l r, b,d => decide (b%m=a%m ∧ d%m=0) && (l.covers b d || r.covers b d)
theorem certified_hit (t : Mask) {a m : ℕ} (c : t.covers a m=true) (n : ℕ) :
    t.hit (a+m*n)=true := by
  have congr (r s : ℕ) (h : decide (a%s=r%s ∧ m%s=0)=true) : decide ((a+m*n)%s=r%s)=true := by
    obtain ⟨ha,hm⟩:=of_decide_eq_true h
    exact decide_eq_true (by simp [Nat.add_mod,Nat.mul_mod,hm,ha])
  induction t with
  | leaf r s => exact congr r s c
  | fork r s l v il iv =>
    obtain ⟨h,tail⟩:=Bool.and_eq_true_iff.mp c
    apply Bool.and_eq_true_iff.mpr
    refine ⟨congr r s h,?_⟩
    rcases Bool.or_eq_true_iff.mp tail with hl|hv
    · exact Bool.or_eq_true_iff.mpr (Or.inl (il hl))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (iv hv))
theorem residue_hit {a m b : ℕ} (ok : cells.covers a m=true) (hm : b%m=a) : cells.hit b=true := by
  have eqn : b=a+m*(b/m) := by rw [←hm]; exact (Nat.mod_add_div b m).symm
  rw [eqn]
  exact certified_hit cells ok _
#print axioms certified_hit
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open ThreeHeightSixGateCertificates
def safeBook (gs : List Gate) := gs.all (fun g=>safeForm g.form.constant g.form.slope)
theorem safe_gate {gs : List Gate} (ok : safeBook gs=true) {g : Gate} (mem : g∈gs)
    {b : ℕ} (h : cells.hit b=true) : b%g.form.slope ≠ g.form.constant%g.form.slope := by
  intro e
  have yes:=List.all_eq_true.mp ok g mem
  have no:=clear_sound cells h e
  change cells.clear g.form.constant g.form.slope=true at yes
  rw [no] at yes
  contradiction
#print axioms safe_gate
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerRows
open HeavyLockOwnerCover
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
abbrev P (t : ℕ) := 82+288*t
def owners : List (ℕ × ℕ) := [(133535694898,195689447424),(148262567986,195689447424),(143367233842,146767085568),(144594473266,146767085568),(65650032946,73383542784),(66263652658,73383542784),(18539610418,73383542784),(19153230130,73383542784),(11932830514,73383542784),(44615918386,73383542784),(41792442418,73383542784),(28225624114,73383542784),(21966676786,24461180928),(657111435058,5283615080448),(3010293761842,5283615080448),(6212684037682,7044820107264),(4910269480498,7044820107264),(353079009586,880602513408),(745276064050,880602513408),(190069477426,220150628352),(103119116338,220150628352),(4204390659634,5283615080448),(3972523030066,5283615080448),(3681346562866,7925422620672),(2637942229810,7925422620672),(337022212402,880602513408),(869823281458,880602513408),(36073656370,220150628352),(938887750450,1320903770112),(1225981154098,1320903770112),(23809024306,36691771392),(217550946610,220150628352),(71397480754,220150628352),(57835293490,73383542784),(17134838578,73383542784),(64140083506,73383542784),(64753703218,73383542784),(47832629554,220150628352),(121829792050,220150628352),(121216172338,220150628352),(195213334834,220150628352),(24918395698,73383542784),(57601483570,73383542784),(7704972082,24461180928),(15926879026,24461180928),(64781060914,73383542784),(24080606002,73383542784),(73491736114,97844723712),(8534640178,97844723712),(485954560306,880602513408),(878151614770,880602513408),(42104461618,220150628352),(318261014578,440301256704),(260294107186,440301256704),(62620100146,293534171136),(193352451634,293534171136),(8770180402,9172942848),(246778569010,293534171136),(51907281202,293534171136),(59413422898,73383542784),(475742266930,880602513408),(312940447282,880602513408),(16874811442,24461180928),(56136022066,1981355655168),(1377039792178,1981355655168),(716587907122,1981355655168),(1156889163826,1981355655168),(496437278770,5944066965504),(4459148589106,5944066965504),(2477792933938,5944066965504),(1817341048882,1981355655168),(276286650418,660451885056),(31780511794,73383542784),(669440818,12230590464),(4780394290,12230590464)]
def On (b : ℕ) := ∃ x∈owners, ∃ k, b=x.1+x.2*k
private theorem check_owner :
    owners.all (fun x=>cells.covers x.1 x.2 && apart x.1 x.2 (P 1007) (288*1728))=true := by decide +kernel
theorem hit {b : ℕ} (src : On b) : cells.hit b=true := by
  obtain ⟨x,mem,k,rfl⟩:=src
  exact certified_hit cells (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check_owner x mem)).1 k
theorem no1007 {b : ℕ} (src : On b) (t : ℕ) : b ≠ P (1007+1728*t) := by
  obtain ⟨x,mem,k,rfl⟩:=src
  intro eqn
  have h:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp check_owner x mem)).2
  have one : (x.1+x.2*k)%x.2=x.1%x.2 := by simp [Nat.add_mod]
  have two : (x.1+x.2*k)%(288*1728)=P 1007%(288*1728) := by rw [eqn]; unfold P; omega
  rw [apart_sound one two] at h
  contradiction
private theorem image0 (n t : ℕ) (h : 21966676786+24461180928*n=P (127+288*t)) :
    cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=507538) (m:=2654208) (by decide +kernel)
  unfold P at *
  omega
private theorem image1 (n t : ℕ) (h : 657111435058+5283615080448*n=P (127+288*t)) :
    cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=1539730) (m:=1769472) (by decide +kernel)
  unfold P at *
  omega
private theorem image2 (n t : ℕ) (h : 3010293761842+5283615080448*n=P (127+288*t)) :
    cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=1539730) (m:=1769472) (by decide +kernel)
  unfold P at *
  omega
def specials : List (ℕ × ℕ) := [(21966676786,24461180928),(657111435058,5283615080448),(3010293761842,5283615080448)]
private theorem test127 : owners.all (fun x=>apart x.1 x.2 (P 127) (288*288) || decide (x∈specials))=true := by decide +kernel
theorem image127 {b : ℕ} (src : On b) (t : ℕ) (eqn : b=P (127+288*t)) :
    cells.hit (P (226+512*t))=true := by
  obtain ⟨x,mem,n,rfl⟩:=src
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test127 x mem) with away|special
  · have h₁ : (x.1+x.2*n)%x.2=x.1%x.2 := by simp [Nat.add_mod]
    have h₂ : (x.1+x.2*n)%(288*288)=P 127%(288*288) := by rw [eqn]; unfold P; omega
    rw [apart_sound h₁ h₂] at away
    contradiction
  · have h:=of_decide_eq_true special
    simp only [specials,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact image0 n t eqn
    · exact image1 n t eqn
    · exact image2 n t eqn
#print axioms hit
#print axioms no1007
#print axioms image127
end CollatzConjecture.HeavyLockOwnerRows
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b81_69 : safeBook b81_69=true := by decide +kernel
theorem clear_b81_28 : safeBook b81_28=true := by decide +kernel
theorem clear_b81_64 : safeBook b81_64=true := by decide +kernel
theorem clear_b81_52 : safeBook b81_52=true := by decide +kernel
theorem clear_b81_53 : safeBook b81_53=true := by decide +kernel
theorem clear_b243_27 : safeBook b243_27=true := by decide +kernel
theorem clear_b243_108 : safeBook b243_108=true := by decide +kernel
theorem clear_b243_189 : safeBook b243_189=true := by decide +kernel
theorem clear_b243_30 : safeBook b243_30=true := by decide +kernel
theorem clear_b243_201 : safeBook b243_201=true := by decide +kernel
theorem clear_b243_66 : safeBook b243_66=true := by decide +kernel
theorem clear_b243_228 : safeBook b243_228=true := by decide +kernel
theorem clear_b243_102 : safeBook b243_102=true := by decide +kernel
theorem clear_b243_51 : safeBook b243_51=true := by decide +kernel
theorem clear_b243_55 : safeBook b243_55=true := by decide +kernel
theorem clear_b243_217 : safeBook b243_217=true := by decide +kernel
theorem clear_b243_22 : safeBook b243_22=true := by decide +kernel
theorem clear_b243_103 : safeBook b243_103=true := by decide +kernel
theorem clear_b243_184 : safeBook b243_184=true := by decide +kernel
theorem clear_b243_130 : safeBook b243_130=true := by decide +kernel
theorem clear_b243_211 : safeBook b243_211=true := by decide +kernel
theorem clear_b243_157 : safeBook b243_157=true := by decide +kernel
theorem clear_b243_97 : safeBook b243_97=true := by decide +kernel
theorem clear_b243_29 : safeBook b243_29=true := by decide +kernel
theorem clear_b243_137 : safeBook b243_137=true := by decide +kernel
theorem clear_b243_119 : safeBook b243_119=true := by decide +kernel
theorem clear_b243_236 : safeBook b243_236=true := by decide +kernel
theorem clear_b243_158 : safeBook b243_158=true := by decide +kernel
theorem clear_b243_239 : safeBook b243_239=true := by decide +kernel
theorem clear_b243_89 : safeBook b243_89=true := by decide +kernel
theorem clear_b243_224 : safeBook b243_224=true := by decide +kernel
theorem clear_b243_206 : safeBook b243_206=true := by decide +kernel
theorem clear_b729_297 : safeBook b729_297=true := by decide +kernel
theorem clear_b729_585 : safeBook b729_585=true := by decide +kernel
theorem clear_b729_408 : safeBook b729_408=true := by decide +kernel
theorem clear_b729_255 : safeBook b729_255=true := by decide +kernel
theorem clear_b729_498 : safeBook b729_498=true := by decide +kernel
theorem clear_b729_93 : safeBook b729_93=true := by decide +kernel
theorem clear_b729_417 : safeBook b729_417=true := by decide +kernel
theorem clear_b729_660 : safeBook b729_660=true := by decide +kernel
theorem clear_b729_399 : safeBook b729_399=true := by decide +kernel
theorem clear_b729_330 : safeBook b729_330=true := by decide +kernel
theorem clear_b729_573 : safeBook b729_573=true := by decide +kernel
theorem clear_b729_177 : safeBook b729_177=true := by decide +kernel
theorem clear_b729_420 : safeBook b729_420=true := by decide +kernel
theorem clear_b729_645 : safeBook b729_645=true := by decide +kernel
theorem clear_b729_82 : safeBook b729_82=true := by decide +kernel
theorem clear_b729_325 : safeBook b729_325=true := by decide +kernel
theorem clear_b729_568 : safeBook b729_568=true := by decide +kernel
theorem clear_b729_85 : safeBook b729_85=true := by decide +kernel
theorem clear_b729_328 : safeBook b729_328=true := by decide +kernel
theorem clear_b729_238 : safeBook b729_238=true := by decide +kernel
theorem clear_b729_481 : safeBook b729_481=true := by decide +kernel
theorem clear_b729_565 : safeBook b729_565=true := by decide +kernel
theorem clear_b729_241 : safeBook b729_241=true := by decide +kernel
theorem clear_b729_218 : safeBook b729_218=true := by decide +kernel
theorem clear_b729_704 : safeBook b729_704=true := by decide +kernel
theorem clear_b729_47 : safeBook b729_47=true := by decide +kernel
theorem clear_b729_128 : safeBook b729_128=true := by decide +kernel
theorem clear_b729_209 : safeBook b729_209=true := by decide +kernel
theorem clear_b729_452 : safeBook b729_452=true := by decide +kernel
theorem clear_b729_74 : safeBook b729_74=true := by decide +kernel
theorem clear_b729_194 : safeBook b729_194=true := by decide +kernel
theorem clear_b729_680 : safeBook b729_680=true := by decide +kernel
theorem clear_b729_383 : safeBook b729_383=true := by decide +kernel
theorem clear_b729_221 : safeBook b729_221=true := by decide +kernel
theorem clear_b729_14 : safeBook b729_14=true := by decide +kernel
theorem clear_b729_251 : safeBook b729_251=true := by decide +kernel
theorem clear_b729_494 : safeBook b729_494=true := by decide +kernel
theorem clear_b729_152 : safeBook b729_152=true := by decide +kernel
theorem clear_b729_269 : safeBook b729_269=true := by decide +kernel
theorem clear_b2187_828 : safeBook b2187_828=true := by decide +kernel
theorem clear_b2187_1368 : safeBook b2187_1368=true := by decide +kernel
theorem clear_b2187_2097 : safeBook b2187_2097=true := by decide +kernel
theorem clear_b2187_1380 : safeBook b2187_1380=true := by decide +kernel
theorem clear_b2187_138 : safeBook b2187_138=true := by decide +kernel
theorem clear_b2187_741 : safeBook b2187_741=true := by decide +kernel
theorem clear_b2187_372 : safeBook b2187_372=true := by decide +kernel
theorem clear_b2187_1830 : safeBook b2187_1830=true := by decide +kernel
theorem clear_b2187_318 : safeBook b2187_318=true := by decide +kernel
theorem clear_b2187_1776 : safeBook b2187_1776=true := by decide +kernel
theorem clear_b2187_1290 : safeBook b2187_1290=true := by decide +kernel
theorem clear_b2187_1572 : safeBook b2187_1572=true := by decide +kernel
theorem clear_b2187_1329 : safeBook b2187_1329=true := by decide +kernel
theorem clear_b2187_15 : safeBook b2187_15=true := by decide +kernel
theorem clear_b2187_744 : safeBook b2187_744=true := by decide +kernel
theorem clear_b2187_1230 : safeBook b2187_1230=true := by decide +kernel
theorem clear_b2187_91 : safeBook b2187_91=true := by decide +kernel
theorem clear_b2187_820 : safeBook b2187_820=true := by decide +kernel
theorem clear_b2187_976 : safeBook b2187_976=true := by decide +kernel
theorem clear_b2187_1705 : safeBook b2187_1705=true := by decide +kernel
theorem clear_b2187_49 : safeBook b2187_49=true := by decide +kernel
theorem clear_b2187_778 : safeBook b2187_778=true := by decide +kernel
theorem clear_b2187_292 : safeBook b2187_292=true := by decide +kernel
theorem clear_b2187_805 : safeBook b2187_805=true := by decide +kernel
theorem clear_b2187_70 : safeBook b2187_70=true := by decide +kernel
theorem clear_b2187_646 : safeBook b2187_646=true := by decide +kernel
theorem clear_b2187_1375 : safeBook b2187_1375=true := by decide +kernel
theorem clear_b2187_2104 : safeBook b2187_2104=true := by decide +kernel
theorem clear_b2187_785 : safeBook b2187_785=true := by decide +kernel
theorem clear_b2187_542 : safeBook b2187_542=true := by decide +kernel
theorem clear_b2187_506 : safeBook b2187_506=true := by decide +kernel
theorem clear_b2187_1964 : safeBook b2187_1964=true := by decide +kernel
theorem clear_b2187_1991 : safeBook b2187_1991=true := by decide +kernel
theorem clear_b2187_1289 : safeBook b2187_1289=true := by decide +kernel
theorem clear_b2187_464 : safeBook b2187_464=true := by decide +kernel
theorem clear_b2187_1922 : safeBook b2187_1922=true := by decide +kernel
theorem clear_b2187_1232 : safeBook b2187_1232=true := by decide +kernel
theorem clear_b2187_1160 : safeBook b2187_1160=true := by decide +kernel
theorem clear_b2187_1889 : safeBook b2187_1889=true := by decide +kernel
theorem clear_b6561_1476 : safeBook b6561_1476=true := by decide +kernel
theorem clear_b6561_1071 : safeBook b6561_1071=true := by decide +kernel
theorem clear_b6561_1800 : safeBook b6561_1800=true := by decide +kernel
theorem clear_b6561_3096 : safeBook b6561_3096=true := by decide +kernel
theorem clear_b6561_423 : safeBook b6561_423=true := by decide +kernel
theorem clear_b6561_2610 : safeBook b6561_2610=true := by decide +kernel
theorem clear_b6561_4797 : safeBook b6561_4797=true := by decide +kernel
theorem clear_b6561_1881 : safeBook b6561_1881=true := by decide +kernel
theorem clear_b6561_2826 : safeBook b6561_2826=true := by decide +kernel
theorem clear_b6561_5013 : safeBook b6561_5013=true := by decide +kernel
theorem clear_b6561_1110 : safeBook b6561_1110=true := by decide +kernel
theorem clear_b6561_5844 : safeBook b6561_5844=true := by decide +kernel
theorem clear_b6561_5466 : safeBook b6561_5466=true := by decide +kernel
theorem clear_b6561_5421 : safeBook b6561_5421=true := by decide +kernel
theorem clear_b6561_561 : safeBook b6561_561=true := by decide +kernel
theorem clear_b6561_4632 : safeBook b6561_4632=true := by decide +kernel
theorem clear_b6561_5361 : safeBook b6561_5361=true := by decide +kernel
theorem clear_b6561_2191 : safeBook b6561_2191=true := by decide +kernel
theorem clear_b6561_3649 : safeBook b6561_3649=true := by decide +kernel
theorem clear_b6561_5836 : safeBook b6561_5836=true := by decide +kernel
theorem clear_b6561_76 : safeBook b6561_76=true := by decide +kernel
theorem clear_b6561_3721 : safeBook b6561_3721=true := by decide +kernel
theorem clear_b6561_5173 : safeBook b6561_5173=true := by decide +kernel
theorem clear_b6561_299 : safeBook b6561_299=true := by decide +kernel
theorem clear_b6561_5402 : safeBook b6561_5402=true := by decide +kernel
theorem clear_b6561_1757 : safeBook b6561_1757=true := by decide +kernel
theorem clear_b6561_3458 : safeBook b6561_3458=true := by decide +kernel
theorem clear_b6561_749 : safeBook b6561_749=true := by decide +kernel
theorem clear_b6561_4934 : safeBook b6561_4934=true := by decide +kernel
theorem clear_b6561_4205 : safeBook b6561_4205=true := by decide +kernel
theorem clear_b6561_2286 : safeBook b6561_2286=true := by decide +kernel
theorem clear_b6561_4473 : safeBook b6561_4473=true := by decide +kernel
theorem clear_b6561_1470 : safeBook b6561_1470=true := by decide +kernel
theorem clear_b6561_987 : safeBook b6561_987=true := by decide +kernel
theorem clear_b6561_1462 : safeBook b6561_1462=true := by decide +kernel
theorem clear_b6561_2986 : safeBook b6561_2986=true := by decide +kernel
theorem clear_b6561_5123 : safeBook b6561_5123=true := by decide +kernel
theorem clear_b27_9 : safeBook b27_9=true := by decide +kernel
theorem clear_b27_13 : safeBook b27_13=true := by decide +kernel
theorem clear_b81_25 : safeBook b81_25=true := by decide +kernel
theorem clear_b81_37 : safeBook b81_37=true := by decide +kernel
theorem clear_b81_42 : safeBook b81_42=true := by decide +kernel
theorem clear_b81_58 : safeBook b81_58=true := by decide +kernel
theorem clear_b81_68 : safeBook b81_68=true := by decide +kernel
theorem clear_b81_80 : safeBook b81_80=true := by decide +kernel
theorem clear_b243_0 : safeBook b243_0=true := by decide +kernel
theorem clear_b243_1 : safeBook b243_1=true := by decide +kernel
theorem clear_b243_3 : safeBook b243_3=true := by decide +kernel
theorem clear_b243_7 : safeBook b243_7=true := by decide +kernel
theorem clear_b243_10 : safeBook b243_10=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b243_11 : safeBook b243_11=true := by decide +kernel
theorem clear_b243_16 : safeBook b243_16=true := by decide +kernel
theorem clear_b243_23 : safeBook b243_23=true := by decide +kernel
theorem clear_b243_31 : safeBook b243_31=true := by decide +kernel
theorem clear_b243_32 : safeBook b243_32=true := by decide +kernel
theorem clear_b243_33 : safeBook b243_33=true := by decide +kernel
theorem clear_b243_38 : safeBook b243_38=true := by decide +kernel
theorem clear_b243_39 : safeBook b243_39=true := by decide +kernel
theorem clear_b243_43 : safeBook b243_43=true := by decide +kernel
theorem clear_b243_44 : safeBook b243_44=true := by decide +kernel
theorem clear_b243_48 : safeBook b243_48=true := by decide +kernel
theorem clear_b243_62 : safeBook b243_62=true := by decide +kernel
theorem clear_b243_77 : safeBook b243_77=true := by decide +kernel
theorem clear_b243_78 : safeBook b243_78=true := by decide +kernel
theorem clear_b243_81 : safeBook b243_81=true := by decide +kernel
theorem clear_b243_83 : safeBook b243_83=true := by decide +kernel
theorem clear_b243_84 : safeBook b243_84=true := by decide +kernel
theorem clear_b243_88 : safeBook b243_88=true := by decide +kernel
theorem clear_b243_95 : safeBook b243_95=true := by decide +kernel
theorem clear_b243_101 : safeBook b243_101=true := by decide +kernel
theorem clear_b243_104 : safeBook b243_104=true := by decide +kernel
theorem clear_b243_107 : safeBook b243_107=true := by decide +kernel
theorem clear_b243_112 : safeBook b243_112=true := by decide +kernel
theorem clear_b243_113 : safeBook b243_113=true := by decide +kernel
theorem clear_b243_125 : safeBook b243_125=true := by decide +kernel
theorem clear_b243_126 : safeBook b243_126=true := by decide +kernel
theorem clear_b243_131 : safeBook b243_131=true := by decide +kernel
theorem clear_b243_136 : safeBook b243_136=true := by decide +kernel
theorem clear_b243_142 : safeBook b243_142=true := by decide +kernel
theorem clear_b243_147 : safeBook b243_147=true := by decide +kernel
theorem clear_b243_162 : safeBook b243_162=true := by decide +kernel
theorem clear_b243_164 : safeBook b243_164=true := by decide +kernel
theorem clear_b243_167 : safeBook b243_167=true := by decide +kernel
theorem clear_b243_169 : safeBook b243_169=true := by decide +kernel
theorem clear_b243_172 : safeBook b243_172=true := by decide +kernel
theorem clear_b243_178 : safeBook b243_178=true := by decide +kernel
theorem clear_b243_182 : safeBook b243_182=true := by decide +kernel
theorem clear_b243_183 : safeBook b243_183=true := by decide +kernel
theorem clear_b243_185 : safeBook b243_185=true := by decide +kernel
theorem clear_b243_193 : safeBook b243_193=true := by decide +kernel
theorem clear_b243_195 : safeBook b243_195=true := by decide +kernel
theorem clear_b243_200 : safeBook b243_200=true := by decide +kernel
theorem clear_b243_205 : safeBook b243_205=true := by decide +kernel
theorem clear_b243_207 : safeBook b243_207=true := by decide +kernel
theorem clear_b243_210 : safeBook b243_210=true := by decide +kernel
theorem clear_b243_212 : safeBook b243_212=true := by decide +kernel
theorem clear_b243_213 : safeBook b243_213=true := by decide +kernel
theorem clear_b243_223 : safeBook b243_223=true := by decide +kernel
theorem clear_b243_234 : safeBook b243_234=true := by decide +kernel
theorem clear_b243_240 : safeBook b243_240=true := by decide +kernel
theorem clear_b729_2 : safeBook b729_2=true := by decide +kernel
theorem clear_b729_6 : safeBook b729_6=true := by decide +kernel
theorem clear_b729_8 : safeBook b729_8=true := by decide +kernel
theorem clear_b729_17 : safeBook b729_17=true := by decide +kernel
theorem clear_b729_26 : safeBook b729_26=true := by decide +kernel
theorem clear_b729_34 : safeBook b729_34=true := by decide +kernel
theorem clear_b729_50 : safeBook b729_50=true := by decide +kernel
theorem clear_b729_54 : safeBook b729_54=true := by decide +kernel
theorem clear_b729_57 : safeBook b729_57=true := by decide +kernel
theorem clear_b729_61 : safeBook b729_61=true := by decide +kernel
theorem clear_b729_71 : safeBook b729_71=true := by decide +kernel
theorem clear_b729_75 : safeBook b729_75=true := by decide +kernel
theorem clear_b729_79 : safeBook b729_79=true := by decide +kernel
theorem clear_b729_87 : safeBook b729_87=true := by decide +kernel
theorem clear_b729_96 : safeBook b729_96=true := by decide +kernel
theorem clear_b729_110 : safeBook b729_110=true := by decide +kernel
theorem clear_b729_111 : safeBook b729_111=true := by decide +kernel
theorem clear_b729_132 : safeBook b729_132=true := by decide +kernel
theorem clear_b729_135 : safeBook b729_135=true := by decide +kernel
theorem clear_b729_140 : safeBook b729_140=true := by decide +kernel
theorem clear_b729_143 : safeBook b729_143=true := by decide +kernel
theorem clear_b729_151 : safeBook b729_151=true := by decide +kernel
theorem clear_b729_153 : safeBook b729_153=true := by decide +kernel
theorem clear_b729_156 : safeBook b729_156=true := by decide +kernel
theorem clear_b729_163 : safeBook b729_163=true := by decide +kernel
theorem clear_b729_165 : safeBook b729_165=true := by decide +kernel
theorem clear_b729_168 : safeBook b729_168=true := by decide +kernel
theorem clear_b729_174 : safeBook b729_174=true := by decide +kernel
theorem clear_b729_176 : safeBook b729_176=true := by decide +kernel
theorem clear_b729_179 : safeBook b729_179=true := by decide +kernel
theorem clear_b729_188 : safeBook b729_188=true := by decide +kernel
theorem clear_b729_192 : safeBook b729_192=true := by decide +kernel
theorem clear_b729_196 : safeBook b729_196=true := by decide +kernel
theorem clear_b729_216 : safeBook b729_216=true := by decide +kernel
theorem clear_b729_232 : safeBook b729_232=true := by decide +kernel
theorem clear_b729_245 : safeBook b729_245=true := by decide +kernel
theorem clear_b729_249 : safeBook b729_249=true := by decide +kernel
theorem clear_b729_257 : safeBook b729_257=true := by decide +kernel
theorem clear_b729_260 : safeBook b729_260=true := by decide +kernel
theorem clear_b729_261 : safeBook b729_261=true := by decide +kernel
theorem clear_b729_264 : safeBook b729_264=true := by decide +kernel
theorem clear_b729_277 : safeBook b729_277=true := by decide +kernel
theorem clear_b729_293 : safeBook b729_293=true := by decide +kernel
theorem clear_b729_300 : safeBook b729_300=true := by decide +kernel
theorem clear_b729_304 : safeBook b729_304=true := by decide +kernel
theorem clear_b729_313 : safeBook b729_313=true := by decide +kernel
theorem clear_b729_314 : safeBook b729_314=true := by decide +kernel
theorem clear_b729_319 : safeBook b729_319=true := by decide +kernel
theorem clear_b729_322 : safeBook b729_322=true := by decide +kernel
theorem clear_b729_334 : safeBook b729_334=true := by decide +kernel
theorem clear_b729_336 : safeBook b729_336=true := by decide +kernel
theorem clear_b729_339 : safeBook b729_339=true := by decide +kernel
theorem clear_b729_353 : safeBook b729_353=true := by decide +kernel
theorem clear_b729_354 : safeBook b729_354=true := by decide +kernel
theorem clear_b729_357 : safeBook b729_357=true := by decide +kernel
theorem clear_b729_378 : safeBook b729_378=true := by decide +kernel
theorem clear_b729_386 : safeBook b729_386=true := by decide +kernel
theorem clear_b729_394 : safeBook b729_394=true := by decide +kernel
theorem clear_b729_395 : safeBook b729_395=true := by decide +kernel
theorem clear_b729_396 : safeBook b729_396=true := by decide +kernel
theorem clear_b729_402 : safeBook b729_402=true := by decide +kernel
theorem clear_b729_403 : safeBook b729_403=true := by decide +kernel
theorem clear_b729_406 : safeBook b729_406=true := by decide +kernel
theorem clear_b729_411 : safeBook b729_411=true := by decide +kernel
theorem clear_b729_419 : safeBook b729_419=true := by decide +kernel
theorem clear_b729_422 : safeBook b729_422=true := by decide +kernel
theorem clear_b729_434 : safeBook b729_434=true := by decide +kernel
theorem clear_b729_435 : safeBook b729_435=true := by decide +kernel
theorem clear_b729_437 : safeBook b729_437=true := by decide +kernel
theorem clear_b729_439 : safeBook b729_439=true := by decide +kernel
theorem clear_b729_459 : safeBook b729_459=true := by decide +kernel
theorem clear_b729_461 : safeBook b729_461=true := by decide +kernel
theorem clear_b729_475 : safeBook b729_475=true := by decide +kernel
theorem clear_b729_480 : safeBook b729_480=true := by decide +kernel
theorem clear_b729_484 : safeBook b729_484=true := by decide +kernel
theorem clear_b729_488 : safeBook b729_488=true := by decide +kernel
theorem clear_b729_500 : safeBook b729_500=true := by decide +kernel
theorem clear_b729_504 : safeBook b729_504=true := by decide +kernel
theorem clear_b729_507 : safeBook b729_507=true := by decide +kernel
theorem clear_b729_512 : safeBook b729_512=true := by decide +kernel
theorem clear_b729_520 : safeBook b729_520=true := by decide +kernel
theorem clear_b729_535 : safeBook b729_535=true := by decide +kernel
theorem clear_b729_536 : safeBook b729_536=true := by decide +kernel
theorem clear_b729_540 : safeBook b729_540=true := by decide +kernel
theorem clear_b729_543 : safeBook b729_543=true := by decide +kernel
theorem clear_b729_547 : safeBook b729_547=true := by decide +kernel
theorem clear_b729_556 : safeBook b729_556=true := by decide +kernel
theorem clear_b729_557 : safeBook b729_557=true := by decide +kernel
theorem clear_b729_562 : safeBook b729_562=true := by decide +kernel
theorem clear_b729_571 : safeBook b729_571=true := by decide +kernel
theorem clear_b729_577 : safeBook b729_577=true := by decide +kernel
theorem clear_b729_579 : safeBook b729_579=true := by decide +kernel
theorem clear_b729_596 : safeBook b729_596=true := by decide +kernel
theorem clear_b729_597 : safeBook b729_597=true := by decide +kernel
theorem clear_b729_606 : safeBook b729_606=true := by decide +kernel
theorem clear_b729_614 : safeBook b729_614=true := by decide +kernel
theorem clear_b729_615 : safeBook b729_615=true := by decide +kernel
theorem clear_b729_618 : safeBook b729_618=true := by decide +kernel
theorem clear_b729_621 : safeBook b729_621=true := by decide +kernel
theorem clear_b729_624 : safeBook b729_624=true := by decide +kernel
theorem clear_b729_626 : safeBook b729_626=true := by decide +kernel
theorem clear_b729_629 : safeBook b729_629=true := by decide +kernel
theorem clear_b729_637 : safeBook b729_637=true := by decide +kernel
theorem clear_b729_638 : safeBook b729_638=true := by decide +kernel
theorem clear_b729_642 : safeBook b729_642=true := by decide +kernel
theorem clear_b729_649 : safeBook b729_649=true := by decide +kernel
theorem clear_b729_654 : safeBook b729_654=true := by decide +kernel
theorem clear_b729_662 : safeBook b729_662=true := by decide +kernel
theorem clear_b729_663 : safeBook b729_663=true := by decide +kernel
theorem clear_b729_665 : safeBook b729_665=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b729_677 : safeBook b729_677=true := by decide +kernel
theorem clear_b729_678 : safeBook b729_678=true := by decide +kernel
theorem clear_b729_682 : safeBook b729_682=true := by decide +kernel
theorem clear_b729_695 : safeBook b729_695=true := by decide +kernel
theorem clear_b729_718 : safeBook b729_718=true := by decide +kernel
theorem clear_b729_723 : safeBook b729_723=true := by decide +kernel
theorem clear_b729_727 : safeBook b729_727=true := by decide +kernel
theorem clear_b2187_12 : safeBook b2187_12=true := by decide +kernel
theorem clear_b2187_18 : safeBook b2187_18=true := by decide +kernel
theorem clear_b2187_20 : safeBook b2187_20=true := by decide +kernel
theorem clear_b2187_114 : safeBook b2187_114=true := by decide +kernel
theorem clear_b2187_129 : safeBook b2187_129=true := by decide +kernel
theorem clear_b2187_159 : safeBook b2187_159=true := by decide +kernel
theorem clear_b2187_237 : safeBook b2187_237=true := by decide +kernel
theorem clear_b2187_247 : safeBook b2187_247=true := by decide +kernel
theorem clear_b2187_363 : safeBook b2187_363=true := by decide +kernel
theorem clear_b2187_371 : safeBook b2187_371=true := by decide +kernel
theorem clear_b2187_375 : safeBook b2187_375=true := by decide +kernel
theorem clear_b2187_381 : safeBook b2187_381=true := by decide +kernel
theorem clear_b2187_490 : safeBook b2187_490=true := by decide +kernel
theorem clear_b2187_503 : safeBook b2187_503=true := by decide +kernel
theorem clear_b2187_533 : safeBook b2187_533=true := by decide +kernel
theorem clear_b2187_582 : safeBook b2187_582=true := by decide +kernel
theorem clear_b2187_651 : safeBook b2187_651=true := by decide +kernel
theorem clear_b2187_674 : safeBook b2187_674=true := by decide +kernel
theorem clear_b2187_707 : safeBook b2187_707=true := by decide +kernel
theorem clear_b2187_733 : safeBook b2187_733=true := by decide +kernel
theorem clear_b2187_747 : safeBook b2187_747=true := by decide +kernel
theorem clear_b2187_867 : safeBook b2187_867=true := by decide +kernel
theorem clear_b2187_888 : safeBook b2187_888=true := by decide +kernel
theorem clear_b2187_966 : safeBook b2187_966=true := by decide +kernel
theorem clear_b2187_1019 : safeBook b2187_1019=true := by decide +kernel
theorem clear_b2187_1101 : safeBook b2187_1101=true := by decide +kernel
theorem clear_b2187_1104 : safeBook b2187_1104=true := by decide +kernel
theorem clear_b2187_1152 : safeBook b2187_1152=true := by decide +kernel
theorem clear_b2187_1193 : safeBook b2187_1193=true := by decide +kernel
theorem clear_b2187_1219 : safeBook b2187_1219=true := by decide +kernel
theorem clear_b2187_1235 : safeBook b2187_1235=true := by decide +kernel
theorem clear_b2187_1262 : safeBook b2187_1262=true := by decide +kernel
theorem clear_b2187_1311 : safeBook b2187_1311=true := by decide +kernel
theorem clear_b2187_1403 : safeBook b2187_1403=true := by decide +kernel
theorem clear_b2187_1431 : safeBook b2187_1431=true := by decide +kernel
theorem clear_b2187_1436 : safeBook b2187_1436=true := by decide +kernel
theorem clear_b2187_1473 : safeBook b2187_1473=true := by decide +kernel
theorem clear_b2187_1507 : safeBook b2187_1507=true := by decide +kernel
theorem clear_b2187_1514 : safeBook b2187_1514=true := by decide +kernel
theorem clear_b2187_1528 : safeBook b2187_1528=true := by decide +kernel
theorem clear_b2187_1549 : safeBook b2187_1549=true := by decide +kernel
theorem clear_b2187_1557 : safeBook b2187_1557=true := by decide +kernel
theorem clear_b2187_1587 : safeBook b2187_1587=true := by decide +kernel
theorem clear_b2187_1596 : safeBook b2187_1596=true := by decide +kernel
theorem clear_b2187_1638 : safeBook b2187_1638=true := by decide +kernel
theorem clear_b2187_1721 : safeBook b2187_1721=true := by decide +kernel
theorem clear_b2187_1748 : safeBook b2187_1748=true := by decide +kernel
theorem clear_b2187_1750 : safeBook b2187_1750=true := by decide +kernel
theorem clear_b2187_1821 : safeBook b2187_1821=true := by decide +kernel
theorem clear_b2187_1829 : safeBook b2187_1829=true := by decide +kernel
theorem clear_b2187_1833 : safeBook b2187_1833=true := by decide +kernel
theorem clear_b2187_1839 : safeBook b2187_1839=true := by decide +kernel
theorem clear_b2187_1948 : safeBook b2187_1948=true := by decide +kernel
theorem clear_b2187_1961 : safeBook b2187_1961=true := by decide +kernel
theorem clear_b2187_2019 : safeBook b2187_2019=true := by decide +kernel
theorem clear_b2187_2040 : safeBook b2187_2040=true := by decide +kernel
theorem clear_b2187_2058 : safeBook b2187_2058=true := by decide +kernel
theorem clear_b2187_2109 : safeBook b2187_2109=true := by decide +kernel
theorem clear_b2187_2132 : safeBook b2187_2132=true := by decide +kernel
theorem clear_b2187_2160 : safeBook b2187_2160=true := by decide +kernel
theorem clear_b2187_2165 : safeBook b2187_2165=true := by decide +kernel
theorem clear_b6561_4 : safeBook b6561_4=true := by decide +kernel
theorem clear_b6561_99 : safeBook b6561_99=true := by decide +kernel
theorem clear_b6561_258 : safeBook b6561_258=true := by decide +kernel
theorem clear_b6561_1021 : safeBook b6561_1021=true := by decide +kernel
theorem clear_b6561_1047 : safeBook b6561_1047=true := by decide +kernel
theorem clear_b6561_1271 : safeBook b6561_1271=true := by decide +kernel
theorem clear_b6561_1534 : safeBook b6561_1534=true := by decide +kernel
theorem clear_b6561_2018 : safeBook b6561_2018=true := by decide +kernel
theorem clear_b6561_2263 : safeBook b6561_2263=true := by decide +kernel
theorem clear_b6561_2445 : safeBook b6561_2445=true := by decide +kernel
theorem clear_b6561_2747 : safeBook b6561_2747=true := by decide +kernel
theorem clear_b6561_2936 : safeBook b6561_2936=true := by decide +kernel
theorem clear_b6561_3174 : safeBook b6561_3174=true := by decide +kernel
theorem clear_b6561_3234 : safeBook b6561_3234=true := by decide +kernel
theorem clear_b6561_3297 : safeBook b6561_3297=true := by decide +kernel
theorem clear_b6561_3663 : safeBook b6561_3663=true := by decide +kernel
theorem clear_b6561_3944 : safeBook b6561_3944=true := by decide +kernel
theorem clear_b6561_3987 : safeBook b6561_3987=true := by decide +kernel
theorem clear_b6561_4378 : safeBook b6561_4378=true := by decide +kernel
theorem clear_b6561_4450 : safeBook b6561_4450=true := by decide +kernel
theorem clear_b6561_4805 : safeBook b6561_4805=true := by decide +kernel
theorem clear_b6561_4935 : safeBook b6561_4935=true := by decide +kernel
theorem clear_b6561_5283 : safeBook b6561_5283=true := by decide +kernel
theorem clear_b6561_5395 : safeBook b6561_5395=true := by decide +kernel
theorem clear_b6561_5484 : safeBook b6561_5484=true := by decide +kernel
theorem clear_b6561_5850 : safeBook b6561_5850=true := by decide +kernel
theorem clear_b6561_6131 : safeBook b6561_6131=true := by decide +kernel
theorem clear_b6561_6374 : safeBook b6561_6374=true := by decide +kernel
theorem clear_b6561_6392 : safeBook b6561_6392=true := by decide +kernel
theorem clear_b81_19 : safeBook b81_19=true := by decide +kernel
theorem clear_b81_46 : safeBook b81_46=true := by decide +kernel
theorem clear_b81_73 : safeBook b81_73=true := by decide +kernel
theorem clear_b243_24 : safeBook b243_24=true := by decide +kernel
theorem clear_b243_41 : safeBook b243_41=true := by decide +kernel
theorem clear_b243_65 : safeBook b243_65=true := by decide +kernel
theorem clear_b243_116 : safeBook b243_116=true := by decide +kernel
theorem clear_b243_122 : safeBook b243_122=true := by decide +kernel
theorem clear_b243_146 : safeBook b243_146=true := by decide +kernel
theorem clear_b243_186 : safeBook b243_186=true := by decide +kernel
theorem clear_b243_197 : safeBook b243_197=true := by decide +kernel
theorem clear_b243_203 : safeBook b243_203=true := by decide +kernel
theorem clear_b243_222 : safeBook b243_222=true := by decide +kernel
theorem clear_b243_227 : safeBook b243_227=true := by decide +kernel
theorem clear_b729_5 : safeBook b729_5=true := by decide +kernel
theorem clear_b729_45 : safeBook b729_45=true := by decide +kernel
theorem clear_b729_59 : safeBook b729_59=true := by decide +kernel
theorem clear_b729_72 : safeBook b729_72=true := by decide +kernel
theorem clear_b729_86 : safeBook b729_86=true := by decide +kernel
theorem clear_b729_92 : safeBook b729_92=true := by decide +kernel
theorem clear_b729_98 : safeBook b729_98=true := by decide +kernel
theorem clear_b729_124 : safeBook b729_124=true := by decide +kernel
theorem clear_b729_155 : safeBook b729_155=true := by decide +kernel
theorem clear_b729_166 : safeBook b729_166=true := by decide +kernel
theorem clear_b729_170 : safeBook b729_170=true := by decide +kernel
theorem clear_b729_173 : safeBook b729_173=true := by decide +kernel
theorem clear_b729_219 : safeBook b729_219=true := by decide +kernel
theorem clear_b729_233 : safeBook b729_233=true := by decide +kernel
theorem clear_b729_248 : safeBook b729_248=true := by decide +kernel
theorem clear_b729_288 : safeBook b729_288=true := by decide +kernel
theorem clear_b729_302 : safeBook b729_302=true := by decide +kernel
theorem clear_b729_315 : safeBook b729_315=true := by decide +kernel
theorem clear_b729_329 : safeBook b729_329=true := by decide +kernel
theorem clear_b729_335 : safeBook b729_335=true := by decide +kernel
theorem clear_b729_341 : safeBook b729_341=true := by decide +kernel
theorem clear_b729_358 : safeBook b729_358=true := by decide +kernel
theorem clear_b729_367 : safeBook b729_367=true := by decide +kernel
theorem clear_b729_398 : safeBook b729_398=true := by decide +kernel
theorem clear_b729_409 : safeBook b729_409=true := by decide +kernel
theorem clear_b729_416 : safeBook b729_416=true := by decide +kernel
theorem clear_b729_462 : safeBook b729_462=true := by decide +kernel
theorem clear_b729_476 : safeBook b729_476=true := by decide +kernel
theorem clear_b729_491 : safeBook b729_491=true := by decide +kernel
theorem clear_b729_531 : safeBook b729_531=true := by decide +kernel
theorem clear_b729_558 : safeBook b729_558=true := by decide +kernel
theorem clear_b729_572 : safeBook b729_572=true := by decide +kernel
theorem clear_b729_578 : safeBook b729_578=true := by decide +kernel
theorem clear_b729_584 : safeBook b729_584=true := by decide +kernel
theorem clear_b729_610 : safeBook b729_610=true := by decide +kernel
theorem clear_b729_641 : safeBook b729_641=true := by decide +kernel
theorem clear_b729_652 : safeBook b729_652=true := by decide +kernel
theorem clear_b729_656 : safeBook b729_656=true := by decide +kernel
theorem clear_b729_659 : safeBook b729_659=true := by decide +kernel
theorem clear_b729_705 : safeBook b729_705=true := by decide +kernel
theorem clear_b729_719 : safeBook b729_719=true := by decide +kernel
theorem clear_b2187_21 : safeBook b2187_21=true := by decide +kernel
theorem clear_b2187_317 : safeBook b2187_317=true := by decide +kernel
theorem clear_b2187_492 : safeBook b2187_492=true := by decide +kernel
theorem clear_b2187_666 : safeBook b2187_666=true := by decide +kernel
theorem clear_b2187_724 : safeBook b2187_724=true := by decide +kernel
theorem clear_b2187_750 : safeBook b2187_750=true := by decide +kernel
theorem clear_b2187_849 : safeBook b2187_849=true := by decide +kernel
theorem clear_b2187_889 : safeBook b2187_889=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b2187_920 : safeBook b2187_920=true := by decide +kernel
theorem clear_b2187_1046 : safeBook b2187_1046=true := by decide +kernel
theorem clear_b2187_1395 : safeBook b2187_1395=true := by decide +kernel
theorem clear_b2187_1453 : safeBook b2187_1453=true := by decide +kernel
theorem clear_b2187_1479 : safeBook b2187_1479=true := by decide +kernel
theorem clear_b2187_1578 : safeBook b2187_1578=true := by decide +kernel
theorem clear_b2187_1618 : safeBook b2187_1618=true := by decide +kernel
theorem clear_b2187_1775 : safeBook b2187_1775=true := by decide +kernel
theorem clear_b2187_1950 : safeBook b2187_1950=true := by decide +kernel
theorem clear_b2187_2124 : safeBook b2187_2124=true := by decide +kernel
theorem clear_b2187_2182 : safeBook b2187_2182=true := by decide +kernel
theorem clear_b6561_263 : safeBook b6561_263=true := by decide +kernel
theorem clear_b6561_290 : safeBook b6561_290=true := by decide +kernel
theorem clear_b6561_342 : safeBook b6561_342=true := by decide +kernel
theorem clear_b6561_600 : safeBook b6561_600=true := by decide +kernel
theorem clear_b6561_843 : safeBook b6561_843=true := by decide +kernel
theorem clear_b6561_858 : safeBook b6561_858=true := by decide +kernel
theorem clear_b6561_1100 : safeBook b6561_1100=true := by decide +kernel
theorem clear_b6561_1617 : safeBook b6561_1617=true := by decide +kernel
theorem clear_b6561_1959 : safeBook b6561_1959=true := by decide +kernel
theorem clear_b6561_2367 : safeBook b6561_2367=true := by decide +kernel
theorem clear_b6561_2450 : safeBook b6561_2450=true := by decide +kernel
theorem clear_b6561_2477 : safeBook b6561_2477=true := by decide +kernel
theorem clear_b6561_2529 : safeBook b6561_2529=true := by decide +kernel
theorem clear_b6561_2787 : safeBook b6561_2787=true := by decide +kernel
theorem clear_b6561_2889 : safeBook b6561_2889=true := by decide +kernel
theorem clear_b6561_3045 : safeBook b6561_3045=true := by decide +kernel
theorem clear_b6561_3287 : safeBook b6561_3287=true := by decide +kernel
theorem clear_b6561_3665 : safeBook b6561_3665=true := by decide +kernel
theorem clear_b6561_4637 : safeBook b6561_4637=true := by decide +kernel
theorem clear_b6561_4664 : safeBook b6561_4664=true := by decide +kernel
theorem clear_b6561_4974 : safeBook b6561_4974=true := by decide +kernel
theorem clear_b6561_5076 : safeBook b6561_5076=true := by decide +kernel
theorem clear_b6561_5217 : safeBook b6561_5217=true := by decide +kernel
theorem clear_b6561_5232 : safeBook b6561_5232=true := by decide +kernel
theorem clear_b6561_5474 : safeBook b6561_5474=true := by decide +kernel
theorem clear_b6561_5852 : safeBook b6561_5852=true := by decide +kernel
theorem clear_b19683_431 : safeBook b19683_431=true := by decide +kernel
theorem clear_b19683_501 : safeBook b19683_501=true := by decide +kernel
theorem clear_b19683_560 : safeBook b19683_560=true := by decide +kernel
theorem clear_b19683_639 : safeBook b19683_639=true := by decide +kernel
theorem clear_b19683_799 : safeBook b19683_799=true := by decide +kernel
theorem clear_b19683_1028 : safeBook b19683_1028=true := by decide +kernel
theorem clear_b19683_1092 : safeBook b19683_1092=true := by decide +kernel
theorem clear_b19683_1695 : safeBook b19683_1695=true := by decide +kernel
theorem clear_b19683_2243 : safeBook b19683_2243=true := by decide +kernel
theorem clear_b19683_2618 : safeBook b19683_2618=true := by decide +kernel
theorem clear_b19683_2748 : safeBook b19683_2748=true := by decide +kernel
theorem clear_b19683_3208 : safeBook b19683_3208=true := by decide +kernel
theorem clear_b19683_3215 : safeBook b19683_3215=true := by decide +kernel
theorem clear_b19683_3258 : safeBook b19683_3258=true := by decide +kernel
theorem clear_b19683_3279 : safeBook b19683_3279=true := by decide +kernel
theorem clear_b19683_3657 : safeBook b19683_3657=true := by decide +kernel
theorem clear_b19683_3882 : safeBook b19683_3882=true := by decide +kernel
theorem clear_b19683_3903 : safeBook b19683_3903=true := by decide +kernel
theorem clear_b19683_4068 : safeBook b19683_4068=true := by decide +kernel
theorem clear_b19683_4430 : safeBook b19683_4430=true := by decide +kernel
theorem clear_b19683_4875 : safeBook b19683_4875=true := by decide +kernel
theorem clear_b19683_5445 : safeBook b19683_5445=true := by decide +kernel
theorem clear_b19683_5645 : safeBook b19683_5645=true := by decide +kernel
theorem clear_b19683_5908 : safeBook b19683_5908=true := by decide +kernel
theorem clear_b19683_6069 : safeBook b19683_6069=true := by decide +kernel
theorem clear_b19683_6174 : safeBook b19683_6174=true := by decide +kernel
theorem clear_b19683_6255 : safeBook b19683_6255=true := by decide +kernel
theorem clear_b19683_6617 : safeBook b19683_6617=true := by decide +kernel
theorem clear_b19683_6992 : safeBook b19683_6992=true := by decide +kernel
theorem clear_b19683_7062 : safeBook b19683_7062=true := by decide +kernel
theorem clear_b19683_7121 : safeBook b19683_7121=true := by decide +kernel
theorem clear_b19683_7200 : safeBook b19683_7200=true := by decide +kernel
theorem clear_b19683_7360 : safeBook b19683_7360=true := by decide +kernel
theorem clear_b19683_7470 : safeBook b19683_7470=true := by decide +kernel
theorem clear_b19683_7589 : safeBook b19683_7589=true := by decide +kernel
theorem clear_b19683_7653 : safeBook b19683_7653=true := by decide +kernel
theorem clear_b19683_8256 : safeBook b19683_8256=true := by decide +kernel
theorem clear_b19683_8277 : safeBook b19683_8277=true := by decide +kernel
theorem clear_b19683_8804 : safeBook b19683_8804=true := by decide +kernel
theorem clear_b19683_9179 : safeBook b19683_9179=true := by decide +kernel
theorem clear_b19683_9249 : safeBook b19683_9249=true := by decide +kernel
theorem clear_b19683_9309 : safeBook b19683_9309=true := by decide +kernel
theorem clear_b19683_9776 : safeBook b19683_9776=true := by decide +kernel
theorem clear_b19683_9840 : safeBook b19683_9840=true := by decide +kernel
theorem clear_b19683_10218 : safeBook b19683_10218=true := by decide +kernel
theorem clear_b19683_10443 : safeBook b19683_10443=true := by decide +kernel
theorem clear_b19683_10464 : safeBook b19683_10464=true := by decide +kernel
theorem clear_b19683_10629 : safeBook b19683_10629=true := by decide +kernel
theorem clear_b19683_10748 : safeBook b19683_10748=true := by decide +kernel
theorem clear_b19683_10991 : safeBook b19683_10991=true := by decide +kernel
theorem clear_b19683_11436 : safeBook b19683_11436=true := by decide +kernel
theorem clear_b19683_12006 : safeBook b19683_12006=true := by decide +kernel
theorem clear_b19683_12206 : safeBook b19683_12206=true := by decide +kernel
theorem clear_b19683_12469 : safeBook b19683_12469=true := by decide +kernel
theorem clear_b19683_12630 : safeBook b19683_12630=true := by decide +kernel
theorem clear_b19683_12735 : safeBook b19683_12735=true := by decide +kernel
theorem clear_b19683_12816 : safeBook b19683_12816=true := by decide +kernel
theorem clear_b19683_13178 : safeBook b19683_13178=true := by decide +kernel
theorem clear_b19683_13553 : safeBook b19683_13553=true := by decide +kernel
theorem clear_b19683_13623 : safeBook b19683_13623=true := by decide +kernel
theorem clear_b19683_13682 : safeBook b19683_13682=true := by decide +kernel
theorem clear_b19683_13921 : safeBook b19683_13921=true := by decide +kernel
theorem clear_b19683_14150 : safeBook b19683_14150=true := by decide +kernel
theorem clear_b19683_14214 : safeBook b19683_14214=true := by decide +kernel
theorem clear_b19683_14817 : safeBook b19683_14817=true := by decide +kernel
theorem clear_b19683_15365 : safeBook b19683_15365=true := by decide +kernel
theorem clear_b19683_15608 : safeBook b19683_15608=true := by decide +kernel
theorem clear_b19683_15740 : safeBook b19683_15740=true := by decide +kernel
theorem clear_b19683_15810 : safeBook b19683_15810=true := by decide +kernel
theorem clear_b19683_15870 : safeBook b19683_15870=true := by decide +kernel
theorem clear_b19683_16337 : safeBook b19683_16337=true := by decide +kernel
theorem clear_b19683_16380 : safeBook b19683_16380=true := by decide +kernel
theorem clear_b19683_16401 : safeBook b19683_16401=true := by decide +kernel
theorem clear_b19683_16779 : safeBook b19683_16779=true := by decide +kernel
theorem clear_b19683_17004 : safeBook b19683_17004=true := by decide +kernel
theorem clear_b19683_17190 : safeBook b19683_17190=true := by decide +kernel
theorem clear_b19683_17552 : safeBook b19683_17552=true := by decide +kernel
theorem clear_b19683_17795 : safeBook b19683_17795=true := by decide +kernel
theorem clear_b19683_17997 : safeBook b19683_17997=true := by decide +kernel
theorem clear_b19683_18567 : safeBook b19683_18567=true := by decide +kernel
theorem clear_b19683_18767 : safeBook b19683_18767=true := by decide +kernel
theorem clear_b19683_19030 : safeBook b19683_19030=true := by decide +kernel
theorem clear_b19683_19191 : safeBook b19683_19191=true := by decide +kernel
theorem clear_b19683_19212 : safeBook b19683_19212=true := by decide +kernel
theorem clear_b19683_19296 : safeBook b19683_19296=true := by decide +kernel
theorem clear_b19683_19377 : safeBook b19683_19377=true := by decide +kernel
theorem clear_b729_35 : safeBook b729_35=true := by decide +kernel
theorem clear_b729_60 : safeBook b729_60=true := by decide +kernel
theorem clear_b729_105 : safeBook b729_105=true := by decide +kernel
theorem clear_b729_141 : safeBook b729_141=true := by decide +kernel
theorem clear_b729_278 : safeBook b729_278=true := by decide +kernel
theorem clear_b729_303 : safeBook b729_303=true := by decide +kernel
theorem clear_b729_348 : safeBook b729_348=true := by decide +kernel
theorem clear_b729_384 : safeBook b729_384=true := by decide +kernel
theorem clear_b729_521 : safeBook b729_521=true := by decide +kernel
theorem clear_b729_546 : safeBook b729_546=true := by decide +kernel
theorem clear_b729_591 : safeBook b729_591=true := by decide +kernel
theorem clear_b729_627 : safeBook b729_627=true := by decide +kernel
theorem clear_b2187_115 : safeBook b2187_115=true := by decide +kernel
theorem clear_b2187_545 : safeBook b2187_545=true := by decide +kernel
theorem clear_b2187_601 : safeBook b2187_601=true := by decide +kernel
theorem clear_b2187_844 : safeBook b2187_844=true := by decide +kernel
theorem clear_b2187_1142 : safeBook b2187_1142=true := by decide +kernel
theorem clear_b2187_1274 : safeBook b2187_1274=true := by decide +kernel
theorem clear_b2187_1330 : safeBook b2187_1330=true := by decide +kernel
theorem clear_b2187_1573 : safeBook b2187_1573=true := by decide +kernel
theorem clear_b2187_2059 : safeBook b2187_2059=true := by decide +kernel
theorem clear_b6561_160 : safeBook b6561_160=true := by decide +kernel
theorem clear_b6561_191 : safeBook b6561_191=true := by decide +kernel
theorem clear_b6561_1649 : safeBook b6561_1649=true := by decide +kernel
theorem clear_b6561_2307 : safeBook b6561_2307=true := by decide +kernel
theorem clear_b6561_2378 : safeBook b6561_2378=true := by decide +kernel
theorem clear_b6561_3408 : safeBook b6561_3408=true := by decide +kernel
theorem clear_b6561_3836 : safeBook b6561_3836=true := by decide +kernel
theorem clear_b6561_4494 : safeBook b6561_4494=true := by decide +kernel
theorem clear_b6561_4534 : safeBook b6561_4534=true := by decide +kernel
theorem clear_b6561_4565 : safeBook b6561_4565=true := by decide +kernel
theorem clear_b6561_5595 : safeBook b6561_5595=true := by decide +kernel
theorem clear_b6561_6023 : safeBook b6561_6023=true := by decide +kernel
theorem clear_b19683_180 : safeBook b19683_180=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b19683_702 : safeBook b19683_702=true := by decide +kernel
theorem clear_b19683_992 : safeBook b19683_992=true := by decide +kernel
theorem clear_b19683_1478 : safeBook b19683_1478=true := by decide +kernel
theorem clear_b19683_3030 : safeBook b19683_3030=true := by decide +kernel
theorem clear_b19683_3804 : safeBook b19683_3804=true := by decide +kernel
theorem clear_b19683_4146 : safeBook b19683_4146=true := by decide +kernel
theorem clear_b19683_4554 : safeBook b19683_4554=true := by decide +kernel
theorem clear_b19683_4716 : safeBook b19683_4716=true := by decide +kernel
theorem clear_b19683_5991 : safeBook b19683_5991=true := by decide +kernel
theorem clear_b19683_6333 : safeBook b19683_6333=true := by decide +kernel
theorem clear_b19683_6741 : safeBook b19683_6741=true := by decide +kernel
theorem clear_b19683_7263 : safeBook b19683_7263=true := by decide +kernel
theorem clear_b19683_7553 : safeBook b19683_7553=true := by decide +kernel
theorem clear_b19683_8039 : safeBook b19683_8039=true := by decide +kernel
theorem clear_b19683_9591 : safeBook b19683_9591=true := by decide +kernel
theorem clear_b19683_10365 : safeBook b19683_10365=true := by decide +kernel
theorem clear_b19683_10707 : safeBook b19683_10707=true := by decide +kernel
theorem clear_b19683_11115 : safeBook b19683_11115=true := by decide +kernel
theorem clear_b19683_11277 : safeBook b19683_11277=true := by decide +kernel
theorem clear_b19683_12552 : safeBook b19683_12552=true := by decide +kernel
theorem clear_b19683_12894 : safeBook b19683_12894=true := by decide +kernel
theorem clear_b19683_13302 : safeBook b19683_13302=true := by decide +kernel
theorem clear_b19683_13824 : safeBook b19683_13824=true := by decide +kernel
theorem clear_b19683_14114 : safeBook b19683_14114=true := by decide +kernel
theorem clear_b19683_16152 : safeBook b19683_16152=true := by decide +kernel
theorem clear_b19683_16301 : safeBook b19683_16301=true := by decide +kernel
theorem clear_b19683_16926 : safeBook b19683_16926=true := by decide +kernel
theorem clear_b19683_17268 : safeBook b19683_17268=true := by decide +kernel
theorem clear_b19683_17676 : safeBook b19683_17676=true := by decide +kernel
theorem clear_b19683_17838 : safeBook b19683_17838=true := by decide +kernel
theorem clear_b19683_18488 : safeBook b19683_18488=true := by decide +kernel
theorem clear_b19683_19113 : safeBook b19683_19113=true := by decide +kernel
theorem clear_b19683_19455 : safeBook b19683_19455=true := by decide +kernel
theorem clear_b59049_56 : safeBook b59049_56=true := by decide +kernel
theorem clear_b59049_909 : safeBook b59049_909=true := by decide +kernel
theorem clear_b59049_1716 : safeBook b59049_1716=true := by decide +kernel
theorem clear_b59049_2000 : safeBook b59049_2000=true := by decide +kernel
theorem clear_b59049_2486 : safeBook b59049_2486=true := by decide +kernel
theorem clear_b59049_2688 : safeBook b59049_2688=true := by decide +kernel
theorem clear_b59049_4187 : safeBook b59049_4187=true := by decide +kernel
theorem clear_b59049_4673 : safeBook b59049_4673=true := by decide +kernel
theorem clear_b59049_6090 : safeBook b59049_6090=true := by decide +kernel
theorem clear_b59049_8561 : safeBook b59049_8561=true := by decide +kernel
theorem clear_b59049_9047 : safeBook b59049_9047=true := by decide +kernel
theorem clear_b59049_9769 : safeBook b59049_9769=true := by decide +kernel
theorem clear_b59049_9819 : safeBook b59049_9819=true := by decide +kernel
theorem clear_b59049_11234 : safeBook b59049_11234=true := by decide +kernel
theorem clear_b59049_12651 : safeBook b59049_12651=true := by decide +kernel
theorem clear_b59049_13761 : safeBook b59049_13761=true := by decide +kernel
theorem clear_b59049_14031 : safeBook b59049_14031=true := by decide +kernel
theorem clear_b59049_14838 : safeBook b59049_14838=true := by decide +kernel
theorem clear_b59049_15122 : safeBook b59049_15122=true := by decide +kernel
theorem clear_b59049_16330 : safeBook b59049_16330=true := by decide +kernel
theorem clear_b59049_17025 : safeBook b59049_17025=true := by decide +kernel
theorem clear_b59049_17309 : safeBook b59049_17309=true := by decide +kernel
theorem clear_b59049_19739 : safeBook b59049_19739=true := by decide +kernel
theorem clear_b59049_20592 : safeBook b59049_20592=true := by decide +kernel
theorem clear_b59049_21399 : safeBook b59049_21399=true := by decide +kernel
theorem clear_b59049_21683 : safeBook b59049_21683=true := by decide +kernel
theorem clear_b59049_22169 : safeBook b59049_22169=true := by decide +kernel
theorem clear_b59049_22371 : safeBook b59049_22371=true := by decide +kernel
theorem clear_b59049_23870 : safeBook b59049_23870=true := by decide +kernel
theorem clear_b59049_24356 : safeBook b59049_24356=true := by decide +kernel
theorem clear_b59049_25773 : safeBook b59049_25773=true := by decide +kernel
theorem clear_b59049_28244 : safeBook b59049_28244=true := by decide +kernel
theorem clear_b59049_28730 : safeBook b59049_28730=true := by decide +kernel
theorem clear_b59049_29452 : safeBook b59049_29452=true := by decide +kernel
theorem clear_b59049_29502 : safeBook b59049_29502=true := by decide +kernel
theorem clear_b59049_30917 : safeBook b59049_30917=true := by decide +kernel
theorem clear_b59049_32334 : safeBook b59049_32334=true := by decide +kernel
theorem clear_b59049_33444 : safeBook b59049_33444=true := by decide +kernel
theorem clear_b59049_33714 : safeBook b59049_33714=true := by decide +kernel
theorem clear_b59049_34521 : safeBook b59049_34521=true := by decide +kernel
theorem clear_b59049_34805 : safeBook b59049_34805=true := by decide +kernel
theorem clear_b59049_36013 : safeBook b59049_36013=true := by decide +kernel
theorem clear_b59049_36708 : safeBook b59049_36708=true := by decide +kernel
theorem clear_b59049_36992 : safeBook b59049_36992=true := by decide +kernel
theorem clear_b59049_39422 : safeBook b59049_39422=true := by decide +kernel
theorem clear_b59049_40275 : safeBook b59049_40275=true := by decide +kernel
theorem clear_b59049_41082 : safeBook b59049_41082=true := by decide +kernel
theorem clear_b59049_41366 : safeBook b59049_41366=true := by decide +kernel
theorem clear_b59049_41852 : safeBook b59049_41852=true := by decide +kernel
theorem clear_b59049_42054 : safeBook b59049_42054=true := by decide +kernel
theorem clear_b59049_43553 : safeBook b59049_43553=true := by decide +kernel
theorem clear_b59049_44039 : safeBook b59049_44039=true := by decide +kernel
theorem clear_b59049_45456 : safeBook b59049_45456=true := by decide +kernel
theorem clear_b59049_47927 : safeBook b59049_47927=true := by decide +kernel
theorem clear_b59049_48413 : safeBook b59049_48413=true := by decide +kernel
theorem clear_b59049_49135 : safeBook b59049_49135=true := by decide +kernel
theorem clear_b59049_49185 : safeBook b59049_49185=true := by decide +kernel
theorem clear_b59049_50600 : safeBook b59049_50600=true := by decide +kernel
theorem clear_b59049_52017 : safeBook b59049_52017=true := by decide +kernel
theorem clear_b59049_53127 : safeBook b59049_53127=true := by decide +kernel
theorem clear_b59049_53397 : safeBook b59049_53397=true := by decide +kernel
theorem clear_b59049_54204 : safeBook b59049_54204=true := by decide +kernel
theorem clear_b59049_54488 : safeBook b59049_54488=true := by decide +kernel
theorem clear_b59049_55696 : safeBook b59049_55696=true := by decide +kernel
theorem clear_b59049_56391 : safeBook b59049_56391=true := by decide +kernel
theorem clear_b59049_56675 : safeBook b59049_56675=true := by decide +kernel
theorem clear_b6561_2003 : safeBook b6561_2003=true := by decide +kernel
theorem clear_b6561_2600 : safeBook b6561_2600=true := by decide +kernel
theorem clear_b6561_4058 : safeBook b6561_4058=true := by decide +kernel
theorem clear_b6561_4787 : safeBook b6561_4787=true := by decide +kernel
theorem clear_b6561_6245 : safeBook b6561_6245=true := by decide +kernel
theorem clear_b6561_6377 : safeBook b6561_6377=true := by decide +kernel
theorem clear_b19683_120 : safeBook b19683_120=true := by decide +kernel
theorem clear_b19683_1221 : safeBook b19683_1221=true := by decide +kernel
theorem clear_b19683_2347 : safeBook b19683_2347=true := by decide +kernel
theorem clear_b19683_6681 : safeBook b19683_6681=true := by decide +kernel
theorem clear_b19683_7782 : safeBook b19683_7782=true := by decide +kernel
theorem clear_b19683_8908 : safeBook b19683_8908=true := by decide +kernel
theorem clear_b19683_13242 : safeBook b19683_13242=true := by decide +kernel
theorem clear_b19683_14343 : safeBook b19683_14343=true := by decide +kernel
theorem clear_b19683_15469 : safeBook b19683_15469=true := by decide +kernel
theorem clear_b59049_3179 : safeBook b59049_3179=true := by decide +kernel
theorem clear_b59049_5366 : safeBook b59049_5366=true := by decide +kernel
theorem clear_b59049_9740 : safeBook b59049_9740=true := by decide +kernel
theorem clear_b59049_11927 : safeBook b59049_11927=true := by decide +kernel
theorem clear_b59049_14600 : safeBook b59049_14600=true := by decide +kernel
theorem clear_b59049_22862 : safeBook b59049_22862=true := by decide +kernel
theorem clear_b59049_25049 : safeBook b59049_25049=true := by decide +kernel
theorem clear_b59049_29423 : safeBook b59049_29423=true := by decide +kernel
theorem clear_b59049_31610 : safeBook b59049_31610=true := by decide +kernel
theorem clear_b59049_34283 : safeBook b59049_34283=true := by decide +kernel
theorem clear_b59049_42545 : safeBook b59049_42545=true := by decide +kernel
theorem clear_b59049_44732 : safeBook b59049_44732=true := by decide +kernel
theorem clear_b59049_49106 : safeBook b59049_49106=true := by decide +kernel
theorem clear_b59049_51293 : safeBook b59049_51293=true := by decide +kernel
theorem clear_b59049_53966 : safeBook b59049_53966=true := by decide +kernel
theorem clear_b19683_413 : safeBook b19683_413=true := by decide +kernel
theorem clear_b19683_10751 : safeBook b19683_10751=true := by decide +kernel
theorem clear_b19683_14993 : safeBook b19683_14993=true := by decide +kernel
theorem clear_b59049_1871 : safeBook b59049_1871=true := by decide +kernel
theorem clear_b59049_4190 : safeBook b59049_4190=true := by decide +kernel
theorem clear_b59049_6974 : safeBook b59049_6974=true := by decide +kernel
theorem clear_b59049_8432 : safeBook b59049_8432=true := by decide +kernel
theorem clear_b59049_13535 : safeBook b59049_13535=true := by decide +kernel
theorem clear_b59049_17312 : safeBook b59049_17312=true := by decide +kernel
theorem clear_b59049_21554 : safeBook b59049_21554=true := by decide +kernel
theorem clear_b59049_23873 : safeBook b59049_23873=true := by decide +kernel
theorem clear_b59049_26657 : safeBook b59049_26657=true := by decide +kernel
theorem clear_b59049_28115 : safeBook b59049_28115=true := by decide +kernel
theorem clear_b59049_33218 : safeBook b59049_33218=true := by decide +kernel
theorem clear_b59049_36995 : safeBook b59049_36995=true := by decide +kernel
theorem clear_b59049_41237 : safeBook b59049_41237=true := by decide +kernel
theorem clear_b59049_43556 : safeBook b59049_43556=true := by decide +kernel
theorem clear_b59049_46340 : safeBook b59049_46340=true := by decide +kernel
theorem clear_b59049_47798 : safeBook b59049_47798=true := by decide +kernel
theorem clear_b59049_56678 : safeBook b59049_56678=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
namespace CollatzConjecture.HeavyLockOwnerCover
open Row314FootRank
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
theorem clear_b59049_52901 : safeBook b59049_52901=true := by decide +kernel
end CollatzConjecture.HeavyLockOwnerCover
