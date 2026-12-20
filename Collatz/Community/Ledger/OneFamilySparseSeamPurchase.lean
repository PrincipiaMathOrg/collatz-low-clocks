import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.OneFamilySparseSeamPurchase

open TriplingOneFamilySparseRequests (Q)

def addr (v : ℕ) : ℕ := 97849 + 2^52*v
def buyer (v : ℕ) : ℕ := 1303129738 + 679477248*addr v
def donor (v : ℕ) : ℕ := 434376586 + 226492416*addr v

private theorem parallel_word (h a b p q v : ℕ)
    (head : shortcutStep^[h] a = shortcutStep^[h] b)
    (slope : shortcutSlope h a*p = shortcutSlope h b*q) :
    shortcutStep^[h] (a+2^h*(p*v)) = shortcutStep^[h] (b+2^h*(q*v)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, head, ← Nat.mul_assoc,
    slope, Nat.mul_assoc]

set_option maxRecDepth 8192 in
theorem crossed_lower (v : ℕ) :
    shortcutStep^[10] (buyer v) = shortcutStep^[10] (9*donor v-1) := by
  have left : buyer v = 66487472369290+2^10*(2988372539940947361792*v) := by
    unfold buyer addr
    omega
  have right : 9*donor v-1 = 199462417107929+2^10*(8965117619822842085376*v) := by
    unfold donor addr
    omega
  rw [left,right]
  apply parallel_word <;> decide +kernel

set_option maxRecDepth 8192 in
theorem crossed_upper (v : ℕ) :
    shortcutStep^[75] (9*buyer v-1) = shortcutStep^[75] (donor v) := by
  have left : 9*buyer v-1 = 598387251323609+2^75*(729*v) := by
    unfold buyer addr
    omega
  have right : donor v = 22162490789770+2^75*(27*v) := by
    unfold donor addr
    omega
  rw [left,right]
  apply parallel_word <;> decide +kernel

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h n : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (paid : Q P (donor v)) : Q P (buyer v) := by
  have lo := along inv 10 (buyer v)
  have hi := along inv 75 (9*buyer v-1)
  rw [crossed_lower] at lo
  rw [crossed_upper] at hi
  exact (lo.trans (along inv 10 _).symm).trans
    (paid.symm.trans ((along inv 75 _).trans hi.symm))

open TriplingOneFamilySparseRequests (Q RequestRay sparse_of_request drops sparse_iff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S paperRequests)

private def leftRequest : RequestRay := ⟨954439,497664,1303129738,679477248⟩
private def rightRequest : RequestRay := ⟨954439,497664,434376586,226492416⟩

private def knownBlock := TriplingMersenneSupport.chunks[151]!

-- Each calculation decodes only the 64 rows of one known block.
private theorem leftRequest_mem : leftRequest ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨knownBlock, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

private theorem rightRequest_mem : rightRequest ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨knownBlock, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

def issuer (v : ℕ) : ℕ := 954439 + 497664 * addr v

def Survives (n : ℕ) : Prop := drops n n.size n = false

/-- Numerical exclusion premise for the original table. It mentions only source
occurrences, their finite prefix test and the buyer coordinate. -/
def IssuerCoverage : Prop :=
  ∀ v r, r ∈ paperRequests → ∀ t,
    TriplingOneFamilySparseRequests.parent r t = buyer v →
    Survives (TriplingOneFamilySparseRequests.source r t) →
    TriplingOneFamilySparseRequests.source r t = issuer v

theorem retained_of_source (v : ℕ) (live : Survives (issuer v)) :
    S (buyer v) ∧ S (donor v) := by
  constructor
  · have eq : TriplingOneFamilySparseRequests.parent leftRequest (addr v) = buyer v := rfl
    rw [← eq]
    apply sparse_of_request leftRequest_mem (t := addr v) (by decide)
    · change (1303129738 + 679477248 * addr v) % 144 = 10
      omega
    · exact live
  · have eq : TriplingOneFamilySparseRequests.parent rightRequest (addr v) = donor v := rfl
    rw [← eq]
    apply sparse_of_request rightRequest_mem (t := addr v) (by decide)
    · change (434376586 + 226492416 * addr v) % 144 = 10
      omega
    · exact live

theorem earlier_of_live (v : ℕ) (live : Survives (issuer v)) :
    V (donor v) < V (buyer v) := by
  obtain ⟨hb,hd⟩ := retained_of_source v live
  rw [show V (donor v) = donor v from TriplingOneFamilySparseRequests.rank_at_sparse hd,
      show V (buyer v) = buyer v from TriplingOneFamilySparseRequests.rank_at_sparse hb]
  dsimp [buyer,donor,addr]
  omega

private theorem live_of_retained (cov : IssuerCoverage) {v : ℕ} (hit : S (buyer v)) :
    Survives (issuer v) := by
  obtain ⟨r, mem, t, _, parentEq, _, live⟩ := sparse_iff.mp hit
  have eq := cov v r mem t parentEq live
  rw [←eq]
  exact live

theorem pay_of_live {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (v : ℕ) (live : Survives (issuer v))
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) := by
  apply transport inv v
  apply below (donor v)
  · dsimp [donor,addr]; omega
  · dsimp [donor,addr]; omega
  · exact earlier_of_live v live

/-- A genuine original Step certificate on the source's decidable live subfamily,
without the table-wide exclusion premise. -/
theorem step_on_live : OneFamilyResidual.StepOn
    (fun c => ∃ v, c = buyer v ∧ Survives (issuer v)) := by
  intro P inv c _ _ ray below
  obtain ⟨v,rfl,live⟩ := ray
  exact pay_of_live inv v live below

/-- Once the other compatible sources are excluded, Step holds on the whole ray. -/
theorem step_on_chart (cov : IssuerCoverage) :
    OneFamilyResidual.StepOn (fun c => ∃ v, c = buyer v) := by
  intro P inv c _ kept ray below
  obtain ⟨v,rfl⟩ := ray
  exact pay_of_live inv v (live_of_retained cov kept) below

theorem base_retained : S (buyer 0) ∧ S (donor 0) :=
  retained_of_source 0 (by
    change drops 48696879175 (Nat.size 48696879175) 48696879175 = false
    decide +kernel)


open TriplingShortAncestorResidual (search)

private theorem far_miss (B d x : ℕ)
    (far : 3^d*(B/196609+1) < 2^d*(x+1)) : search B d x = false := by
  induction d generalizing x with
  | zero =>
    change decide (0<x ∧ 196609*x≤B) = false
    simp only [pow_zero, one_mul] at far
    exact decide_eq_false (by omega)
  | succ d ih =>
    have unaff : ¬(0<x ∧ 196609*x≤B) := by
      intro hp
      have le : x+1 ≤ B/196609+1 := by omega
      have bad := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (d+1)) le
      omega
    change (decide (0<x ∧ 196609*x≤B) || search B d (2*x) ||
      (decide (x%3=2) && search B d ((2*x-1)/3))) = false
    have hf : 3*(3^d*(B/196609+1)) < 2^d*(2*(x+1)) := by
      convert far using 1 <;> rw [pow_succ] <;> ring
    have even : 3*(3^d*(B/196609+1)) < 3*(2^d*(2*x+1)) := by
      calc _ < _ := hf
           _ ≤ 2^d*(3*(2*x+1)) := Nat.mul_le_mul_left _ (by omega)
           _ = _ := by ring
    rw [decide_eq_false unaff, ih (2*x) (by omega)]
    by_cases e : x%3=2
    · have odd : 3*(3^d*(B/196609+1)) < 3*(2^d*((2*x-1)/3+1)) := by
        calc _ < _ := hf
             _ = _ := by rw [show 2*(x+1) = 3*((2*x-1)/3+1) by omega]; ring
      rw [ih ((2*x-1)/3) (by omega)]
      simp
    · rw [decide_eq_false e]
      rfl

private def miss (B : ℕ) (d x : ℕ) : Bool :=
  if 3^d*(B/196609+1) < 2^d*(x+1) then true
  else match d with
    | 0 => decide (¬(0<x ∧ 196609*x≤B))
    | t+1 => decide (¬(0<x ∧ 196609*x≤B)) && miss B t (2*x) &&
      (!decide (x%3=2) || miss B t ((2*x-1)/3))

private theorem miss_sound (B d x : ℕ) (ok : miss B d x=true) : search B d x=false := by
  induction d generalizing x with
  | zero =>
    by_cases far : 3^0*(B/196609+1)<2^0*(x+1)
    · exact far_miss _ _ _ far
    · rw [miss, ite_eq_right far] at ok
      change decide (0<x ∧ 196609*x≤B)=false
      exact decide_eq_false (of_decide_eq_true ok)
  | succ d ih =>
    by_cases far : 3^(d+1)*(B/196609+1)<2^(d+1)*(x+1)
    · exact far_miss _ _ _ far
    · rw [miss, ite_eq_right far] at ok
      obtain ⟨both,hi⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨fee,lo⟩ := Bool.and_eq_true_iff.mp both
      change (decide (0<x ∧ 196609*x≤B) || search B d (2*x) ||
        (decide (x%3=2) && search B d ((2*x-1)/3))) = false
      rw [decide_eq_false (of_decide_eq_true fee), ih _ lo]
      by_cases e : x%3=2
      · have yes : miss B d ((2*x-1)/3)=true := by simpa [e] using hi
        rw [ih _ yes]
        simp
      · rw [decide_eq_false e]
        rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem base_residual : TriplingFullHorizonResidual.Residual4 (buyer 0) := by
  let B : ℕ := 66487472369290
  let k : ℕ := 461718558120
  have choice : buyer 0 / 144 = k := by decide +kernel
  have bx : 10+144*k=B := by decide +kernel
  have ub : ResistantTwoBlockNative.forwardCheck B (9*B-1) = false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  have upper : search B (B.log2+1) (9*B-1)=false :=
    miss_sound _ _ _ (by decide +kernel)
  have limited : TriplingSymmetricResidual.clock B = B.log2+1 := by decide +kernel
  have anc := TriplingShortAncestorResidual.reverse_search_eq B (9*B-1)
  rw [upper] at anc
  change TriplingFullHorizonResidual.test4 (buyer 0/144) = false
  rw [choice]
  change (((((_ || _) && (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
      TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1))) ||
      (_ && TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1))) = false
  rw [bx,ub,bank,←anc,limited,upper]
  simp

/-- Removing the purchased chart leaves an exactly equivalent original R4 task.
No extra premise is imposed on P or its original wallet. -/
theorem residual_iff (cov : IssuerCoverage) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
      OneFamilyResidual.StepOn (fun c => TriplingFullHorizonResidual.Residual4 c ∧
        ∀ v, c ≠ buyer v) := by
  constructor
  · intro full P inv c pos kept outer below
    exact full P inv c pos kept outer.1 below
  · intro rest P inv c pos kept guard below
    by_cases ray : ∃ v, c = buyer v
    · exact step_on_chart cov P inv c pos kept ray below
    · exact rest P inv c pos kept ⟨guard,fun v h => ray ⟨v,h⟩⟩ below


theorem base_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer 0)) :
    S (buyer 0) ∧ TriplingFullHorizonResidual.Residual4 (buyer 0) ∧
      V (donor 0) < V (buyer 0) ∧ Q P (buyer 0) := by
  have live : Survives (issuer 0) := by
    change drops 48696879175 (Nat.size 48696879175) 48696879175 = false
    decide +kernel
  exact ⟨base_retained.1,base_residual,earlier_of_live 0 live,pay_of_live inv 0 live below⟩


theorem earlier_at_chart (cov : IssuerCoverage) (v : ℕ) : V (donor v)<V (buyer v) := by
  let (x : ℕ) : Decidable (S x) :=
    inferInstanceAs (Decidable (TriplingOneFamilySparseRequests.sparse Nat.size paperRequests x = true))
  by_cases hit : S (buyer v)
  · exact earlier_of_live _ (live_of_retained cov hit)
  · have cost : V (buyer v) = 9*196609*buyer v := by
      change (if S (buyer v) then _ else _) = _
      exact ite_eq_right hit
    rw [cost]
    change (if S (donor v) then donor v else 9*196609*donor v) < _
    split <;> dsimp [buyer,donor,addr] <;> omega

theorem pay_at_chart (cov : IssuerCoverage) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) := by
  apply transport inv v
  apply below (donor v)
  · dsimp [donor,addr]; omega
  · dsimp [donor,addr]; omega
  · exact earlier_at_chart cov v

private theorem drop_on_orbit (n : ℕ) : ∀ h x : ℕ,
    0 < shortcutStep^[h] x → shortcutStep^[h] x < n →
    TriplingOneFamilySparseRequests.drops n h x = true
  | 0, x, pos, lt => by
    change decide (0 < x ∧ x < n) = true
    exact decide_eq_true ⟨pos,lt⟩
  | h+1, x, pos, lt => by
    change (_ || TriplingOneFamilySparseRequests.drops n h (shortcutStep x)) = true
    apply Bool.or_eq_true_iff.mpr
    right
    apply drop_on_orbit n h (shortcutStep x)
    · simpa only [Function.iterate_succ_apply] using pos
    · simpa only [Function.iterate_succ_apply] using lt

private theorem before_binary_length {h n : ℕ} (time : h ≤ n.size)
    (pos : 0 < shortcutStep^[h] n) (lt : shortcutStep^[h] n < n) :
    TriplingOneFamilySparseRequests.drops n n.size n = true :=
  TriplingOneFamilySparseRequests.drops_mono n _ _ _ time (drop_on_orbit n h n pos lt)

private theorem blocked_ray (h a b d : ℕ)
    (word : (shortcutStep^[h] a,shortcutSlope h a) = (b,d))
    (pos : 0<b) (strict : b<a) (slope : d≤2^h) (k : ℕ)
    (time : h≤(a+2^h*k).size) : ¬Survives (a+2^h*k) := by
  have orbit := (shortcutIterate_add_pow h a k).trans
    (congrArg (fun pair : ℕ × ℕ => pair.1+pair.2*k) word)
  have positive : 0 < b+d*k := Nat.lt_of_lt_of_le pos (Nat.le_add_right ..)
  have smaller : b+d*k < a+2^h*k :=
    Nat.add_lt_add_of_lt_of_le strict (Nat.mul_le_mul_right k slope)
  have drop := before_binary_length (n:=a+2^h*k) (h:=h) time
    (orbit.symm ▸ positive) (orbit.symm ▸ smaller)
  intro live
  exact Bool.noConfusion (drop.symm.trans live)

private theorem blocked_8_39 (k : ℕ) (time : 8≤(39+256*k : ℕ).size) :
    ¬Survives (39+256*k) :=
  blocked_ray 8 39 38 243 (by decide +kernel) (by decide) (by decide) (by decide) k time

private theorem blocked_13_4955 (k : ℕ) (time : 13≤(4955+8192*k : ℕ).size) :
    ¬Survives (4955+8192*k) :=
  blocked_ray 13 4955 3970 6561 (by decide +kernel) (by decide) (by decide) (by decide) k time

private theorem blocked_24_8738119 (k : ℕ) (time : 24≤(8738119+16777216*k : ℕ).size) :
    ¬Survives (8738119+16777216*k) :=
  blocked_ray 24 8738119 7473379 14348907 (by decide +kernel) (by decide) (by decide) (by decide) k time

private theorem blocked_13_1215 (k : ℕ) (time : 13≤(1215+8192*k : ℕ).size) :
    ¬Survives (1215+8192*k) :=
  blocked_ray 13 1215 974 6561 (by decide +kernel) (by decide) (by decide) (by decide) k time

private theorem blocked_21_1687599 (k : ℕ) (time : 21≤(1687599+2097152*k : ℕ).size) :
    ¬Survives (1687599+2097152*k) :=
  blocked_ray 21 1687599 1282969 1594323 (by decide +kernel) (by decide) (by decide) (by decide) k time

private theorem blocked_13_5023 (k : ℕ) (time : 13≤(5023+8192*k : ℕ).size) :
    ¬Survives (5023+8192*k) :=
  blocked_ray 13 5023 4024 6561 (by decide +kernel) (by decide) (by decide) (by decide) k time

private inductive DropClass where
  | c0 | c1 | c2 | c3 | c4 | c5

private def DropClass.bits : DropClass → ℕ
  | .c0 => 8
  | .c1 => 13
  | .c2 => 24
  | .c3 => 13
  | .c4 => 21
  | .c5 => 13

private def DropClass.residue : DropClass → ℕ
  | .c0 => 39
  | .c1 => 4955
  | .c2 => 8738119
  | .c3 => 1215
  | .c4 => 1687599
  | .c5 => 5023

private theorem drop_class (k : DropClass) (m : ℕ)
    (h : k.bits ≤ (k.residue + 2^k.bits * m).size) :
    ¬ Survives (k.residue + 2^k.bits * m) := by
  cases k
  · exact blocked_8_39 m h
  · exact blocked_13_4955 m h
  · exact blocked_24_8738119 m h
  · exact blocked_13_1215 m h
  · exact blocked_21_1687599 m h
  · exact blocked_13_5023 m h

private structure DropCertificate where
  kind : DropClass
  scale : ℤ
  factor : ℤ
  offset : ℤ
  vSlope : ℤ
  tSlope : ℤ

private def witnesses : List DropCertificate :=
  [
   ⟨.c0,16,64,1038866755770,47813960639055157788672,0⟩,
   ⟨.c1,16,6144,3116599782821,143441881917165473366016,-398520⟩,
   ⟨.c1,16,6144,3116599517141,143441881917165473366016,-398520⟩,
   ⟨.c2,16777216,55296,13061,601157982486528,0⟩,
   ⟨.c3,16,2048,1038866675400,47813960639055157788672,-44226⟩,
   ⟨.c3,16,2048,1038866694510,47813960639055157788672,-44226⟩,
   ⟨.c4,16,1087488,2154836898389,99176613669290190569472,-3402⟩,
   ⟨.c4,16,1087488,2154836897633,99176613669290190569472,-3402⟩,
   ⟨.c4,16,1087488,2154836898935,99176613669290190569472,-3402⟩,
   ⟨.c4,16,1087488,2154836897801,99176613669290190569472,-3402⟩,
   ⟨.c5,16,4096,2077729817517,95627921278110315577344,-2391120⟩,
   ⟨.c4,32,77824,77103391133,3548692391179874992128,-729⟩,
   ⟨.c4,32,77824,77103390890,3548692391179874992128,-729⟩,
   ⟨.c4,32,77824,77103391076,3548692391179874992128,-729⟩,
   ⟨.c4,32,77824,77103390833,3548692391179874992128,-729⟩,
   ⟨.c4,32,77824,77103390590,3548692391179874992128,-729⟩]

private def validCertificate (r : RequestRay) (s : DropCertificate) : Bool :=
  let p : ℤ := ((2^s.kind.bits : ℕ) : ℤ)
  decide (s.scale ≠ 0 ∧ s.kind.residue < 2^s.kind.bits ∧
    (s.kind.bits ≤ r.sourceBase.size ∨ s.kind.bits ≤ s.kind.residue.size) ∧
    s.scale * ((r.sourceBase:ℤ) - s.kind.residue - p*s.offset) =
      s.factor * ((r.parentBase:ℤ) - 66487472369290) ∧
    s.scale * ((r.sourceStride:ℤ) - p*s.tSlope) = s.factor * r.parentStride ∧
    s.scale * (-(p*s.vSlope)) = -s.factor * 3060093480899530098475008)

private def rowTest (r : RequestRay) : Bool :=
  let g := Nat.gcd r.parentStride 3060093480899530098475008
  decide (r.parentBase % g ≠ 66487472369290 % g) ||
    (decide (r = leftRequest) || witnesses.any (validCertificate r))

def incidenceCheck : Bool := paperRequests.all rowTest

private theorem item_of_list_check {α : Type} (L : List α) (f : α → Bool) (a : α)
    (bound : L.all f=true) (inside : a ∈ L) : f a=true :=
  List.all_eq_true.mp bound a inside

private theorem residue_of_multiple (a b t g : ℕ) (dvd : b % g = 0) :
    (a+b*t)%g = a%g := by
  rw [Nat.add_mod, Nat.mul_mod, dvd]
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem natural_lift {n a p : ℕ} {z : ℤ} (small : a < p)
    (eq : (n:ℤ) = (a:ℤ) + (p:ℤ)*z) : n = a+p*z.toNat := by
  have hz : 0 ≤ z := by
    by_contra! neg
    have upper : z ≤ -1 := by omega
    have m := mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg p)
    rw [mul_neg_one] at m
    omega
  exact_mod_cast (show (n:ℤ) = (a:ℤ)+(p:ℤ)*(z.toNat:ℤ) by
    rw [Int.toNat_of_nonneg hz]; exact eq)

private theorem reject_certificate {r : RequestRay} {s : DropCertificate} {t v : ℕ}
    (tested : validCertificate r s = true)
    (physical : r.parentBase + r.parentStride*t = 66487472369290+3060093480899530098475008*v) :
    ¬ Survives (r.sourceBase+r.sourceStride*t) := by
  let p := 2^s.kind.bits
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) = true at tested
  obtain ⟨nonzero,small,time,constant,alongT,alongV⟩ := of_decide_eq_true tested
  let z := s.offset + s.vSlope*(v:ℤ) + s.tSlope*(t:ℤ)
  have typed : (r.parentBase:ℤ)+(r.parentStride:ℤ)*(t:ℤ) =
      66487472369290+3060093480899530098475008*(v:ℤ) := by exact_mod_cast physical
  have zero : s.scale * (((r.sourceBase+r.sourceStride*t:ℕ):ℤ) -
      (s.kind.residue:ℤ) - (p:ℤ)*z) = 0 := by
    push_cast
    dsimp only [z,p]
    linear_combination constant + (t:ℤ)*alongT + (v:ℤ)*alongV + s.factor*typed
  have eq := (mul_eq_zero.mp zero).resolve_left nonzero
  have eq' : ((r.sourceBase+r.sourceStride*t:ℕ):ℤ) = (s.kind.residue:ℤ)+(p:ℤ)*z :=
    sub_eq_zero.mp (by simpa only [sub_sub] using eq)
  have repr := natural_lift (n := r.sourceBase+r.sourceStride*t) (z := z) small eq'
  rw [repr]
  apply drop_class s.kind
  rcases time with smallBase|smallResidue
  · apply smallBase.trans (Nat.size_le_size _)
    rw [←repr]
    exact Nat.le_add_right .. 
  · exact smallResidue.trans (Nat.size_le_size (Nat.le_add_right ..))

theorem coverage_of_finite_check (checked : incidenceCheck = true) : IssuerCoverage := by
  intro v r mem t profile live
  have test : rowTest r = true := item_of_list_check paperRequests rowTest r checked mem
  clear checked mem
  let g := Nat.gcd r.parentStride 3060093480899530098475008
  have eq : r.parentBase + r.parentStride*t = 66487472369290+3060093480899530098475008*v := by
    clear live test
    change r.parentBase+r.parentStride*t = _ at profile
    dsimp [buyer,addr] at profile
    omega
  have dr : r.parentStride % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..)
  have dc : 3060093480899530098475008 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have re : r.parentBase % g = 66487472369290 % g :=
    (residue_of_multiple _ _ _ _ dr).symm.trans
      ((congrArg (fun y : ℕ => y % g) eq).trans (residue_of_multiple _ _ _ _ dc))
  change (decide (r.parentBase % g ≠ 66487472369290 % g) ||
    (decide (r = leftRequest) || witnesses.any (validCertificate r))) = true at test
  rcases Bool.or_eq_true_iff.mp test with miss|possible
  · exact False.elim ((of_decide_eq_true miss) re)
  rcases Bool.or_eq_true_iff.mp possible with same|other
  · have id : r = leftRequest := of_decide_eq_true same
    subst r
    clear live eq re dr dc
    change 1303129738+679477248*t = _ at profile
    dsimp [buyer,addr] at profile
    dsimp [TriplingOneFamilySparseRequests.source,leftRequest,issuer,addr]
    omega
  · obtain ⟨s,_,valid⟩ := List.any_eq_true.mp other
    exact False.elim ((reject_certificate valid eq) live)


/-- All co-factors at the untouched original wallet, using one closed numeric input. -/
theorem original_price (checked : incidenceCheck=true) (v : ℕ) :
    V (donor v) < V (buyer v) :=
  earlier_at_chart (coverage_of_finite_check checked) v

theorem original_step (checked : incidenceCheck=true) :
    OneFamilyResidual.StepOn (fun c => ∃ v, c=buyer v) :=
  step_on_chart (coverage_of_finite_check checked)

theorem original_payment (checked : incidenceCheck=true) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) :=
  pay_at_chart (coverage_of_finite_check checked) inv v below

theorem reduced_residual (checked : incidenceCheck=true) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
      OneFamilyResidual.StepOn (fun c => TriplingFullHorizonResidual.Residual4 c ∧
        ∀ v, c ≠ buyer v) :=
  residual_iff (coverage_of_finite_check checked)

end CollatzConjecture.OneFamilySparseSeamPurchase
