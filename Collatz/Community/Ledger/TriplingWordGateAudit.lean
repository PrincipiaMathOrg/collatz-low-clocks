import Collatz.Community.Ledger.TriplingClocksEightToElevenWordRows
import Collatz.Community.Ledger.TriplingClocksTwelveFourteenFifteenWordRows
import Collatz.Community.Ledger.TriplingClocksSixteenEighteenNineteenWordRows

namespace CollatzConjecture.TriplingWordGateAudit
open TriplingAffineRoute TriplingTowerForkRoute TriplingUpperClockWordRows
private def stepForm (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

private def follow (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (stepForm afford x op).bind (fun y => follow afford y rest)

private theorem linear (k b t a s J L e f : ℕ) (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v:ℕ => v*k) h']

private theorem test_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) :
    (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff];omega
  simpa [shortcutStep,e] using hp (2*n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep,ite_eq_right odd];omega
  simpa [step] using hp x

private theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (x : Form) (op : ℕ) (y : Form) (hm : stepForm afford x op=some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [stepForm] at hm; subst y
    simpa [value,Nat.mul_add,Nat.mul_assoc] using (double_label hp (a+s*k)).symm
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change P (a+s*k) ↔ P (a/2+s/2*k)
      nth_rw 1 [←eqn];exact double_label hp _
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2*a-1)/3) (2*s/3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9*a-1) (9*s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a+s*k := by omega
      have g := gate (a,s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9*(a+s*k)-1=(9*a-1)+9*s*k by omega]
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a+1)/9) (s/9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a+1)/9) (s/9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a+1)/9+s/9*k := by omega
      have g := gate ((a+1)/9,s/9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9*((a+1)/9+s/9*k)-1=a+s*k by omega]
    · contradiction
  · simp [stepForm] at hm

private theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (word : List ℕ) (x y : Form) (hw : follow afford x word=some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [follow] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [follow] at hw
    cases e : stepForm afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)


private def small (Ab Sb fee : ℕ) (x : Form) : Bool := decide (fee*x.1 < Ab ∧ fee*x.2 ≤ Sb)

private def pay (Ab Sb : ℕ) (x : Form) : Bool := light x && small Ab Sb 1 x

private def finish (Ab Sb den : ℕ) : Option Form → Bool
  | none => false
  | some x => decide (0<x.1) && small Ab Sb den x

private theorem small_sound {Ab Sb fee : ℕ} {x : Form} (h : small Ab Sb fee x=true) (k : ℕ) :
    fee*value x k < Ab+Sb*k := by
  obtain ⟨base,slope⟩ := of_decide_eq_true h
  dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]

private theorem finish_sound {Ab Sb den : ℕ} {o : Option Form}
    (h : finish Ab Sb den o=true) (k : ℕ) :
    ∃ x, o=some x ∧ 0<value x k ∧ den*value x k < Ab+Sb*k := by
  cases o with
  | none => simp [finish] at h
  | some x =>
    simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,rfl,by dsimp [value]; have := h.1; omega,small_sound h.2 k⟩



def away (x : Form) : Bool := decide (¬ Nat.gcd x.2 16384 ∣ x.1)

theorem away_sound {x : Form} (pass : away x=true) (k : ℕ) :
    value x k % 16384 ≠ 0 := by
  have off : ¬ Nat.gcd x.2 16384 ∣ x.1 := of_decide_eq_true pass
  intro hit
  have v := (Nat.gcd_dvd_right x.2 16384).trans (Nat.dvd_of_mod_eq_zero hit)
  exact off ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left x.2 16384) k)).mpr v)

def safePay (A S : ℕ) (x : Form) : Bool := pay A S x && away x

def safePlain (a s F den : ℕ) (word : String) : Bool :=
  finish (F*a) (F*s) den (follow (safePay (F*a) (F*s)) (a,s) (digits word))

def safeFork (a s F den : ℕ) (pre left right : String) : Bool :=
  let fee := safePay (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x (digits w))
  match follow fee (a,s) (digits pre) with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

def safe (F den : ℕ) : Cover → ℕ → ℕ → Bool
  | .word w, a, s => safePlain a s F den w
  | .fork p l r, a, s => safeFork a s F den p l r
  | .two l r, a, s => safe F den l a (2*s) && safe F den r (a+s) (2*s)
  | .three l m r, a, s =>
      safe F den l a (3*s) && safe F den m (a+s) (3*s) && safe F den r (a+2*s) (3*s)

def safeRow (r : Row) : Bool :=
  safe r.factor 38 r.up r.offset (18*3^r.phase) &&
    safe (2^r.depth) 38 r.low r.seed (9*(2*2^r.clock))





private theorem safeFollow_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W V : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (agree : ∀ n, n%16384≠0 → V n=W n) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (safePay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  have both : ((light c && small Ab Sb 1 c) && away c)=true := paid
  obtain ⟨pr,ax⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨lc,sz⟩ := Bool.and_eq_true_iff.mp pr
  have strict : value c k < Ab+Sb*k := by simpa using small_sound sz k
  apply below _ hc hm
  rw [agree _ (away_sound ax k)]
  exact (light_sound hw lc k).trans_lt (strict.trans_le budget)

private theorem safePlain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W V : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (agree : ∀ n, n%16384≠0 → V n=W n) {B a s F den k : ℕ} {w : String}
    (h : safePlain a s F den w=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,safeFollow_label hp hw agree budget below hx⟩

private theorem safeFork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W V : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (agree : ∀ n, n%16384≠0 → V n=W n) {B a s F den k : ℕ}
    {pre wa wb : String}
    (h : safeFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold safeFork at h
  cases hx : follow (safePay (F*a) (F*s)) (a,s) (digits pre) with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := safeFollow_label hp hw agree budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := safeFollow_label hp hw agree budget below hya
    have lb := safeFollow_label hp hw agree budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

theorem safeCover_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W V : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (agree : ∀ n, n%16384≠0 → V n=W n) {B F den : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : Cover) (a s k : ℕ) (h : safe F den t a s=true) (budget : F*(a+s*k) ≤ V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [safe] at h
    exact safePlain_sound hp hw agree h budget below
  | fork p wa wb =>
    simp only [safe] at h
    exact safeFork_sound hp hw agree h budget below
  | two l r hl hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget



namespace Bank1
open TriplingClocksEightToElevenWordRows
private def recoverTable (xs : List Row) (_ : wordProfiles=xs.map (fun r => (r.clock,r.depth,r.phase))) := xs
private def inputRows : List Row := recoverTable _ rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem validOriginal : ∀ r ∈ inputRows, r.Valid := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem allSafe : ∀ r ∈ inputRows, safeRow r=true := by decide +kernel

theorem obtainSafe {g d D : ℕ} (h : (g,d,D) ∈ wordProfiles) :
    ∃ r : Row, (r.clock,r.depth,r.phase)=(g,d,D) ∧ r.Valid ∧ safeRow r=true := by
  change (g,d,D) ∈ inputRows.map (fun r => (r.clock,r.depth,r.phase)) at h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  exact ⟨r,eq,validOriginal r hr,allSafe r hr⟩
end Bank1

namespace Bank2
open TriplingClocksTwelveFourteenFifteenWordRows
private def recoverTable (xs : List Row) (_ : wordProfiles=xs.map (fun r => (r.clock,r.depth,r.phase))) := xs
private def inputRows : List Row := recoverTable _ rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem validOriginal : ∀ r ∈ inputRows, r.Valid := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem allSafe : ∀ r ∈ inputRows, safeRow r=true := by decide +kernel

theorem obtainSafe {g d D : ℕ} (h : (g,d,D) ∈ wordProfiles) :
    ∃ r : Row, (r.clock,r.depth,r.phase)=(g,d,D) ∧ r.Valid ∧ safeRow r=true := by
  change (g,d,D) ∈ inputRows.map (fun r => (r.clock,r.depth,r.phase)) at h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  exact ⟨r,eq,validOriginal r hr,allSafe r hr⟩
end Bank2

namespace Bank3
open TriplingClocksSixteenEighteenNineteenWordRows
private def recoverTable (xs : List Row) (_ : wordProfiles=xs.map (fun r => (r.clock,r.depth,r.phase))) := xs
private def inputRows : List Row := recoverTable _ rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem validOriginal : ∀ r ∈ inputRows, r.Valid := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem allSafe : ∀ r ∈ inputRows, safeRow r=true := by decide +kernel

theorem obtainSafe {g d D : ℕ} (h : (g,d,D) ∈ wordProfiles) :
    ∃ r : Row, (r.clock,r.depth,r.phase)=(g,d,D) ∧ r.Valid ∧ safeRow r=true := by
  change (g,d,D) ∈ inputRows.map (fun r => (r.clock,r.depth,r.phase)) at h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  exact ⟨r,eq,validOriginal r hr,allSafe r hr⟩
end Bank3


private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem odd_mod (G w : ℕ) (hw : w%2=1) : (1+G*w)%(2*G)=(1+G)%(2*G) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=2*t+1 := ⟨w/2,by omega⟩
  rw [show 1+G*(2*t+1)=(1+G)+(2*G)*t by ring, Nat.add_mul_mod_self_left]

private theorem cofactor_form {T G seed v0 k v : ℕ} (hG : 0<G) (r₂ : T*seed=1+G*v0)
    (physical : T*(seed+9*(2*G)*k)=1+G*v) : v=v0+18*T*k := by
  have e1 : T*(seed+9*(2*G)*k)=T*seed+G*(18*T*k) := by ring
  have e2 : G*(v0+18*T*k)=G*v0+G*(18*T*k) := by ring
  rw [e1, r₂] at physical
  have key : G*v=G*(v0+18*T*k) := by omega
  exact Nat.eq_of_mul_eq_mul_left hG key

private theorem upper_budget {F v0 s E seed m k : ℕ} (fa : F*v0 ≤ E*seed) (fs : F*s ≤ E*m) :
    F*(v0+s*k) ≤ E*(seed+m*k) := by
  have b1 : F*(v0+s*k)=F*v0+F*s*k := by ring
  have b2 : F*s*k ≤ E*m*k := Nat.mul_le_mul_right k fs
  have b3 : E*(seed+m*k)=E*seed+E*m*k := by ring
  omega


private theorem coreAudited {P : ℕ → Prop} {W V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (awayWeight : ∀ n, n%16384≠0 → V n=W n)
    (floor : ∀ n, n≤V n)
    {g d D seed v0 F u v : ℕ} {up low : Cover}
    (clock : 2≤g) (positive : 0<seed) (small : seed<9*(2*2^g))
    (r₂ : 3^D*seed=1+2^g*v0) (vodd : v0%2=1)
    (g₂ : Nat.gcd (2*2^g) (3^D)=1) (r₉ : (2^d*seed)%9=1) (g₉ : Nat.gcd 9 (2^d)=1)
    (actual : D=d+2 ∨ D=d+3)
    (fa : F*v0 ≤ 2^d*seed) (fs : F*(18*3^D) ≤ 2^d*(9*(2*2^g)))
    (passUp : safe F 38 up v0 (18*3^D)=true)
    (passLow : safe (2^d) 38 low seed (9*(2*2^g))=true)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith V P (2^d*u))
    (interval : ∀ n, 0 < n → 38*n < V (2^d*u) → (P n ↔ P 1)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have h₂ : 3^D*u ≡ 3^D*seed [MOD 2*2^g] := by
    change (3^D*u)%(2*2^g) = (3^D*seed)%(2*2^g)
    rw [physical, r₂, odd_mod _ _ (Nat.odd_iff.mp hv), odd_mod _ _ vodd]
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by positivity : 0<2*2^g) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*seed [MOD 9] := by
    change (2^d*u)%9 = (2^d*seed)%9
    rw [adm, r₉]
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have cop : Nat.Coprime 9 (2*2^g) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right g (by decide))
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hu₉,hu₂⟩
  change u%(9*(2*2^g)) = seed%(9*(2*2^g)) at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : seed+9*(2*2^g)*(u/(9*(2*2^g))) = u := by
    rw [← congruence, Nat.mod_add_div]
  obtain ⟨k,rfl⟩ : ∃ k, u=seed+9*(2*2^g)*k := ⟨u/(9*(2*2^g)),raw.symm⟩
  have hu : 0<seed+9*(2*2^g)*k := Nat.add_pos_left positive _
  have vform := cofactor_form (Nat.pow_pos (by decide) : 0<2^g) r₂ physical
  subst vform
  have rank := floor (2^d*(seed+9*(2*2^g)*k))
  have upBudget : F*(v0+18*3^D*k) ≤ V (2^d*(seed+9*(2*2^g)*k)) :=
    (upper_budget fa fs).trans rank
  obtain ⟨y,yPos,yFee,yLab⟩ := safeCover_sound hp hw awayWeight below up v0 (18*3^D) k passUp upBudget
  have yPay := interval y yPos
    (yFee.trans_le upBudget)
  obtain ⟨z,zPos,zFee,zLab⟩ := safeCover_sound hp hw awayWeight below low seed (9*(2*2^g)) k passLow rank
  have zPay := interval z zPos (zFee.trans_le rank)
  have lowArm : P (2^d*(seed+9*(2*2^g)*k)) ↔ P 1 := (strip hp d _).trans (zLab.trans zPay)
  have upper := triplingUpperHalving_upperLabel hp hu clock actual physical
  exact lowArm.trans (upper.trans (yLab.trans yPay)).symm


theorem rowAgreementAtRank {P : ℕ → Prop} {W V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (awayWeight : ∀ n, n%16384≠0 → V n=W n) (floor : ∀ n, n≤V n)
    {r : Row} (valid : r.Valid) (audited : safeRow r=true) {u v : ℕ}
    (adm : (2^r.depth*u)%9=1) (odd : Odd v) (physical : 3^r.phase*u=1+2^r.clock*v)
    (below : TriplingAgreementBelowWith V P (2^r.depth*u))
    (interval : ∀ n, 0 < n → 38*n < V (2^r.depth*u) → (P n ↔ P 1)) :
    P (2^r.depth*u) ↔ P (9*(2^r.depth*u)-1) := by
  obtain ⟨clock,positive,small,r₂,vodd,g₂,r₉,g₉,actual,fa,fs,_,_⟩ := valid
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp audited
  exact coreAudited hp hw awayWeight floor clock positive small r₂ vodd g₂ r₉ g₉ actual
    fa fs upper lower adm odd physical below interval


/-- Every one of the 293 audited word profiles survives a rank change confined to
multiples of 16384, once the new rank supplies its own interval at the physical parent. -/
theorem auditedProfilesAtRank {P : ℕ → Prop} {W V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (awayWeight : ∀ n, n%16384≠0 → V n=W n) (floor : ∀ n, n≤V n)
    {g d D u v : ℕ}
    (profile : (g,d,D) ∈ TriplingClocksEightToElevenWordRows.wordProfiles ∨
      (g,d,D) ∈ TriplingClocksTwelveFourteenFifteenWordRows.wordProfiles ∨
      (g,d,D) ∈ TriplingClocksSixteenEighteenNineteenWordRows.wordProfiles)
    (adm : (2^d*u)%9=1) (odd : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith V P (2^d*u))
    (interval : ∀ n, 0 < n → 38*n < V (2^d*u) → (P n ↔ P 1)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have cert : ∃ r : Row, (r.clock,r.depth,r.phase)=(g,d,D) ∧ r.Valid ∧ safeRow r=true := by
    rcases profile with h|h|h
    · exact Bank1.obtainSafe h
    · exact Bank2.obtainSafe h
    · exact Bank3.obtainSafe h
  obtain ⟨r,eq,hv,hs⟩ := cert
  cases eq
  exact rowAgreementAtRank hp hw awayWeight floor hv hs adm odd physical below interval
#print axioms auditedProfilesAtRank

end CollatzConjecture.TriplingWordGateAudit
