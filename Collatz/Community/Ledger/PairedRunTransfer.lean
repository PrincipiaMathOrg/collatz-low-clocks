import Collatz.Ledger.AllOddExitSwitch

/-!
# A smaller unbounded start with two freely mixed run lengths

Each block has two or k+2 odd shortcuts, followed by one even shortcut.
The guard (3^k - 2^k) ∣ 5 * (m+5) is automatic for k = 1, 2.
The new start need not meet the old one. Its later block counts agree.
-/

namespace CollatzConjecture.PairedRunTransfer
open Function

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def D (k : ℕ) := 3 ^ k - 2 ^ k
def A (k : ℕ) := 27 * 3 ^ k - 32 * 2 ^ k

/-- One complete block with j+2 odd departures, then one even departure. -/
def Run (j x z : ℕ) : Prop :=
  AllOddShortcutPrefix (j + 2) x ∧ Even (shortcutStep^[j + 2] x) ∧
    shortcutStep^[j + 3] x = z

def Step (k x z : ℕ) : Prop := Run 0 x z ∨ Run k x z

def Pattern (k m : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ i, Step k (x i) (x (i + 1))

private theorem facts {k : ℕ} (hk : 0 < k) :
    0 < D k ∧ D k + 2 ^ k = 3 ^ k ∧ 3 ^ k ≤ 3 * D k ∧
    17 * D k ≤ A k ∧ A k + 32 * 2 ^ k = 27 * 3 ^ k ∧
    A k + 5 * 3 ^ k = 32 * D k ∧ Nat.Coprime (D k) 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp : 0 < 3 ^ j := by positivity
  have hu : (2 : ℕ) ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) _
  have ho : 3 ^ j % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  unfold D A
  rw [pow_succ, pow_succ]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))

private theorem strip {i j x : ℕ} (h : 2 ^ i ∣ 3 ^ j * x) : 2 ^ i ∣ x :=
  (((by decide : Nat.Coprime 2 3).pow_left i).pow_right j).dvd_of_dvd_mul_left h

private theorem odds {j x z : ℕ} (h : 2 ^ j * (z + 1) = 3 ^ j * (x + 1)) :
    shortcutStep^[j] x = z := by
  have hd : 2 ^ j ∣ x + 1 := strip ⟨z + 1, h.symm⟩
  have e := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one hd)
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j) (e.trans h.symm)
  omega

theorem Run.eq {j x z : ℕ} (h : Run j x z) :
    9 * 3 ^ j * (x + 1) = 4 * 2 ^ j * (2 * z + 1) := by
  have e := shortcutIterate_add_one_of_allOdd h.1
  have he := h.2.2
  rw [show j + 3 = (j+2)+1 by omega, iterate_succ_apply', shortcutStep,
      ite_eq_left h.2.1] at he
  have hp := Nat.even_iff.mp h.2.1
  have hr : shortcutStep^[j+2] x = 2 * z := by omega
  rw [hr, pow_add, pow_add] at e
  nlinarith only [e]

theorem Run.initial {j x z : ℕ} (h : Run j x z) : 4 ∣ x + 5 := by
  have e := shortcutIterate_add_one_of_allOdd h.1
  obtain ⟨t, ht⟩ := strip (show 2 ^ (j + 2) ∣ 3 ^ (j + 2) * (x + 1)
      from ⟨_, e.symm⟩)
  rw [pow_add] at ht
  exact ⟨2^j * t + 1, by nlinarith only [ht]⟩

theorem Step.grows {k x z : ℕ} (h : Step k x z) : x < z := by
  have aux {j : ℕ} (r : Run j x z) : x < z := by
    have p : (2 : ℕ) ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) _
    have e := r.eq
    apply Nat.lt_of_mul_lt_mul_left (a := 8 * 2 ^ j)
    nlinarith only [e, Nat.mul_le_mul_right (x + 1) p, show 0 < (2 : ℕ) ^ j by positivity]
  exact h.elim aux aux

private theorem qstep {j x z q : ℕ} (h : Run j x z) (eq : z + 5 = 36 * q) :
    32 * 2 ^ j * q = 3 ^ j * (x + 1) + 4 * 2 ^ j := by
  have e := h.eq
  have hq := congrArg (fun u : ℕ => 2 ^ j * u) eq
  nlinarith only [e,hq]

/-- The next run starts in the class -5 mod 36. The odd divisibility
condition propagates, independently of the order of the two run lengths. -/
theorem encode {k x z w : ℕ} (hk : 0 < k) (h : Step k x z) (h' : Step k z w)
    (hd : D k ∣ 5 * (x + 5)) :
    ∃ q r : ℕ, z + 5 = 36 * q ∧ 5 * q = D k * r := by
  have h4 : 4 ∣ z+5 := h'.elim Run.initial Run.initial
  have h9 : 9 ∣ 2*z+1 := by
    have aux {j : ℕ} (u : Run j x z) : 9 ∣ 2*z+1 := by
      have co : Nat.Coprime 9 (4 * 2^j) := by
        rw [show 4 * 2 ^ j = 2 ^ (j+2) by ring]
        exact (by decide : Nat.Coprime 9 2).pow_right _
      exact co.dvd_of_dvd_mul_left ⟨3^j * (x+1), by rw [← u.eq]; ring⟩
    exact h.elim aux aux
  have h36 : 36 ∣ z+5 := by omega
  obtain ⟨q,hq⟩ := h36
  refine ⟨q, ?_⟩
  suffices hq' : D k ∣ 5*q by
    obtain ⟨r,hr⟩ := hq'
    exact ⟨r,hq,hr⟩
  obtain ⟨_,d,_,_,_,_,cop⟩ := facts hk
  rcases h with h|h
  · have e := qstep h hq
    norm_num at e
    apply (cop.pow_right 5).dvd_of_dvd_mul_left
    rw [show 2 ^ 5 * (5 * q) = 5 * (x+5) by omega]
    exact hd
  · have e := qstep h hq
    rw [← d] at e
    apply (cop.pow_right (k+5)).dvd_of_dvd_mul_left
    rw [show 2^(k+5) * (5*q) =
        D k * (5 * (x+1)) + 2^k * (5 * (x+5)) by rw [pow_add]; nlinarith only [e]]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)

def Link (k x y : ℕ) : Prop := 36 * D k * (y + 5) = A k * (x + 5)

theorem linked {k x q r : ℕ} (hk : 0 < k) (hx : x + 5 = 36 * q) (hr : 5 * q = D k * r) :
    ∃ y : ℕ, 0 < y ∧ y + 5 + 3 ^ k * r = 32 * q ∧ Link k x y := by
  obtain ⟨_,_,hp,_,_,ha,_⟩ := facts hk
  have he : 3 ^ k * r ≤ 15 * q := by nlinarith only [hr, Nat.mul_le_mul_right r hp]
  let y := 32 * q - (3 ^ k * r + 5)
  have hy : y + 5 + 3 ^ k * r = 32 * q := by dsimp [y]; omega
  refine ⟨y, by dsimp [y]; omega, hy, ?_⟩
  unfold Link
  rw [hx]
  nlinarith only [Nat.mul_le_mul_right q ha.le,Nat.mul_le_mul_right q ha.ge,
    congrArg (fun v => D k * v) hy, congrArg (fun v => 3 ^ k * v) hr]

private theorem evenLast {y z : ℕ} (h : 8 * (z + 5) = 9 * (y + 5)) :
    shortcutStep^[3] y = z := by
  have e : shortcutStep^[2] y = 2 * z := odds (by norm_num; omega)
  rw [show 3 = 2 + 1 by decide, iterate_succ_apply', e, shortcutStep,
    ite_eq_left (by rw [Nat.even_iff]; omega)]
  omega

private theorem evenFirst {k y z : ℕ} (h : 8 * 2 ^ k * (z + 1) = 9 * 3 ^ k * (y + 2)) :
    shortcutStep^[k + 3] y = z := by
  have hy : 2 ^ 1 ∣ y + 2 := by
    apply strip (j := k+2)
    refine ⟨4 * 2 ^ k * (z+1), ?_⟩
    rw [pow_add]
    nlinarith only [h]
  have ev : Even y := by rw [Nat.even_iff]; norm_num at hy; omega
  rw [show k + 3 = k + 2 + 1 by omega, iterate_succ_apply, shortcutStep, ite_eq_left ev]
  apply odds
  rw [pow_add,pow_add]
  have he : 2 * (y / 2 + 1) = y+2 := by rw [Nat.even_iff] at ev; omega
  nlinarith only [h,congrArg (fun v => 3 ^ k * v) he]

/-- The helper encounters the same number of odd moves in each block.
For a long block the even shortcut is moved from the end to the start. -/
theorem transport {k x z y w : ℕ} (hk : 0 < k) (h : Step k x z)
    (hx : Link k x y) (hz : Link k z w) :
    (Run 0 x z ∧ shortcutStep^[3] y = w) ∨
    (Run k x z ∧ shortcutStep^[k + 3] y = w) := by
  unfold Link at hx hz
  obtain ⟨hd,hd',_,_,ha,_,_⟩ := facts hk
  rcases h with h | h
  · left
    refine ⟨h, evenLast ?_⟩
    have e := h.eq
    norm_num at e
    have e' : 8 * (z + 5) = 9 * (x + 5) := by omega
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 36 * D k by positivity)
    nlinarith only [hx,hz,congrArg (fun v => A k * v) e']
  · right
    refine ⟨h, evenFirst ?_⟩
    have e : 8 * 2 ^ k * (z + 5) + 36 * D k = 9 * 3 ^ k * (x + 5) := by
      nlinarith only [h.eq,hd']
    have e' : 8 * 2 ^ k * (w + 5) + A k = 9 * 3 ^ k * (y + 5) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 36 * D k by positivity)
      nlinarith only [congrArg (fun v => 3^k * v) hx,
        congrArg (fun v => 2^k * v) hz,congrArg (fun v => A k * v) e]
    nlinarith only [e',ha]

theorem enter {k m x q r y : ℕ} (hk : 0 < k) (h : Step k m x)
    (hq : x + 5 = 36 * q) (hr : 5 * q = D k * r)
    (hy : 0 < y) (he : y + 5 + 3 ^ k * r = 32 * q) :
    ∃ a i : ℕ, 0 < a ∧ a < m ∧ shortcutStep^[i] a = y := by
  have hrp : 0 < r := by
    by_contra! hn
    rw [show r = 0 by omega,mul_zero] at hr
    omega
  rcases h with h | h
  · have e := qstep h hq
    norm_num at e
    have hp : 0 < 3 ^ k * r := by positivity
    exact ⟨y, 0, hy, by omega, rfl⟩
  · have e := qstep h hq
    have e₁ : 2 ^ k * (y + 1) + 3 ^ k * (2 ^ k * r) = 3 ^ k * (m + 1) := by
      nlinarith only [e, congrArg (fun v => 2 ^ k * v) he]
    have hp : 0 < 3 ^ k := by positivity
    have hl : 2 ^ k * r ≤ m := by
      have : 2 ^ k * r < m + 1 := by
        apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ k)
        have : 0 < 2 ^ k * (y+1) := by positivity
        omega
      omega
    let a := m - 2 ^ k * r
    have ha : a + 2 ^ k * r = m := by dsimp [a]; omega
    have eq : 2 ^ k * (y + 1) = 3 ^ k * (a + 1) := by
      nlinarith only [e₁,congrArg (fun v => 3^k * v) ha]
    have hh : 0 < a := by
      have dv : 2 ^ k ∣ a+1 := strip ⟨_,eq.symm⟩
      have ge := Nat.le_of_dvd (by omega : 0 < a+1) dv
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k by omega)
      norm_num at this
      omega
    have hlt : 0 < 2 ^ k * r := by positivity
    exact ⟨a,k,hh,by omega,odds eq⟩

/-- For ANY infinite choice of the two run lengths this constructs a strictly
smaller unbounded positive start. There is no bound on the switching times. -/
theorem smaller {k m : ℕ} (hk : 0 < k) (hd : D k ∣ 5 * (m+5)) (pattern : Pattern k m) :
    ∃ a : ℕ, 0 < a ∧ a < m ∧ HasUnboundedOrbit a := by
  obtain ⟨x,h0,step⟩ := pattern
  have guard (i : ℕ) : D k ∣ 5 * (x i + 5) := by
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      obtain ⟨q,r,hq,hr⟩ := encode hk (step i) (step (i+1)) ih
      exact ⟨36*r, by rw [hq]; nlinarith only [hr]⟩
  obtain ⟨q,r,hq,hr⟩ := encode hk (step 0) (step 1) (guard 0)
  obtain ⟨y,hy,hey,hlink⟩ := linked hk hq hr
  obtain ⟨a,t,ha,hlt,hstart⟩ := enter hk (step 0) hq hr hy hey
  refine ⟨a,ha,hlt.trans_eq h0,?_⟩
  have walk (i : ℕ) : ∃ u v : ℕ, shortcutStep^[u] a = v ∧ Link k (x (i+1)) v := by
    induction i with
    | zero => exact ⟨t,y,hstart,hlink⟩
    | succ i ih =>
      obtain ⟨j,v,hv,hlv⟩ := ih
      obtain ⟨q',r',l,o⟩ := encode hk (step (i+1)) (step (i+2)) (guard (i+1))
      obtain ⟨w,_,_,hw⟩ := linked hk l o
      rcases transport hk (step (i+1)) hlv hw with ⟨_,e⟩|⟨_,e⟩
      · exact ⟨3+j,w,by rw [iterate_add_apply,hv,e],hw⟩
      · exact ⟨k+3+j,w,by rw [iterate_add_apply,hv,e],hw⟩
  have grow (i : ℕ) : i ≤ x i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := (step i).grows
      omega
  intro B
  obtain ⟨j,v,hv,he⟩ := walk (36*D k*(B+5))
  obtain ⟨u,hu⟩ := exists_collatzIterate_eq_shortcutIterate j a
  refine ⟨u,?_⟩
  rw [hu,hv]
  obtain ⟨hdk,_,_,hA,_,_,_⟩ := facts hk
  have gr := grow (36*D k*(B+5)+1)
  unfold Link at he
  by_contra! bad
  have small := Nat.mul_le_mul_left (36*D k) (show v+5 ≤ B+5 by omega)
  have big := Nat.mul_le_mul_right (x (36*D k*(B+5)+1)+5) (show 1 ≤ A k by omega)
  rw [one_mul] at big
  omega

theorem twoThree {m : ℕ} (h : Pattern 1 m) :
    ∃ a : ℕ, 0 < a ∧ a < m ∧ HasUnboundedOrbit a :=
  smaller (by decide : 0 < 1) (by simp [D]) h

theorem twoFour {m : ℕ} (h : Pattern 2 m) :
    ∃ a : ℕ, 0 < a ∧ a < m ∧ HasUnboundedOrbit a :=
  smaller (by decide : 0 < 2) (show 5 ∣ 5 * (m + 5) from dvd_mul_right _ _) h

def Excluded (m : ℕ) : Prop := ∃ k, 0 < k ∧ D k ∣ 5 * (m+5) ∧ Pattern k m

theorem remaining :
    NoDivergentOrbit ↔ ∀ m, 0 < m → ¬Excluded m → HasBoundedOrbit m := by
  refine ⟨fun h m hm _ => h m hm, ?_⟩
  intro h m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases e : Excluded m
    · obtain ⟨k,hk,hd,hp⟩ := e
      obtain ⟨a,ha,hlt,hun⟩ := smaller hk hd hp
      exact False.elim (((hasUnboundedOrbit_iff_not_hasBoundedOrbit a).mp hun) (ih a hlt ha))
    · exact h m hm e

end CollatzConjecture.PairedRunTransfer

#print axioms CollatzConjecture.PairedRunTransfer.transport
#print axioms CollatzConjecture.PairedRunTransfer.smaller
#print axioms CollatzConjecture.PairedRunTransfer.twoThree
#print axioms CollatzConjecture.PairedRunTransfer.twoFour
#print axioms CollatzConjecture.PairedRunTransfer.remaining
