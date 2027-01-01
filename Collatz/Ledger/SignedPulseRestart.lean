import Collatz.Ledger.SignedPacketSwitch

/-!
# Restarting from sparse signed errors

Values at consecutive packet boundaries are natural. Encode a signed
error e in {-1,0,1} by r=e+1. Thus 8u' + 1 = 9u + r, or equivalently
8X' = 9X + r at X=u-1. A return certificate describes the input
equation, and need not prescribe any part of the comparison orbit.
-/

namespace CollatzConjecture.SignedPulseRestart

open Function SignedPacketSwitch

set_option maxRecDepth 6000
set_option maxHeartbeats 270000

def A : ℕ := 83567
def Q : ℕ := 129140163

def chart : Chart := ⟨A,Q,7*Q,A⟩
def ret (n b z : ℕ) : Edge := ⟨chart,chart,8^n,9^n,b,3*n,z⟩

theorem zero_valid : (ret 1 1 1).valid := by decide +kernel
theorem minus_valid : (ret 10 2025622088 1011795446).valid := by decide +kernel
theorem plus_valid : (ret 10 2800463066 61946364).valid := by decide +kernel

/-- The signed input -+0+++ followed by nine zeros. -/
theorem burst6 : (ret 15 211208860187344 20041482342734).valid := by decide +kernel
/-- The signed input +0000++ followed by nine zeros. -/
theorem burst7 : (ret 16 1993251252156218 273027478764028).valid := by decide +kernel
/-- The signed input -0+-+0++ followed by nine zeros. -/
theorem burst8 : (ret 17 15618391754931784 1918655768396982).valid := by decide +kernel

/-- At every input boundary there is a certified nonempty return.
The implication below also applies to input equations outside the
displayed table. -/
def Returns (u : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j ≥ i, ∃ n b z, 0 < n ∧ (ret n b z).valid ∧
    (ret n b z).input (u j - 1) (u (j+n) - 1)

/-- A version allowing arbitrary groupings at selected input boundaries. -/
def Steps (u : ℕ → ℕ) (i : ℕ) (G : ℕ → Prop) : Prop :=
  G i ∧ ∀ j ≥ i, G j → ∃ n b z, 0 < n ∧ (ret n b z).valid ∧
    (ret n b z).input (u j - 1) (u (j+n) - 1) ∧ G (j+n)

def Rec (u r : ℕ → ℕ) : Prop :=
  2 ≤ u 0 ∧ ∀ i, r i ≤ 2 ∧ 8*u (i+1) + 1 = 9*u i + r i

def Isolated (r : ℕ → ℕ) : Prop :=
  ∀ i, r i ≠ 1 → ∀ j, i < j → j < i+10 → r j = 1

theorem growth {u r : ℕ → ℕ} (h : Rec u r) (t : ℕ) : t+2 ≤ u t := by
  induction t with
  | zero => exact h.1
  | succ i ih =>
    have := (h.2 i).2
    omega

theorem flat {u r : ℕ → ℕ} (h : Rec u r) (i k : ℕ)
    (hz : ∀ j, i ≤ j → j < i+k → r j = 1) :
    8^k * u (i+k) = 9^k * u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 8 * u (i+k+1) = 9 * u (i+k) := by
      have := (h.2 (i+k)).2
      have := hz (i+k) (by omega) (by omega)
      omega
    have hr := ih (fun j a b => hz j a (by omega))
    rw [← Nat.add_assoc,pow_succ,pow_succ]
    linear_combination 8^k * ht + 9 * hr

private theorem negative_equation (x y z : ℕ) (hx : 2 ≤ x) (hz : 2 ≤ z)
    (he : 8*y+1=9*x) (hf : 8^9*z = 9^9*y) :
    8^10*(z-1) = 9^10*(x-1) + 2025622088 := by
  have hx' := Nat.sub_add_cancel (le_trans (show 1 ≤ 2 by decide) hx)
  have hz' := Nat.sub_add_cancel (le_trans (show 1 ≤ 2 by decide) hz)
  linear_combination 8*hf+9^9*he+8^10*hz'-9^10*hx'

private theorem positive_equation (x y z : ℕ) (hx : 2 ≤ x) (hz : 2 ≤ z)
    (he : 8*y+1=9*x+2) (hf : 8^9*z = 9^9*y) :
    8^10*(z-1) = 9^10*(x-1) + 2800463066 := by
  have hx' := Nat.sub_add_cancel (le_trans (show 1 ≤ 2 by decide) hx)
  have hz' := Nat.sub_add_cancel (le_trans (show 1 ≤ 2 by decide) hz)
  linear_combination 8*hf+9^9*he+8^10*hz'-9^10*hx'

theorem isolated_returns {u r : ℕ → ℕ} (h : Rec u r) (hs : Isolated r) (i : ℕ) :
    Returns u i := by
  intro j _
  obtain ⟨hb,he⟩ := h.2 j
  have ha := growth h j
  by_cases hx : r j = 1
  · have hc := growth h (j+1)
    refine ⟨1,1,1, by decide,zero_valid,?_⟩
    change 8^1 * (u (j+1)-1) = 9^1 * (u j-1) + 1
    omega
  have pair : r j = 0 ∨ r j = 2 := by omega
  have ha' : 2 ≤ u j := by omega
  have hc' : 2 ≤ u (j+10) := le_trans (by omega) (growth h (j+10))
  have hf := flat h (j+1) 9 (fun k a b => hs j hx k (by omega) (by omega))
  rcases pair with h0|h2
  · refine ⟨10,2025622088,1011795446, by decide,minus_valid,?_⟩
    change 8^10 * (u (j+10)-1) = 9^10 * (u j-1) + 2025622088
    exact negative_equation (u j) (u (j+1)) (u (j+10)) ha' hc' (by rw [h0,add_zero] at he; exact he) hf
  · refine ⟨10,2800463066,61946364, by decide,plus_valid,?_⟩
    change 8^10 * (u (j+10)-1) = 9^10 * (u j-1) + 2800463066
    exact positive_equation (u j) (u (j+1)) (u (j+10)) ha' hc' (by rw [h2] at he; exact he) hf

theorem aligned {u r : ℕ → ℕ} (h : Rec u r) (hs : Isolated r) :
    ∃ i ≤ 18, Q ∣ u i := by
  have clear (j : ℕ) (hx : ∀ k, j ≤ k → k < j+9 → r k = 1) :
      Q ∣ u (j+9) := by
    have hc := flat h j 9 hx
    apply (show Nat.Coprime Q (8^9) by decide).dvd_of_dvd_mul_left
    rw [hc]
    exact dvd_mul_of_dvd_left (by decide : Q ∣ 9^9) _
  by_cases hz : ∀ j < 9, r j = 1
  · exact ⟨9,by decide,clear 0 (fun k _ b => hz k b)⟩
  push Not at hz
  obtain ⟨j,hj,hx⟩ := hz
  exact ⟨j+1+9,by omega,clear (j+1) (fun k a b => hs j hx k (by omega) (by omega))⟩

/-- Any proved menu of returns may be installed at the chosen date. -/
theorem restart {u r : ℕ → ℕ} {m i : ℕ} {G : ℕ → Prop}
    (h : Rec u r) (hs : Steps u i G) (hd : Q ∣ u i)
    (hp : A * u i < Q * (m+7)) :
    ∃ y, 0 < y ∧ y < m ∧ HasUnboundedOrbit y := by
  obtain ⟨k,hk⟩ := hd
  have hi := growth h i
  let y := A*k - 7
  have hk0 : 0 < k := by
    by_contra! hf
    rw [show k=0 by omega, mul_zero] at hk
    omega
  have hy : 0 < y ∧ y < m ∧ chart.atValue (u i - 1) y := by
    unfold y
    change _ ∧ _ ∧ Q * _ + 7*Q = A*(u i-1) + A
    unfold A Q at *
    omega
  refine ⟨y,hy.1,hy.2.1,?_⟩
  have walk (l : ℕ) : ∃ j t, i+l ≤ j ∧ G j ∧
      chart.atValue (u j-1) (shortcutStep^[t] y) := by
    induction l with
    | zero => exact ⟨i,0,le_rfl,hs.1,hy.2.2⟩
    | succ l ih =>
      obtain ⟨j,t,hj,hg,ha⟩ := ih
      obtain ⟨n,b,z,hn,hv,hw,ht⟩ := hs.2 j (by omega) hg
      refine ⟨j+n,3*n+t,by omega,ht,?_⟩
      rw [iterate_add_apply]
      exact Edge.advance hv hw ha
  intro M
  obtain ⟨j,t,hj,_,ha⟩ := walk (Q * (M+7))
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate t y
  refine ⟨l,?_⟩
  rw [hl]
  have hu := growth h j
  change Q * (shortcutStep^[t] y) + 7*Q = A*(u j-1) + A at ha
  unfold A Q at *
  omega

theorem upper {u r : ℕ → ℕ} (h : Rec u r) (i : ℕ) :
    8^i * (u i + 1) ≤ 9^i * (u 0 + 1) := by
  induction i with
  | zero => simp
  | succ j ih =>
    obtain ⟨ha,hb⟩ := h.2 j
    have hx : 8*(u (j+1)+1) ≤ 9*(u j+1) := by omega
    rw [pow_succ,pow_succ]
    linear_combination 8^j * hx + 9 * ih

theorem isolate {u r : ℕ → ℕ} {m : ℕ} (h : Rec u r) (hs : Isolated r)
    (hp : A * 9^18 * (u 0+1) ≤ Q * 8^18 * (m+7)) :
    ∃ y, 0 < y ∧ y < m ∧ HasUnboundedOrbit y := by
  obtain ⟨i,hi,hd⟩ := aligned h hs
  apply restart (G:=fun _ => True) h _ hd
  · have hi' : 9^i*8^18 ≤ 8^i*9^18 := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hi
      have ha : 8^t ≤ 9^t := Nat.pow_le_pow_left (by decide) _
      rw [ht, pow_add,pow_add]
      linear_combination (8^i*9^i)*ha
    have hup : 8^18 * (u i+1) ≤ 9^18 * (u 0+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^i by positivity)
      linear_combination 8^18 * upper h i + (u 0+1) * hi'
    unfold A Q at hp ⊢
    norm_num at hp hup
    omega
  · refine ⟨trivial,?_⟩
    intro j hj _
    obtain ⟨n,b,z,hp',hv,he⟩ := isolated_returns h hs i j hj
    exact ⟨n,b,z,hp',hv,he,trivial⟩

/-- A stream of the two three-step packets, with b=0 for 110 and b=1 for 101. -/
def Packets (m : ℕ) (v b : ℕ → ℕ) : Prop :=
  m+5 = 2*v 0 ∧ ∀ i, b i ≤ 1 ∧ 8*v (i+1) = 9*v i + b i

theorem budget {m p u : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (hb : p ≤ 50) (hu : u ≤ v 0 + v p + 1) :
    A * 9^18 * (u+1) ≤ Q * 8^18 * (m+7) := by
  have hx := h.1
  have hu' : Rec v (fun j => b j + 1) := by
    refine ⟨by omega, fun i => ?_⟩
    obtain ⟨ha,hh⟩ := h.2 i
    dsimp
    omega
  have hp : 9^p*8^50 ≤ 8^p*9^50 := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb
    have ha : 8^t ≤ 9^t := Nat.pow_le_pow_left (by decide) _
    rw [ht,pow_add,pow_add]
    linear_combination (8^p*9^p)*ha
  have h50 : 8^50*(v p+1) ≤ 9^50*(v 0+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^p by positivity)
    linear_combination 8^50 * upper hu' p + (v 0+1)*hp
  unfold A Q
  norm_num at h50 ⊢
  omega

theorem copy_descent {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (ha : 0 < p) (hb : p ≤ 50)
    (hs : ∀ i, b (i+p) ≠ b i → ∀ j, i < j → j < i+10 → b (j+p) = b j) :
    ∃ y, 0 < y ∧ y < m ∧ HasUnboundedOrbit y := by
  have hx := h.1
  have hi (i : ℕ) : i+2 ≤ v i := by
    induction i with
    | zero => omega
    | succ j ih =>
      have := (h.2 j).2
      omega
  have hm : StrictMono v := strictMono_nat_of_lt_succ (fun j => by
    have := (h.2 j).2
    have := hi j
    omega)
  let u := fun j => v (j+p) - v j
  let r := fun j => b (j+p) + 1 - b j
  have he (j : ℕ) : r j ≤ 2 ∧ 8*u (j+1)+1 = 9*u j+r j := by
    obtain ⟨hj,hh⟩ := h.2 j
    obtain ⟨hk,hk'⟩ := h.2 (j+p)
    have := hm (show j < j+p by omega)
    have := hm (show j+1 < j+1+p by omega)
    dsimp [u,r]
    rw [show j+1+p=j+p+1 by omega]
    omega
  have hr : Isolated r := by
    intro i hne j hlt hle
    have hni : b (i+p) ≠ b i := by
      dsimp [r] at hne
      omega
    have := hs i hni j hlt hle
    dsimp [r]
    omega
  have hu : 2 ≤ u 0 := by
    have hu0 : 0 < u 0 := Nat.sub_pos_of_lt (hm (by omega))
    obtain ⟨h0,e0⟩ := he 0
    obtain ⟨h1,e1⟩ := he 1
    change 8*u 1+1=9*u 0+r 0 at e0
    change 8*u 2+1=9*u 1+r 1 at e1
    by_cases hz : r 0 = 1
    · omega
    have := hr 0 hz 1 (by decide) (by decide)
    omega
  exact isolate ⟨hu,he⟩ hr (budget h hb (by dsimp [u]; simp; omega))

theorem flip_descent {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (hb : p ≤ 50)
    (hs : ∀ i, b (i+p) = b i → ∀ j, i < j → j < i+10 → b (j+p) ≠ b j) :
    ∃ y, 0 < y ∧ y < m ∧ HasUnboundedOrbit y := by
  let u := fun j => v j + v (j+p) + 1
  let r := fun j => b j + b (j+p)
  have hh : Rec u r := by
    have := h.1
    refine ⟨by dsimp [u]; omega,fun j => ?_⟩
    obtain ⟨hj,hh⟩ := h.2 j
    obtain ⟨hk,hk'⟩ := h.2 (j+p)
    dsimp [u,r]
    rw [show j+1+p=j+p+1 by omega]
    omega
  have hr : Isolated r := by
    intro i hne j hlt hle
    have hni : b (i+p) = b i := by
      have := (h.2 i).1
      have := (h.2 (i+p)).1
      dsimp [r] at hne
      omega
    have := hs i hni j hlt hle
    have := (h.2 j).1
    have := (h.2 (j+p)).1
    dsimp [r]
    omega
  exact isolate hh hr (budget h hb (by simp [u]))

theorem prediction_fails {m p : ℕ} {v b : ℕ → ℕ}
    (h : Packets m v b) (ha : 0 < p) (hb : p ≤ 50)
    (hmin : ∀ y, 0 < y → y < m → ¬ HasUnboundedOrbit y) :
    (∃ i j, i < j ∧ j < i+10 ∧ b (i+p) ≠ b i ∧ b (j+p) ≠ b j) ∧
    (∃ i j, i < j ∧ j < i+10 ∧ b (i+p) = b i ∧ b (j+p) = b j) := by
  constructor
  · by_contra hn
    obtain ⟨y,hy,hl,hu⟩ := copy_descent h ha hb (fun i hi j hj hk => by
      by_contra hn'
      exact hn ⟨i,j,hj,hk,hi,hn'⟩)
    exact hmin y hy hl hu
  · by_contra hn
    obtain ⟨y,hy,hl,hu⟩ := flip_descent h hb (fun i hi j hj hk hn' =>
      hn ⟨i,j,hj,hk,hi,hn'⟩)
    exact hmin y hy hl hu

#print axioms zero_valid
#print axioms minus_valid
#print axioms plus_valid
#print axioms burst6
#print axioms burst7
#print axioms burst8
#print axioms aligned
#print axioms restart
#print axioms isolate
#print axioms budget
#print axioms copy_descent
#print axioms flip_descent
#print axioms prediction_fails

end CollatzConjecture.SignedPulseRestart
