import Collatz.Ledger.SignedPacketSwitch

/-!
# Arbitrarily mixed gaps between double one-runs

Here 0 and 1 denote packets 110 and 101 of the shortcut parity sequence.
After three zeros the packets can be any concatenation of 0 and 110.
Both block types negate v mod 17. The rational comparison charts include
the two intercepts -65/17 and -179/17. The input predicates make no
reference to a comparison orbit, output word, or graph.
-/
namespace CollatzConjecture.DoublePacketGaps

open Function SignedPacketSwitch

def Pairs (b : ℕ → ℕ) : Prop :=
  ∀ i, b i = 0 → b (i+1) = 0 ∨
    (b (i+1) = 1 ∧ b (i+2) = 1 ∧ b (i+3) = 0)

def Stream (b v : ℕ → ℕ) : Prop :=
  ∀ i, 8 * v (i+1) = 9 * v i + b i

def Covered (v : ℕ) : Prop := v % 17 ∈ ([0,1,3,5,7,10,12,14,16] : List ℕ)

structure Cell where
  f : Chart
  rz : ℕ
  rp : ℕ
  deriving DecidableEq

def cells : List Cell := [
  ⟨⟨28,51,195,0⟩, 7, 91⟩,
  ⟨⟨20,17,65,0⟩, 7, 251⟩,
  ⟨⟨82,51,195,0⟩, 7, 489⟩,
  ⟨⟨64,17,65,0⟩, 7, 143⟩,
  ⟨⟨72,17,65,0⟩, 7, 263⟩,
  ⟨⟨28,17,179,0⟩, 5, 33⟩,
  ⟨⟨60,17,179,0⟩, 5, 1⟩,
  ⟨⟨82,17,179,0⟩, 5, 203⟩,
  ⟨⟨192,17,179,0⟩, 5, 189⟩,
  ⟨⟨64,17,71,0⟩, 1, 233⟩,
  ⟨⟨216,17,179,0⟩, 5, 37⟩,
  ⟨⟨72,17,71,0⟩, 1, 353⟩,
  ⟨⟨64,17,82,0⟩, 6, 142⟩,
  ⟨⟨18,17,85,0⟩, 3, 393⟩]

def Closed (c : Cell) : Prop :=
  0 < c.f.a ∧ c.f.q ≤ 51 ∧ c.f.d ≤ 195 ∧
  (∃ t ∈ cells, (Edge.mk c.f t.f 8 9 0 3 c.rz).valid) ∧
  (∃ t ∈ cells, (Edge.mk c.f t.f 512 729 153 9 c.rp).valid)

instance (c : Cell) : Decidable (Closed c) := by unfold Closed; infer_instance

set_option maxHeartbeats 2000000 in
theorem transitions : ∀ c ∈ cells, Closed c := by decide +kernel

/-- At every later block boundary the visitor is in one of the fourteen
charts. The position in the shortcut orbit is existential. -/
theorem follow {b v : ℕ → ℕ} {y k : ℕ} {c : Cell}
    (hs : Stream b v) (hp : Pairs b) (hz : b 2 = 0) (h0 : 0 < v 3)
    (hc : c ∈ cells) (hy : c.f.atValue (v 3) (shortcutStep^[k] y)) :
    HasUnboundedOrbit y := by
  have walk (n : ℕ) : ∃ i, b i = 0 ∧ n < v (i+1) ∧
      ∃ s ∈ cells, ∃ j : ℕ, s.f.atValue (v (i+1)) (shortcutStep^[j] y) := by
    induction n with
    | zero => exact ⟨2,hz,h0,c,hc,k,hy⟩
    | succ n ih =>
      obtain ⟨i,hi,hv,s,hm,j,hj⟩ := ih
      obtain ⟨_,_,_,hz',hp'⟩ := transitions s hm
      have e₁ : 8 * v (i+2) = 9 * v (i+1) + b (i+1) := hs (i+1)
      rcases hp i hi with h | ⟨h₁,h₂,h₃⟩
      · obtain ⟨t,ht,he⟩ := hz'
        refine ⟨i+1,h,by change n+1 < v (i+2); omega,t,ht,3+j,?_⟩
        rw [iterate_add_apply]
        exact Edge.advance he (show 8 * v (i+2) = 9 * v (i+1) + 0 by omega) hj
      · obtain ⟨t,ht,he⟩ := hp'
        have e₂ : 8 * v (i+3) = 9 * v (i+2) + b (i+2) := hs (i+2)
        have e₃ : 8 * v (i+4) = 9 * v (i+3) + b (i+3) := hs (i+3)
        have h : 512 * v (i+4) = 729 * v (i+1) + 153 := by omega
        refine ⟨i+3,h₃,by change n+1 < v (i+4); omega,t,ht,9+j,?_⟩
        rw [iterate_add_apply]
        exact Edge.advance he h hj
  intro M
  obtain ⟨i,_,hi,s,hm,j,hj⟩ := walk (51*M+195)
  obtain ⟨ha,hq,hd,_⟩ := transitions s hm
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate j y
  refine ⟨l, ?_⟩
  rw [hl]
  by_contra! h
  have upper := Nat.add_le_add (Nat.mul_le_mul hq h) hd
  unfold Chart.atValue at hj
  rw [hj] at upper
  have := Nat.le_mul_of_pos_left (v (i+1)) ha
  omega

/-- u parametrizes the three opening zero packets, v₀=512u. -/
theorem enter {u : ℕ} (hu : 0 < u) (hr : Covered (512*u)) :
    ∃ y, 0 < y ∧ 28*y < 27*(2*(512*u)-5) ∧
      ∃ c ∈ cells, ∃ k : ℕ, c.f.atValue (729*u) (shortcutStep^[k] y) := by
  simp only [Covered, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h
  · have hmod : u % 17 = 0 := by omega
    let y := (9216*u-85)/17
    have eq : 17*y+85 = 9216*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨9216,17,85,0⟩ ⟨18,17,85,0⟩ 1 729 0 9 507).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨18,17,85,0⟩, 3, 393⟩, by decide +kernel, 9, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 9 := by omega
    let y := (3840*u-33)/17
    have eq : 17*y+33 = 3840*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨3840,17,33,0⟩ ⟨20,17,65,0⟩ 1 729 0 6 47).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨20,17,65,0⟩, 7, 251⟩, by decide +kernel, 6, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 10 := by omega
    let y := (10496*u-53)/17
    have eq : 17*y+53 = 10496*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨10496,17,53,0⟩ ⟨82,17,179,0⟩ 1 729 0 7 27).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨82,17,179,0⟩, 5, 203⟩, by decide +kernel, 7, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 11 := by omega
    let y := (13824*u-33)/17
    have eq : 17*y+33 = 13824*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨13824,17,33,0⟩ ⟨72,17,65,0⟩ 1 729 0 6 47).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨72,17,65,0⟩, 7, 263⟩, by decide +kernel, 6, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 12 := by omega
    let y := (1792*u-33)/17
    have eq : 17*y+33 = 1792*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨1792,17,33,0⟩ ⟨28,51,195,0⟩ 1 729 0 6 47).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨28,51,195,0⟩, 7, 91⟩, by decide +kernel, 6, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 5 := by omega
    let y := (3584*u-53)/17
    have eq : 17*y+53 = 3584*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨3584,17,53,0⟩ ⟨28,17,179,0⟩ 1 729 0 7 27).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨28,17,179,0⟩, 5, 33⟩, by decide +kernel, 7, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 6 := by omega
    let y := (12288*u-33)/17
    have eq : 17*y+33 = 12288*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨12288,17,33,0⟩ ⟨64,17,65,0⟩ 1 729 0 6 47).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨64,17,65,0⟩, 7, 143⟩, by decide +kernel, 6, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 7 := by omega
    let y := (5248*u-33)/17
    have eq : 17*y+33 = 5248*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨5248,17,33,0⟩ ⟨82,51,195,0⟩ 1 729 0 6 47).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨82,51,195,0⟩, 7, 489⟩, by decide +kernel, 6, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq
  · have hmod : u % 17 = 8 := by omega
    let y := (5120*u-41)/17
    have eq : 17*y+41 = 5120*u := by dsimp [y]; omega
    have ok : (Edge.mk ⟨5120,17,41,0⟩ ⟨60,17,179,0⟩ 1 729 0 8 103).valid := by decide +kernel
    refine ⟨y, by omega, by omega, ⟨⟨60,17,179,0⟩, 5, 1⟩, by decide +kernel, 8, ?_⟩
    exact Edge.advance (v := u) ok (by show 1 * (729*u) = 729*u+0; omega) eq

/-- The fixed price inequality works for every assignment of either
weight 27 or weight 28 to each start. -/
theorem smaller_unbounded {b v : ℕ → ℕ} (hs : Stream b v) (hp : Pairs b)
    (h₀ : b 0 = 0) (h₁ : b 1 = 0) (h₂ : b 2 = 0)
    (hv : 0 < v 0) (hr : Covered (v 0)) :
    ∃ y, 0 < y ∧ 28*y < 27*(2*v 0-5) ∧ HasUnboundedOrbit y := by
  have e₀ : 8 * v 1 = 9 * v 0 + b 0 := hs 0
  have e₁ : 8 * v 2 = 9 * v 1 + b 1 := hs 1
  have e₂ : 8 * v 3 = 9 * v 2 + b 2 := hs 2
  obtain ⟨u,hu,hv₀,hv₃⟩ : ∃ u, 0 < u ∧ v 0 = 512*u ∧ v 3 = 729*u :=
    ⟨v 0 / 512, by omega⟩
  rw [hv₀] at hr ⊢
  obtain ⟨y,hy,hl,c,hc,k,hk⟩ := enter hu hr
  rw [← hv₃] at hk
  exact ⟨y,hy,hl,follow hs hp h₂ (by omega) hc hk⟩

theorem must_exit {b v : ℕ → ℕ} (hs : Stream b v) (hp : Pairs b)
    (h₀ : b 0 = 0) (h₁ : b 1 = 0) (h₂ : b 2 = 0)
    (hv : 0 < v 0)
    (hmin : ∀ y, 0 < y → 28*y < 27*(2*v 0-5) → HasBoundedOrbit y) :
    ¬Covered (v 0) := by
  intro hr
  obtain ⟨y,hy,hl,hu⟩ := smaller_unbounded hs hp h₀ h₁ h₂ hv hr
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu (hmin y hy hl)

#print axioms smaller_unbounded
#print axioms must_exit

end CollatzConjecture.DoublePacketGaps
