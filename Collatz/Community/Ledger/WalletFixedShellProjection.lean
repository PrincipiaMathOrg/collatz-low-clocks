import Collatz.Community.Ledger.WalletActualDebt
namespace CollatzConjecture.WalletFixedShellProjection
open WalletInverseDebt (ones)

/-- Positive separation of the two projections along one inverse letter. -/
def gap (b : Bool) (g : ℚ) : ℚ :=if b then 2*g/3 else 2*g

/-- Magnitude on the negative signed projection. -/
def mag (b : Bool) (m : ℚ) : ℚ :=if b then (2*m+1)/3 else 2*m

def track : List Bool → ℚ → ℚ → ℚ×ℚ
  | [],m,g =>(m,g)
  | b::w,m,g =>track w (mag b m) (gap b g)

def safe (C : ℚ) : List Bool → ℚ → Prop
  | [],_=> True
  | b::w,g => C≤g ∧ safe C w (gap b g)

theorem gap_pos {g : ℚ} (p : 0<g) (b : Bool) : 0<gap b g :=by cases b <;> simp [gap] <;> positivity

theorem track_pos (w : List Bool) {m g : ℚ} (p : 0<g) : 0<(track w m g).2 :=by
  induction w generalizing m g with
  | nil=>exact p
  | cons b w ih=>exact ih (gap_pos p b)

theorem track_add (w v : List Bool) (m g : ℚ) :
    track (w++v) m g=track v (track w m g).1 (track w m g).2 :=by
  induction w generalizing m g with
  | nil=>rfl
  | cons b w ih=>exact ih _ _

theorem first_odds (w : List Bool) {W : ℚ} (p : 0<W) (k u : ℕ) (enough : ones w≤k)
    {m : ℚ} (hm : m≤2^u) :
    W*(track w m ((2:ℚ)^u*(3/2:ℚ)^k*W)).1≤(track w m ((2:ℚ)^u*(3/2:ℚ)^k*W)).2 :=by
  induction w generalizing m k u with
  | nil=>
    have ge : (1:ℚ)≤(3/2:ℚ)^k:=one_le_pow₀ (by norm_num)
    change W*m≤2^u*(3/2:ℚ)^k*W
    calc
      _ ≤ 2^u*W :=by simpa [mul_comm] using (mul_le_mul_of_nonneg_left hm p.le)
      _ ≤ _ :=by exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ge) p.le
  | cons b w ih=>
    cases b with
    | false=>
      simp only [track,mag,gap,Bool.false_eq_true,ite_false]
      have nn:=ih k (u+1) (by simpa [ones] using enough) (m:=2*m) (by rw [pow_succ];linarith)
      rw [show 2*((2:ℚ)^u*(3/2:ℚ)^k*W)=2^(u+1)*(3/2:ℚ)^k*W by rw [pow_succ];ring]
      exact nn
    | true=>
      cases k with
      | zero=>simp [ones] at enough
      | succ k=>
        simp only [track,mag,gap,ite_true]
        have hi : (1:ℚ)≤2^u:=one_le_pow₀ (by norm_num)
        have hmw : (2*m+1)/3≤2^u:=by linarith
        have nn:=ih k u (by simp [ones] at enough;omega) hmw
        rw [show 2*((2:ℚ)^u*(3/2:ℚ)^(k+1)*W)/3=2^u*(3/2:ℚ)^k*W by rw [pow_succ];ring]
        exact nn

theorem relative (w : List Bool) {C m g : ℚ} (c : 0<C) (p : 0<g) (ok : safe C w g) :
    (track w m g).1/(track w m g).2 ≤ m/g+w.length/(2*C) :=by
  induction w generalizing m g with
  | nil=>simp [track]
  | cons b w ih=>
    obtain ⟨own,tail⟩:=ok
    have now:=ih (m:=mag b m) (gap_pos p b) tail
    change (track w (mag b m) (gap b g)).1/(track w (mag b m) (gap b g)).2≤_
    apply now.trans
    cases b
    · simp only [mag,gap,Bool.false_eq_true,ite_false,List.length_cons,Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith
    · simp only [mag,gap,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith

theorem projected_positive (w : List Bool) {C W m g : ℚ} (c : 0<C) (p : 0<g) (pp : 0<W)
    (ok : safe C w g) (start : W*m≤g) {b : ℕ} (length : w.length≤b)
    (room : 1/W+b/(2*C)<1) : 0<(track w m g).2-(track w m g).1 :=by
  have q:=relative w (m:=m) c p ok
  have base:m/g≤1/W :=by apply (div_le_div_iff₀ p pp).2; simpa [mul_comm] using start
  have lt:(track w m g).1/(track w m g).2<1:=by
    apply lt_of_le_of_lt q
    apply lt_of_le_of_lt _ room
    gcongr
  have rr:=(div_lt_one (track_pos w p)).mp lt
  linarith

#print axioms first_odds
#print axioms relative
#print axioms projected_positive
end CollatzConjecture.WalletFixedShellProjection
