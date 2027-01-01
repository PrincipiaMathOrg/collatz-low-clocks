import Collatz.Community.Ledger.RelativeEndpointTripling

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Summable dilation error for arbitrary shortcut-invariant tests

Let a(N) be the mean of f on [0,N), with values in [0,1] and
f(T x) = f(x). Set Delta(N) = a(3N)-a(N).

* balsam_price. For N >= 2^(10 k), when |3^q/2^p - 1| = d <= 1/10,
  q k |Delta(N)| <= C q^2 + 16 k d. Use one common binomial row
  at N,3N,9N and a half-row shift estimate twice to control the
  second difference. Telescope along powers of 2 and of 3.
* pecan_delta and pecan_double. On N >= 2^(10 * 4^m) both changes
  |a(3N)-a(N)| and |a(2N)-a(N)| are bounded by C w(m)/2^m.
  Everything is uniform over the functions and the endpoints.
* pecan_power. Sum (m+1)^a w(m)^b over all m for 0 <= 2a < b.

Use the first failed precision r and w(m) = 2^(-r). At a given
precision at most 5r+4 scales can fail, with m+1 <= 4*4^r.
The same small pair of powers cannot fail at two widely
separated late scales. Only integer separation is used.

Thanks to Fugue for an independent paper check of the approach.
-/

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


def BalsamStable (f : ℕ → ℝ) :=
  ∀ x, 0 ≤ f x ∧ f x ≤ 1 ∧ f (shortcutStep x) = f x

noncomputable def balsamDelta (f : ℕ → ℝ) (N : ℕ) :=
  Av f (3*N) - Av f N

noncomputable def balsamLine (f : ℕ → ℝ) (N i : ℕ) :=
  Av f (3^i*N)

lemma balsam_read (h : BalsamStable f) (s b : ℕ) :
    weirRead (fun _ => f) s b = f := by
  funext x
  change f (shortcutStep^[s] x) = f x
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', (h _).2.2, ih]

lemma balsam_walk :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q k N K : ℕ, D ≤ q → q ≤ k → 2^(5*k) ≤ N → 0 < K →
    ∀ f, BalsamStable f →
    |Av f (K*N) - shoreMean k (balsamLine f (K*(N/2^k)))| ≤ C/(q:ℝ)^2 := by
  obtain ⟨D,C,d,c,t⟩ := weir_approx 2
  refine ⟨D,C,d,c,fun q k N K e a p u f h => ?_⟩
  have v := t q k (2*k) N K 0 e a le_rfl p u
    (fun _ => f) (fun _ x => (h x).1) (fun _ x => (h x).2.1)
  have l (b c s : ℕ) : weirLine (fun _ => f) s c b = balsamLine f c := by
    funext j
    rw [weirLine,balsam_read h,balsamLine]
  simpa only [balsam_read h,l] using v

lemma balsam_double :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q N : ℕ, D ≤ q → 2^(4*q) ≤ N → ∀ f, BalsamStable f →
    |Av f (2*N) - (Av f N + Av f (3*N))/2| ≤ C/(q:ℝ)^2 := by
  obtain ⟨D,C,d,c,t⟩ := weir_one 2
  refine ⟨D,C,d,c,fun q N e p f h => ?_⟩
  rw [pow_mul,show (2:ℕ)^4 = 16 by norm_num] at p
  have v := t q q N 0 e le_rfl p (fun _ => f)
    (fun _ x => by rw [abs_of_nonneg (h x).1];exact (h x).2.1)
  simpa only [balsam_read h] using v

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma balsam_conv (m n : ℕ) (f : ℕ → ℝ) :
    shoreMean (m+n) f =
      shoreMean n (fun i => shoreMean m (fun j => f (i+j))) := by
  induction n generalizing f with
  | zero =>
    simp [shoreMean,shoreProb]
  | succ n ih =>
    rw [← Nat.add_assoc,shore_mean_step,shore_mean_step n,ih,ih]
    simp only [Nat.add_right_comm _ 1]

lemma balsam_twice (h : ∀ i, |f i| ≤ 1) (p : 0 ≤ W) (w : W^2 ≤ (k:ℝ)+1) :
    W^2 * |shoreMean (k+k) (fun j => f (j+2)-f (j+1)-(f (j+1)-f j))| ≤ 4 := by
  let F (i : ℕ) := W * shoreMean k (fun j => f (i+j+1) - f (i+j))
  have u (i : ℕ) : |F i| ≤ 2 := by
    have e := shore_stein (k:=k) (f:=fun j => f (i+j)) p w
      (by norm_num : (0:ℝ) ≤ 1) (fun _ _ => h _)
    unfold F
    rw [abs_mul,abs_of_nonneg p]
    simpa only [← Nat.add_assoc, mul_one] using e
  have t := shore_stein (f:=F) p w (by norm_num : (0:ℝ) ≤ 2) (fun _ _ => u _)
  have l (i : ℕ) : F (i+1)-F i =
      W * shoreMean k (fun j => f (i+j+2)-f (i+j+1)-(f (i+j+1)-f (i+j))) := by
    unfold F
    simp only [← mul_sub,← shore_mean_sub, Nat.add_right_comm i 1]
  simp only [l,shore_mean_mul,abs_mul,abs_of_nonneg p,← mul_assoc,← sq] at t
  rw [balsam_conv]
  convert t using 1
  norm_num

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma balsam_bound (h : BalsamStable f) (n : ℕ) :
    |Av f n| ≤ 1 := by
  by_cases e : n = 0
  · simp [e,Av]
  have v : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero e
  unfold Av
  rw [abs_div,abs_of_pos v,div_le_iff₀ v,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc ∑ j ∈ range n, |f j|
    _ ≤ ∑ _j ∈ range n, (1:ℝ) := sum_le_sum fun j _ => by
      rw [abs_of_nonneg (h j).1]
      exact (h j).2.1
    _ = n := by simp

lemma balsam_lip (h : BalsamStable f) (u : 0 < N) (v : 0 < M) :
    (M:ℝ)*|Av f N - Av f M| ≤ 2*|(N:ℝ) - M| := by
  have t {n m : ℕ} (a : n ≤ m) :
      |(∑ j ∈ range m, f j) - ∑ j ∈ range n, f j| ≤ (m:ℝ)-n := by
    rw [← sum_Ico_eq_sub _ a]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc ∑ j ∈ Ico n m, |f j|
      _ ≤ ∑ _j ∈ Ico n m, (1:ℝ) := sum_le_sum fun j _ => by
        rw [abs_of_nonneg (h j).1]
        exact (h j).2.1
      _ = (m:ℝ)-n := by simp [Nat.cast_sub a]
  have b : |(N:ℝ)*Av f N-(M:ℝ)*Av f M| ≤ |(N:ℝ)-M| := by
    unfold Av
    rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
    rcases le_total M N with a | a
    · exact (t a).trans (le_abs_self _)
    · rw [abs_sub_comm,abs_sub_comm (N:ℝ)]
      exact (t a).trans (le_abs_self _)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ M by positivity),← abs_mul,
    show (M:ℝ)*(Av f N-Av f M) = (N*Av f N-M*Av f M) - (N-M : ℝ)*Av f N by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have l := mul_le_mul_of_nonneg_left (balsam_bound h N) (abs_nonneg ((N:ℝ)-M))
  rw [abs_of_nonneg (show (0:ℝ) ≤ M by positivity)]
  linarith only [b,l]

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma balsam_pay (c : 0 < C) (v : 1 ≤ X) (p : |Y-Z| ≤ C/X^2) :
    |X*Y-X*Z| ≤ C := by
  have t : 0 < X := by linarith
  rw [← mul_sub, abs_mul, abs_of_pos t]
  refine (mul_le_mul_of_nonneg_left p t.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (show X ≤ X^2 by nlinarith) c.le]

lemma balsam_stencil (a : |X-δ| ≤ C) (b : |Y-θ| ≤ C) (d : |Z-ξ| ≤ C)
    (v : |ξ-θ-(θ-δ)| ≤ 4) :
    |Z-Y-(Y-X)| ≤ 4+4*C := by
  rw [abs_le] at *
  constructor <;> linarith

theorem balsam_curve :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q N : ℕ, D ≤ q → 2^(10*q) ≤ N → ∀ f, BalsamStable f →
    q * |balsamDelta f (3*N) - balsamDelta f N| ≤ C := by
  obtain ⟨D,C,d,c,t⟩ := balsam_walk
  refine ⟨D,4+4*C,d,by positivity,fun q N u b f h => ?_⟩
  let F := balsamLine f (N/2^(q+q))
  have a (i : ℕ) : |(q:ℝ)*Av f (3^i*N) -
      q*shoreMean (q+q) (fun j => F (j+i))| ≤ C := by
    have e : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have v := t q (q+q) N (3^i) u (by omega)
      (by rw [show 5*(q+q) = 10*q by omega];exact b) (by positivity) f h
    have l : balsamLine f (3^i*(N/2^(q+q))) = fun j => F (j+i) := by
      funext j
      simp only [F,balsamLine,pow_add,mul_assoc]
    rw [l] at v
    exact balsam_pay c e v
  have z := balsam_twice (k:=q) (f:=F) (fun i => balsam_bound h _)
    (Real.sqrt_nonneg (q:ℝ)) (by rw [Real.sq_sqrt (by positivity)];linarith)
  rw [Real.sq_sqrt (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),
    ← abs_mul,shore_mean_sub,shore_mean_sub,shore_mean_sub,mul_sub,mul_sub,mul_sub] at z
  have r := balsam_stencil (a 0) (a 1) (a 2) z
  simp only [pow_zero,pow_one,one_mul,pow_two,mul_assoc] at r
  unfold balsamDelta
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),← abs_mul,mul_sub,mul_sub,mul_sub]
  exact r

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


noncomputable def balsamD (F : ℕ → ℝ) (N : ℕ) := F (3*N) - F N

def BalsamStep (F : ℕ → ℝ) (L K : ℕ) (X C : ℝ) :=
  ∀ N ≥ L, |F (K*N) - F N - X*balsamD F N| ≤ C ∧
    |balsamD F (K*N) - balsamD F N| ≤ C

lemma balsam_half (a : |Y - (X+Z)/2| ≤ C) (b : |θ - (Z+δ)/2| ≤ C)
    (u : |δ-Z-(Z-X)| ≤ W) (c : 0 < C) (w : 0 < W) :
    |Y-X-1/2*(Z-X)| ≤ 2*C+W ∧ |θ-Y-(Z-X)| ≤ 2*C+W := by
  simp only [abs_le] at *
  constructor <;> constructor <;> linarith

theorem balsam_steps :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ q : ℕ, D ≤ q → ∀ f, BalsamStable f →
    let F (N : ℕ) := (q:ℝ)*Av f N
    BalsamStep F (2^(10*q)) 2 (1/2) C ∧ BalsamStep F (2^(10*q)) 3 1 C := by
  obtain ⟨D,C,d,c,t⟩ := balsam_double
  obtain ⟨E,W,e,w,r⟩ := balsam_curve
  refine ⟨D+E,2*C+W,by omega,by positivity,fun q v f h => ?_⟩
  let F (N : ℕ) := (q:ℝ)*Av f N
  have a (N : ℕ) (b : 2^(10*q) ≤ N) : |F (2*N) - (F N+F (3*N))/2| ≤ C := by
    have z := balsam_pay c (X:=q) (by exact_mod_cast (show 1 ≤ q by omega))
      (t q N (by omega) ((Nat.pow_le_pow_right (by decide)
        (show 4*q ≤ 10*q by omega)).trans b) f h)
    unfold F
    rwa [← mul_div_assoc,mul_add] at z
  have y (N : ℕ) (b : 2^(10*q) ≤ N) : |balsamD F (3*N) - balsamD F N| ≤ W := by
    have z := r q N (by omega) b f h
    unfold balsamD F
    rw [← mul_sub,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ))]
    exact z
  constructor
  · intro N b
    change |F (2*N) - F N - 1/2*balsamD F N| ≤ 2*C+W ∧
      |balsamD F (2*N)-balsamD F N| ≤ 2*C+W
    unfold balsamD
    rw [mul_left_comm 3 2]
    exact balsam_half (a N b) (a (3*N) (by omega)) (y N b) c w
  · intro N b
    refine ⟨?_,(y N b).trans (by linarith)⟩
    simp only [balsamD,one_mul,sub_self,abs_zero]
    positivity

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma balsam_inc {x y z a b d : ℝ} (p : 0 ≤ a) (u : a ≤ 1) (c : 0 < C)
    (n : 0 ≤ X) (r : |z-y-a*b| ≤ C) (h : |b-d| ≤ X*C)
    (t : |y-x-X*a*d| ≤ X^2*C) :
    |z-x-(X+1)*a*d| ≤ (X+1)^2*C := by
  have e : |a*(b-d)| ≤ X*C := by
    rw [abs_mul, abs_of_nonneg p]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans h
  simp only [abs_le] at r t e ⊢
  have g : 0 ≤ X*C := mul_nonneg n c.le
  constructor <;> linarith only [r.1,r.2,t.1,t.2,e.1,e.2,g]

lemma balsam_telescope (s : BalsamStep F L K X C) (u : L ≤ N) (v : 1 ≤ K)
    (a : 0 ≤ X) (b : X ≤ 1) (c : 0 < C) (n : ℕ) :
    |F (K^n*N)-F N-(n:ℝ)*X*balsamD F N| ≤ (n:ℝ)^2*C ∧
    |balsamD F (K^n*N)-balsamD F N| ≤ (n:ℝ)*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l,r⟩ := s (K^n*N) (u.trans (Nat.le_mul_of_pos_left _ (pow_pos v n)))
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    refine ⟨balsam_inc a b c (Nat.cast_nonneg _) l ih.2 ih.1,?_⟩
    have e := ih.2
    rw [abs_le] at r e ⊢
    constructor <;> linarith

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


noncomputable def balsamGap (q p : ℕ) := |(3:ℝ)^q/2^p - 1|

lemma balsam_ratio (h : BalsamStable f) (n : 0 < N) (q p : ℕ) :
    |Av f (3^q*N) - Av f (2^p*N)| ≤ 2*balsamGap q p := by
  have t := balsam_lip h (by positivity : 0 < 3^q*N) (by positivity : 0 < 2^p*N)
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((2^p*N : ℕ):ℝ))]
  refine t.trans (le_of_eq ?_)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,balsamGap,← sub_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (N:ℝ))]
  rw [div_sub_one (by positivity : (2:ℝ)^p ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p)]
  field_simp

lemma balsam_gap_small (u : 0 < q) (b : balsamGap q p ≤ 1/10) :
    4*p ≤ 7*q := by
  have a := (abs_le.mp b).1
  have t : (2:ℝ)^p ≤ (10/3:ℝ)^q := by
    have e : (9:ℝ)/10 ≤ 3^q / 2^p := by linarith
    have y := (le_div_iff₀ (by positivity)).mp e
    calc (2:ℝ)^p
      _ ≤ 10/9*3^q := by linarith
      _ ≤ (10/9)^q*3^q := by
        gcongr
        exact le_self_pow₀ (by norm_num) (by omega)
      _ = (10/3:ℝ)^q := by rw [← mul_pow];norm_num
  have v : (2:ℝ)^(4*p) ≤ 2^(7*q) := by
    rw [mul_comm 4,pow_mul,pow_mul]
    calc ((2:ℝ)^p)^4
      _ ≤ ((10/3:ℝ)^q)^4 := by gcongr
      _ = ((10/3:ℝ)^4)^q := by rw [← pow_mul,← pow_mul,mul_comm q]
      _ ≤ ((2:ℝ)^7)^q := by gcongr;norm_num
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp v

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma balsam_triangle {P Q e y z x d : ℝ} (p : 0 ≤ P) (q : 0 ≤ Q)
    (u : 4*P ≤ 7*Q) (c : 0 < C) (a : |y-x-P*(1/2)*d| ≤ P^2*C)
    (b : |z-x-Q*1*d| ≤ Q^2*C) (l : |z-y| ≤ e) :
    Q*|d| ≤ 40*Q^2*C + 8*e := by
  have t : P^2*C ≤ 4*Q^2*C := by
    gcongr
    nlinarith only [p,q,u]
  have v := a.trans t
  rw [abs_le] at v b l
  rcases le_total 0 d with j|j
  · rw [abs_of_nonneg j]
    have m := mul_le_mul_of_nonneg_right u j
    linarith only [v.2,b.1,l.2,m]
  · rw [abs_of_nonpos j]
    have m := mul_le_mul_of_nonpos_right u j
    linarith only [v.1,b.2,l.1,m]

theorem balsam_price :
    ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ k N q p : ℕ, D ≤ k → 2^(10*k) ≤ N → 0 < q → balsamGap q p ≤ 1/10 →
    ∀ f, BalsamStable f →
    (q:ℝ)*k*|balsamDelta f N| ≤ C*q^2 + 16*k*balsamGap q p := by
  obtain ⟨D,C,d,c,t⟩ := balsam_steps
  refine ⟨D,40*C,d,by positivity,fun k N q p a n u b f h => ?_⟩
  let F (i : ℕ) := (k:ℝ)*Av f i
  obtain ⟨x,y⟩ := t k a f h
  have v : 4*(p:ℝ) ≤ 7*q := by exact_mod_cast balsam_gap_small u b
  have l : |F (3^q*N) - F (2^p*N)| ≤ k*(2*balsamGap q p) := by
    unfold F
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (balsam_ratio h (lt_of_lt_of_le (by positivity) n) q p)
      (Nat.cast_nonneg _)
  have w := balsam_triangle (Nat.cast_nonneg p) (Nat.cast_nonneg q) v c
    (balsam_telescope x n (by decide) (by norm_num) (by norm_num) c p).1
    (balsam_telescope y n (by decide) (by norm_num) le_rfl c q).1 l
  have z : |balsamD F N| = k*|balsamDelta f N| := by
    unfold balsamD F balsamDelta
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [mul_assoc, ← z]
  convert w using 1
  ring

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


noncomputable def pecanHead (i : ℕ) := (3:ℝ)^i/2^(Nat.log 2 (3^i))

lemma pecan_range (i : ℕ) : 1 ≤ pecanHead i ∧ pecanHead i < 2 := by
  unfold pecanHead
  rw [le_div_iff₀ (by positivity),one_mul,div_lt_iff₀ (by positivity)]
  have l := Nat.pow_log_le_self 2 (by positivity : 3^i ≠ 0)
  have w := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^i)
  rw [pow_succ'] at w
  exact ⟨by exact_mod_cast l,by exact_mod_cast w⟩

lemma pecan_cells (t : 0 < R) :
    ∃ i j : ℕ, i < j ∧ j ≤ R ∧
      (R:ℝ)*|pecanHead j-pecanHead i| ≤ 1 := by
  let g (i : ℕ) := (R:ℝ)*(pecanHead i-1)
  have u (i : ℕ) : 0 ≤ g i := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pecan_range i).1)
  have m : Set.MapsTo (fun i => ⌊g i⌋₊) (↑(range (R+1)) : Set ℕ) (↑(range R)) := by
    intro i _
    rw [mem_coe,mem_range,Nat.floor_lt (u i)]
    unfold g
    nlinarith only [mul_lt_mul_of_pos_left (pecan_range i).2 (by positivity : 0 < (R:ℝ))]
  obtain ⟨x,a,y,b,d,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range R).card < (range (R+1)).card) m
  have v : (R:ℝ)*|pecanHead y-pecanHead x| ≤ 1 := by
    have r := Nat.floor_le (u y)
    have s := Nat.lt_floor_add_one (g y)
    rw [← e] at r s
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R),← abs_mul,
      show (R:ℝ)*(pecanHead y-pecanHead x) = g y - g x by unfold g;ring,abs_le]
    constructor <;> linarith only [r,s,Nat.floor_le (u x),Nat.lt_floor_add_one (g x)]
  rw [mem_range] at a b
  rcases lt_or_gt_of_ne d with l|l
  · exact ⟨x,y,l,by omega,v⟩
  · exact ⟨y,x,l,by omega,by rw [abs_sub_comm];exact v⟩

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma pecan_div (h : i ≤ j) :
    pecanHead j / pecanHead i =
      (3:ℝ)^(j-i) / 2^(Nat.log 2 (3^j) - Nat.log 2 (3^i)) := by
  have t := Nat.log_mono_right (b:=2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  unfold pecanHead
  rw [pow_sub₀ _ (by norm_num) h,pow_sub₀ _ (by norm_num) t]
  field_simp

theorem pecan_approx (t : 0 < R) :
    ∃ q p : ℕ, 0 < q ∧ q ≤ R ∧ (R:ℝ)*balsamGap q p ≤ 1 := by
  obtain ⟨i,j,h,w,b⟩ := pecan_cells t
  refine ⟨j-i,Nat.log 2 (3^j)-Nat.log 2 (3^i),by omega,by omega,?_⟩
  have v := (pecan_range i).1
  have z : 0 < pecanHead i := zero_lt_one.trans_le v
  rw [balsamGap,← pecan_div h.le,div_sub_one z.ne',abs_div,abs_of_pos z,
    ← mul_div_assoc,div_le_iff₀ z,one_mul]
  exact b.trans v

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


def PecanGood (m r : ℕ) :=
  r ≤ m ∧ ∃ q p : ℕ, 0 < q ∧ q ≤ 2^(m-r) ∧ balsamGap q p ≤ 1/10 ∧
    (2:ℝ)^(m+r)*balsamGap q p ≤ q

lemma pecan_later (v : 3*r+4 ≤ n) (w : ¬PecanGood n r) :
    ∃ q p : ℕ, 0 < q ∧ q < 2^(2*r) ∧ balsamGap q p ≤ 1/10 ∧
      (2:ℝ)^(n-r)*balsamGap q p ≤ 1 := by
  obtain ⟨q,p,u,b,y⟩ := pecan_approx (by positivity : 0 < 2^(n-r))
  push_cast at y
  have t : balsamGap q p ≤ 1/10 := by
    have e : (10:ℝ) ≤ 2^(n-r) :=
      le_trans (by norm_num : (10:ℝ) ≤ 2^4) (by gcongr;norm_num;omega)
    have l := mul_le_mul_of_nonneg_right e (show 0 ≤ balsamGap q p from abs_nonneg _)
    linarith
  refine ⟨q,p,u,?_,t,y⟩
  by_contra! h
  apply w
  refine ⟨by omega,q,p,u,b,t,?_⟩
  rw [show n+r = 2*r+(n-r) by omega,pow_add,mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) y).trans (by exact_mod_cast h)

theorem pecan_spread (v : 3*r+4 ≤ m) (t : ¬PecanGood m r)
    (w : ¬PecanGood n r) : n < m+2*r := by
  by_contra! e
  obtain ⟨q,p,u,b,y,z⟩ := pecan_later (by omega : 3*r+4 ≤ n) w
  apply t
  refine ⟨by omega,q,p,u,b.le.trans (Nat.pow_le_pow_right (by decide)
    (show 2*r ≤ m-r by omega)),y,?_⟩
  calc (2:ℝ)^(m+r)*balsamGap q p
    _ ≤ 2^(n-r)*balsamGap q p := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
    _ ≤ 1 := z
    _ ≤ q := by exact_mod_cast u

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma pecan_fails (m : ℕ) : ∃ r : ℕ, ¬PecanGood m r :=
  ⟨m+1,fun h => (Nat.not_succ_le_self m) h.1⟩

noncomputable def pecanRank (m : ℕ) := Nat.find (pecan_fails m)

lemma pecan_fail (m : ℕ) : ¬PecanGood m (pecanRank m) := Nat.find_spec (pecan_fails m)

lemma pecan_earlier (t : r < pecanRank m) : PecanGood m r :=
  of_not_not (Nat.find_min (pecan_fails m) t)

lemma pecan_card (S : Finset ℕ) (r : ℕ) :
    (S.filter fun m => pecanRank m = r).card ≤ 5*r+4 := by
  let T := S.filter fun m => pecanRank m = r
  let U := T.filter fun m => 3*r+4 ≤ m
  have b {m : ℕ} (h : m ∈ T) : ¬PecanGood m r := by
    rw [← (mem_filter.mp h).2]
    exact pecan_fail m
  by_cases y : U.Nonempty
  · let m := U.min' y
    have u : m ∈ U := min'_mem U y
    have d := mem_filter.mp u
    have v : T ⊆ range (3*r+4) ∪ Ico m (m+2*r) := by
      intro n e
      by_cases w : 3*r+4 ≤ n
      · exact mem_union_right _ (mem_Ico.mpr
          ⟨min'_le _ _ (mem_filter.mpr ⟨e,w⟩ : n ∈ U),pecan_spread d.2 (b d.1) (b e)⟩)
      exact mem_union_left _ (mem_range.mpr (by omega))
    refine (card_le_card v).trans ((card_union_le ..).trans ?_)
    rw [card_range,Nat.card_Ico]
    omega
  · have v : T ⊆ range (3*r+4) := by
      intro n e
      rw [mem_range]
      by_contra! w
      exact y ⟨n,mem_filter.mpr ⟨e,w⟩⟩
    exact (card_le_card v).trans (by rw [card_range];omega)

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


theorem pecan_geometric (l : 0 ≤ X) (v : X < 1) :
    Summable fun m : ℕ => X^pecanRank m := by
  let g (r : ℕ) := (5*(r:ℝ)+4)*X^r
  have b := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=X)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg l])
  have t := summable_geometric_of_lt_one l v
  have w : Summable g := by
    refine ((b.mul_left 5).add (t.mul_left 4)).congr ?_
    intro r
    simp only [g,pow_one]
    ring
  refine summable_of_sum_range_le (c:=∑' r, g r) (fun _ => pow_nonneg l _) ?_
  intro n
  let S := range n
  have p : ∀ i ∈ S, pecanRank i ∈ S.image pecanRank := fun i h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to p]
  refine le_trans (b:=∑ r ∈ S.image pecanRank, g r) (sum_le_sum ?_) ?_
  · intro r _
    calc ∑ m ∈ S with pecanRank m = r, X^pecanRank m
      _ = ∑ _m ∈ S with pecanRank _m = r, X^r := by
        exact sum_congr rfl fun m h => by rw [(mem_filter.mp h).2]
      _ ≤ g r := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast pecan_card S r)
          (pow_nonneg l _)
  · exact w.sum_le_tsum _ (fun j _ => by exact mul_nonneg (by positivity) (pow_nonneg l j))

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma pecan_separate (u : 0 < q) (p : ℕ) :
    1 ≤ (2:ℝ)^p*balsamGap q p := by
  have t : 3^q ≠ 2^p := by
    intro e
    have d : 3 ∣ 2^p := e ▸ dvd_pow_self 3 (by omega : q ≠ 0)
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  rw [balsamGap,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p),
    mul_div_cancel₀ _ (by positivity),le_abs]
  rcases lt_or_gt_of_ne t with l|l
  · have h : (3:ℝ)^q + 1 ≤ 2^p := by exact_mod_cast l
    exact Or.inr (by linarith)
  · have h : (2:ℝ)^p + 1 ≤ 3^q := by exact_mod_cast l
    exact Or.inl (by linarith)

theorem pecan_height (m : ℕ) :
    m+1 ≤ 4*4^pecanRank m := by
  let r := pecanRank m
  have y : r < 4^r :=
    (Nat.lt_two_pow_self (n:=r)).trans_le (Nat.pow_le_pow_left (by decide) r)
  change m+1 ≤ 4*4^r
  by_cases a : 3*r+4 ≤ m
  · obtain ⟨q,p,u,b,v,w⟩ := pecan_later a (pecan_fail m)
    have z := pecan_separate u p
    have c : 0 < balsamGap q p := pos_of_mul_pos_right
      (zero_lt_one.trans_le z) (by positivity)
    have t : m-r ≤ p := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      ((mul_le_mul_iff_left₀ c).mp (w.trans z))
    rw [pow_mul,show (2:ℕ)^2 = 4 by decide] at b
    have e := balsam_gap_small u v
    omega
  omega

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


noncomputable def pecanWeight (m : ℕ) := (1/2:ℝ)^pecanRank m

lemma pecan_pos (m : ℕ) : 0 < pecanWeight m := by
  unfold pecanWeight
  positivity

theorem pecan_power {a b : ℝ} (u : 0 ≤ a) (v : 2*a < b) :
    Summable fun m : ℕ => ((m:ℝ)+1)^a * (pecanWeight m)^b := by
  have t : (4:ℝ)^a * (1/2:ℝ)^b < 1 := by
    rw [one_div,Real.inv_rpow (by norm_num),← div_eq_mul_inv,
      div_lt_iff₀ (by positivity), one_mul, show (4:ℝ) = 2^(2:ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num),Nat.cast_ofNat]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) v
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by positivity) (Real.rpow_nonneg (pecan_pos m).le b)) ?_
    ((pecan_geometric (by positivity) t).mul_left ((4:ℝ)^a))
  intro m
  have z : ((m:ℝ)+1)^a ≤ (4*4^pecanRank m:ℝ)^a :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast pecan_height m) u
  refine (mul_le_mul_of_nonneg_right z (Real.rpow_nonneg (pecan_pos m).le b)).trans (le_of_eq ?_)
  rw [pecanWeight,Real.mul_rpow (by norm_num) (by positivity),mul_pow,mul_assoc,
    ← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast_mul (by norm_num),
    mul_comm _ a,mul_comm _ b,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_mul_natCast (by norm_num)]

theorem pecan_summable : Summable pecanWeight :=
  pecan_geometric (by norm_num) (by norm_num)

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma pecan_gain {q d R T x : ℝ} (p : 0 < q) (y : 0 < R) (t : 0 ≤ T) (c : 0 < C)
    (u : q*T ≤ R) (b : R*T*d ≤ q)
    (z : q*R^2*x ≤ C*q^2+16*R^2*d) :
    R*T*x ≤ C+16 := by
  apply (mul_le_mul_iff_right₀ (mul_pos p y)).mp
  have v := mul_le_mul_of_nonneg_left u (mul_pos c p).le
  have w := mul_le_mul_of_nonneg_left b y.le
  linarith only [v,w,mul_le_mul_of_nonneg_left z t]

lemma pecan_scale (a : 4 ≤ m) :
    ∃ r : ℕ, PecanGood m r ∧ pecanRank m = r+1 := by
  have t : 0 < pecanRank m := by
    by_contra! h
    have d := pecan_fail m
    rw [Nat.eq_zero_of_le_zero h] at d
    have e := pecan_spread (by omega : 3*0+4 ≤ m) d d
    omega
  exact ⟨pecanRank m - 1,pecan_earlier (by omega),by omega⟩

lemma pecan_read (v : PecanGood m r) :
    ∃ q p : ℕ, 0 < q ∧ (q:ℝ)*2^r ≤ 2^m ∧ balsamGap q p ≤ 1/10 ∧
      (2:ℝ)^m*2^r*balsamGap q p ≤ q := by
  obtain ⟨e,q,p,u,b,y,w⟩ := v
  rw [pow_add] at w
  refine ⟨q,p,u,?_,y,w⟩
  have l := Nat.mul_le_mul_right (2^r) b
  rw [← pow_add,Nat.sub_add_cancel e] at l
  exact_mod_cast l

lemma pecan_return (b : pecanRank m = r+1)
    (t : (2:ℝ)^m*2^r*X ≤ Y) : 2^m*X ≤ 2*Y*pecanWeight m := by
  rw [pecanWeight,b,one_div, inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_succ]
  linarith only [t]

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


theorem pecan_delta :
    ∃ (M : ℕ) (B : ℝ), 0 < B ∧
    ∀ m ≥ M, ∀ N ≥ 2^(10*(2^m)^2), ∀ f, BalsamStable f →
    (2:ℝ)^m*|balsamDelta f N| ≤ B*pecanWeight m := by
  obtain ⟨D,C,d,c,t⟩ := balsam_price
  refine ⟨D+4,2*(C+16),by positivity,fun m e N n f h => ?_⟩
  obtain ⟨r,y,g⟩ := pecan_scale (by omega : 4 ≤ m)
  obtain ⟨q,p,u,b,l,v⟩ := pecan_read y
  have a : D ≤ (2^m)^2 := by
    have z := Nat.lt_two_pow_self (n:=m)
    nlinarith
  have w := t ((2^m)^2) N q p a n u l f h
  push_cast at w
  exact pecan_return g
    (pecan_gain (by positivity) (by positivity) (by positivity) c b v w)

lemma pecan_floor (m : ℕ) : 1 ≤ 2*(2:ℝ)^m*pecanWeight m := by
  have t : pecanRank m ≤ m+1 :=
    Nat.find_min' (pecan_fails m) (fun h => (Nat.not_succ_le_self m) h.1)
  rw [pecanWeight,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul,
    ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) t

end CollatzConjecture.Ceiling.SummableDilationError

namespace CollatzConjecture.Ceiling.SummableDilationError
open Finset Filter Topology InvariantDensity TaoDensity RelativeEndpointTripling CentralParityBit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma pecan_half (p : 0 < X) (c : 0 < C) (y : 1 ≤ 2*X*W)
    (u : X*|Z-Y| ≤ B*W) (a : |X^2*θ-X^2*Y-1/2*(X^2*Z-X^2*Y)| ≤ C) :
    X*|Y-θ| ≤ (2*C+B/2)*W := by
  apply (mul_le_mul_iff_right₀ p).mp
  rw [← mul_assoc,← sq,← abs_of_nonneg (sq_nonneg X),← abs_mul,abs_le]
  have z := mul_le_mul_of_nonneg_left u p.le
  rw [← mul_assoc,← sq,← abs_of_nonneg (sq_nonneg X),← abs_mul,abs_le] at z
  rw [abs_le] at a
  have t := mul_le_mul_of_nonneg_left y c.le
  constructor <;> linarith only [a.1,a.2,z.1,z.2,t]

theorem pecan_double :
    ∃ (M : ℕ) (B : ℝ), 0 < B ∧
    ∀ m ≥ M, ∀ N ≥ 2^(10*(2^m)^2), ∀ f, BalsamStable f →
    (2:ℝ)^m*|Av f N - Av f (2*N)| ≤ B*pecanWeight m := by
  obtain ⟨D,C,d,c,t⟩ := balsam_steps
  obtain ⟨M,B,b,u⟩ := pecan_delta
  refine ⟨D+M,2*C+B/2,by positivity,fun m e N n f h => ?_⟩
  have a : D ≤ (2^m)^2 := by
    have z := Nat.lt_two_pow_self (n:=m)
    nlinarith
  have l := ((t _ a f h).1 N n).1
  unfold balsamD at l
  push_cast at l
  exact pecan_half (by positivity) c (pecan_floor m) (u m (by omega) N n f h) l

end CollatzConjecture.Ceiling.SummableDilationError
