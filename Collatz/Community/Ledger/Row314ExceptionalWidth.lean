import Collatz.Ledger.TriplingLowerPositiveAffine

/-! # The exceptional pair has no smaller normalized width

For n-5df300fc0a and n-0e5ce419b2. A reverse traversal starts from
the smaller normalized endpoint. At widths below six it uses raw helpers.
At greater widths only the two six-step images have to be inspected.
Both orientations are allowed. The search is at the intercept alone,
then the first difference determines the full affine helper. -/
namespace CollatzConjecture.Row314ExceptionalWidth
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 48000
set_option maxHeartbeats 56000000

def X : ℕ := 613689489276119
def Y : ℕ := 93535968493
def base : ℕ := 16126576134864274
def rate : ℕ := 16231265527136256

private def scan (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, d, y => f d y
  | n+1, d, y => f d y && scan f n (d+1) (2*y) &&
      (if y%3=2 then scan f n (d+1) ((2*y-1)/3) else true)

private theorem preimage {z y : ℕ} (hit : T z = y) :
    z=2*y ∨ (y%3=2 ∧ z=(2*y-1)/3) := by
  simp only [shortcutStep,Nat.even_iff] at hit
  split at hit <;> omega

private theorem tested {f : ℕ → ℕ → Bool} {n d m x y : ℕ}
    (ok : scan f n d y = true) (le : m ≤ n) (hit : T^[m] x = y) :
    f (d+m) x = true := by
  induction n generalizing d y m with
  | zero =>
    have : m=0 := by omega
    subst m
    change x=y at hit
    subst y
    exact ok
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at ok
    cases m with
    | zero =>
      change x=y at hit
      subst y
      exact ok.1.1
    | succ m =>
      rw [iterate_succ_apply'] at hit
      rw [show d+m.succ=d+1+m by omega]
      rcases preimage hit with left | ⟨valid,right⟩
      · exact ih ok.1.2 (by omega) left
      · exact ih (by simpa only [ite_eq_left valid] using ok.2 :
          scan f n (d+1) ((2*y-1)/3)=true) (by omega) right

private def raw (m y : ℕ) : Bool :=
  decide (T^[m] (9*y-1) ≠ X) &&
  (if y%9=8 then decide (T^[m] ((y+1)/9) ≠ X) else true)

private def pair (d y : ℕ) : Bool :=
  (if y%81=26 then decide (T^[d] (9*y-28) ≠ X) else true) &&
  (if y%729=206 then
     decide (T^[d] ((y+28)/9) = X → d = 32 ∧ y = 183691781286188372)
   else true)

private theorem raw_check : scan raw 5 0 Y = true := by decide +kernel
private theorem pair_check : scan pair 32 0 Y = true := by decide +kernel

private theorem six (u : ℕ) :
    T^[6] (18+64*u) = 26+81*u ∧
    T^[6] (9*(18+64*u)-1) = 206+729*u := by
  rw [show 9*(18+64*u)-1=161+2^6*(9*u) by omega,show 64=2^6 by decide,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[6] 18=26 by decide +kernel,show T^[6] 161=206 by decide +kernel,
    show shortcutSlope 6 18=81 by decide +kernel,
    show shortcutSlope 6 161=81 by decide +kernel]
  constructor <;> omega

theorem unique_seed {a m : ℕ} (pos : 0<a) (le : m ≤ 38)
    (slot : 6 ≤ m → a%64=18)
    (hit : (T^[m] a = X ∧ T^[m] (9*a-1) = Y) ∨
           (T^[m] a = Y ∧ T^[m] (9*a-1) = X)) :
    m=38 ∧ a=base := by
  by_cases small : m ≤ 5
  · rcases hit with ⟨left,right⟩ | ⟨left,right⟩
    · have ok := tested raw_check small right
      have v : (9*a-1)%9=8 := by omega
      simp only [Nat.zero_add,raw,Bool.and_eq_true,ite_eq_left v,decide_eq_true_eq,
        show (9*a-1+1)/9=a by omega] at ok
      exact (ok.2 left).elim
    · have ok := tested raw_check small left
      simp only [Nat.zero_add,raw,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact (ok.1 right).elim
  have mod := slot (by omega)
  obtain ⟨u,rfl⟩ : ∃ u, a=18+64*u := ⟨a/64,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ d, m=d+6 := ⟨m-6,by omega⟩
  have lim : d ≤ 32 := by omega
  simp only [iterate_add_apply,(six u).1,(six u).2] at hit
  rcases hit with ⟨left,right⟩ | ⟨left,right⟩
  · have ok := tested pair_check lim right
    simp only [Nat.zero_add,pair,Bool.and_eq_true,
      ite_eq_left (show (206+729*u)%729=206 by omega),decide_eq_true_eq,
      show (206+729*u+28)/9=26+81*u by omega] at ok
    obtain ⟨dd,yy⟩ := ok.2 left
    unfold base
    omega
  · have ok := tested pair_check lim left
    simp only [Nat.zero_add,pair,Bool.and_eq_true,
      ite_eq_left (show (26+81*u)%81=26 by omega),decide_eq_true_eq,
      show 9*(26+81*u)-28=206+729*u by omega] at ok
    exact (ok.1 right).elim

def Aligned (a s m : ℕ) : Prop :=
  (∀ w : ℕ, T^[m] (a+s*w) = X+3^31*w ∧ T^[m] (9*(a+s*w)-1) = Y+3^23*w) ∨
  (∀ w : ℕ, T^[m] (a+s*w) = Y+3^23*w ∧ T^[m] (9*(a+s*w)-1) = X+3^31*w)

theorem unique_form {a s m : ℕ} (pos : 0<a) (le : m ≤ 38) (width : 2^m ∣ s)
    (slot : ∃ w, (a+s*w)%576=82) (meet : Aligned a s m) :
    m=38 ∧ a=base ∧ s=rate := by
  have phase : 6 ≤ m → a%64=18 := by
    intro big
    have dvd : 64 ∣ s := (show (2:ℕ)^6 ∣ 2^m from pow_dvd_pow 2 big).trans width
    obtain ⟨w,hw⟩ := slot
    have h : 64 ∣ s*w := dvd_mul_of_dvd_left dvd _
    omega
  have seed : (T^[m] a=X ∧ T^[m] (9*a-1)=Y) ∨ (T^[m] a=Y ∧ T^[m] (9*a-1)=X) := by
    rcases meet with straight|crossed
    · exact Or.inl (by simpa using straight 0)
    · exact Or.inr (by simpa using crossed 0)
  obtain ⟨rfl,rfl⟩ := unique_seed pos le phase seed
  refine ⟨rfl,rfl,?_⟩
  rcases meet with straight|crossed
  · have step := (straight 1).1
    obtain ⟨q,hq⟩ := width
    rw [Nat.mul_one,Nat.mul_one,hq,shortcutIterate_add_pow,
      show T^[38] base=X by decide +kernel,
      show shortcutSlope 38 base=10460353203 by decide +kernel] at step
    unfold rate
    norm_num at step hq
    omega
  · have bad : T^[38] base = Y := by simpa using (crossed 0).1
    exact (show T^[38] base ≠ Y by decide +kernel) bad |>.elim

#print axioms unique_seed
#print axioms unique_form
end CollatzConjecture.Row314ExceptionalWidth
