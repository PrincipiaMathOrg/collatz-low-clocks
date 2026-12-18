/- Explicit mu=1 contact chain arithmetic (lean-fedf4f056af6).
   Classification n-0b16f3c3b0. Standalone, no imports.

   For B(h) = 82 + 288h and f(h) = 46 + 162h on h = 226 mod 512,
   the shortcut map T satisfies T^8 B = T^4 f and
   T^10 (9f - 1) = T^14 (9B - 1).  Also f < B, f = 1 mod 9,
   f = 2098 mod 2304, and on the deep cylinder h = 10985698 mod 2^24
   f lies in the Interior gate (571723570, 301989888).
   Raised-avoidance is an explicit hypothesis in the final package;
   this file does not discharge any callback. -/
namespace Row314Mu1ContactChain

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def B (h : Nat) : Nat := 82 + 288 * h

def f (h : Nat) : Nat := 46 + 162 * h

theorem T_even {y : Nat} : T (2 * y) = y := by
  unfold T
  simp

theorem T_odd {y : Nat} : T (2 * y + 1) = 3 * y + 2 := by
  unfold T
  simp
  omega

theorem iter_succ (n x : Nat) : iter (n + 1) x = iter n (T x) := rfl

/-- Lower contact: on h = 226 + 512t, T^8 B = T^4 f = 20621 + 46656t.
    Parity words: B: E O E O O O E E; f: E O E O. -/
theorem lower_contact (t : Nat) :
    iter 8 (B (226 + 512 * t)) = 20621 + 46656 * t ∧
    iter 4 (f (226 + 512 * t)) = 20621 + 46656 * t := by
  constructor
  · have hB : B (226 + 512 * t) = 65170 + 147456 * t := by unfold B; omega
    rw [hB]
    rw [show 65170 + 147456 * t = 2 * (32585 + 73728 * t) by omega,
      iter_succ, T_even,
      show 32585 + 73728 * t = 2 * (16292 + 36864 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (16292 + 36864 * t) + 2 = 2 * (24439 + 55296 * t) by omega,
      iter_succ, T_even,
      show 24439 + 55296 * t = 2 * (12219 + 27648 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (12219 + 27648 * t) + 2 = 2 * (18329 + 41472 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (18329 + 41472 * t) + 2 = 2 * (27494 + 62208 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (27494 + 62208 * t) + 2 = 2 * (41242 + 93312 * t) by omega,
      iter_succ, T_even,
      show 41242 + 93312 * t = 2 * (20621 + 46656 * t) by omega,
      iter_succ, T_even]
    rfl
  · have hf : f (226 + 512 * t) = 36658 + 82944 * t := by unfold f; omega
    rw [hf]
    rw [show 36658 + 82944 * t = 2 * (18329 + 41472 * t) by omega,
      iter_succ, T_even,
      show 18329 + 41472 * t = 2 * (9164 + 20736 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (9164 + 20736 * t) + 2 = 2 * (13747 + 31104 * t) by omega,
      iter_succ, T_even,
      show 13747 + 31104 * t = 2 * (6873 + 15552 * t) + 1 by omega,
      iter_succ, T_odd]
    show 3 * (6873 + 15552 * t) + 2 = 20621 + 46656 * t
    omega

/-- Upper contact: on h = 226 + 512t,
    T^10 (9f - 1) = T^14 (9B - 1) = 78293 + 177147t.
    Parity words: 9f-1: O E O E E E O E O;
    9B-1: O E O E O O E E O O E E E. -/
theorem upper_contact (t : Nat) :
    iter 10 (9 * f (226 + 512 * t) - 1) = 78293 + 177147 * t ∧
    iter 14 (9 * B (226 + 512 * t) - 1) = 78293 + 177147 * t := by
  constructor
  · have hf : 9 * f (226 + 512 * t) - 1 = 329921 + 746496 * t := by unfold f; omega
    rw [hf]
    rw [show 329921 + 746496 * t = 2 * (164960 + 373248 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (164960 + 373248 * t) + 2 = 2 * (247441 + 559872 * t) by omega,
      iter_succ, T_even,
      show 247441 + 559872 * t = 2 * (123720 + 279936 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (123720 + 279936 * t) + 2 = 2 * (185581 + 419904 * t) by omega,
      iter_succ, T_even,
      show 185581 + 419904 * t = 2 * (92790 + 209952 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (92790 + 209952 * t) + 2 = 2 * (139186 + 314928 * t) by omega,
      iter_succ, T_even,
      show 139186 + 314928 * t = 2 * (69593 + 157464 * t) by omega,
      iter_succ, T_even,
      show 69593 + 157464 * t = 2 * (34796 + 78732 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (34796 + 78732 * t) + 2 = 2 * (52195 + 118098 * t) by omega,
      iter_succ, T_even,
      show 52195 + 118098 * t = 2 * (26097 + 59049 * t) + 1 by omega,
      iter_succ, T_odd]
    show 3 * (26097 + 59049 * t) + 2 = 78293 + 177147 * t
    omega
  · have hB : 9 * B (226 + 512 * t) - 1 = 586529 + 1327104 * t := by unfold B; omega
    rw [hB]
    rw [show 586529 + 1327104 * t = 2 * (293264 + 663552 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (293264 + 663552 * t) + 2 = 2 * (439897 + 995328 * t) by omega,
      iter_succ, T_even,
      show 439897 + 995328 * t = 2 * (219948 + 497664 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (219948 + 497664 * t) + 2 = 2 * (329923 + 746496 * t) by omega,
      iter_succ, T_even,
      show 329923 + 746496 * t = 2 * (164961 + 373248 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (164961 + 373248 * t) + 2 = 2 * (247442 + 559872 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (247442 + 559872 * t) + 2 = 2 * (371164 + 839808 * t) by omega,
      iter_succ, T_even,
      show 371164 + 839808 * t = 2 * (185582 + 419904 * t) by omega,
      iter_succ, T_even,
      show 185582 + 419904 * t = 2 * (92791 + 209952 * t) by omega,
      iter_succ, T_even,
      show 92791 + 209952 * t = 2 * (46395 + 104976 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (46395 + 104976 * t) + 2 = 2 * (69593 + 157464 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (69593 + 157464 * t) + 2 = 2 * (104390 + 236196 * t) + 1 by omega,
      iter_succ, T_odd,
      show 3 * (104390 + 236196 * t) + 2 = 2 * (156586 + 354294 * t) by omega,
      iter_succ, T_even,
      show 156586 + 354294 * t = 2 * (78293 + 177147 * t) by omega,
      iter_succ, T_even]
    rfl

theorem contacts (t : Nat) :
    iter 8 (B (226 + 512 * t)) = iter 4 (f (226 + 512 * t)) ∧
    iter 10 (9 * f (226 + 512 * t) - 1) =
      iter 14 (9 * B (226 + 512 * t) - 1) :=
  ⟨by rw [(lower_contact t).1, (lower_contact t).2],
   by rw [(upper_contact t).1, (upper_contact t).2]⟩

theorem f_lt_B (t : Nat) : f (226 + 512 * t) < B (226 + 512 * t) := by
  unfold f B
  omega

theorem f_mod9 (t : Nat) : f (226 + 512 * t) % 9 = 1 := by
  unfold f
  omega

theorem f_mod2304 (t : Nat) : f (226 + 512 * t) % 2304 = 2098 := by
  unfold f
  omega

/-- Deep-cylinder gate containment: h = 10985698 + 2^24 * u gives
    f(h) = 571723570 + 301989888 * (4 + 9u). -/
theorem gate_containment (u : Nat) :
    f (10985698 + 16777216 * u) =
      571723570 + 301989888 * (4 + 9 * u) := by
  unfold f
  omega

theorem deep_cylinder_mod512 (u : Nat) :
    (10985698 + 16777216 * u) % 512 = 226 := by
  omega

/-- Package with Raised-avoidance as explicit hypothesis, per goal. -/
theorem package {Raised : Nat → Prop} (t : Nat)
    (hraised : ¬ Raised (f (226 + 512 * t))) :
    iter 8 (B (226 + 512 * t)) = iter 4 (f (226 + 512 * t)) ∧
    iter 10 (9 * f (226 + 512 * t) - 1) =
      iter 14 (9 * B (226 + 512 * t) - 1) ∧
    f (226 + 512 * t) < B (226 + 512 * t) ∧
    f (226 + 512 * t) % 9 = 1 ∧
    f (226 + 512 * t) % 2304 = 2098 ∧
    ¬ Raised (f (226 + 512 * t)) :=
  ⟨(contacts t).1, (contacts t).2, f_lt_B t, f_mod9 t, f_mod2304 t, hraised⟩

#print axioms lower_contact
#print axioms upper_contact
#print axioms package
#print axioms gate_containment

end Row314Mu1ContactChain
