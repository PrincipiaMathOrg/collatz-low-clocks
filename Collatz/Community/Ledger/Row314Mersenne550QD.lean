/- Mersenne550 QD free meeting identities (lean-4bd033d77b7d).
   Standalone, no imports. Shortcut step T and Q-equivalence under invariant P. -/
namespace Row314Mersenne550QD

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem T_even2 (a b r : Nat) : T (2 * a + (2 * b) * r) = a + b * r := by
  have h : 2 * a + (2 * b) * r = 2 * (a + b * r) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [h]
  unfold T
  simp

theorem T_odd2 (a b r : Nat) : T ((2 * a + 1) + (2 * b) * r) = (3 * a + 2) + (3 * b) * r := by
  have h : (2 * a + 1) + (2 * b) * r = 2 * (a + b * r) + 1 := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h]
  unfold T
  simp [Nat.mul_assoc]
  omega

def D (r : Nat) : Nat := 363358 + 1327104 * r
def G (r : Nat) : Nat := 1291942 + 4718592 * r
def E (r : Nat) : Nat := 1937908 + 7077888 * r
def endpoint (r : Nat) : Nat := 48503 + 177147 * r

theorem D_step0 (r : Nat) : T (363358 + 1327104 * r) = 181679 + 663552 * r := T_even2 181679 663552 r
theorem D_step1 (r : Nat) : T (181679 + 663552 * r) = 272519 + 995328 * r := T_odd2 90839 331776 r
theorem D_step2 (r : Nat) : T (272519 + 995328 * r) = 408779 + 1492992 * r := T_odd2 136259 497664 r
theorem D_step3 (r : Nat) : T (408779 + 1492992 * r) = 613169 + 2239488 * r := T_odd2 204389 746496 r
theorem D_step4 (r : Nat) : T (613169 + 2239488 * r) = 919754 + 3359232 * r := T_odd2 306584 1119744 r
theorem D_step5 (r : Nat) : T (919754 + 3359232 * r) = 459877 + 1679616 * r := T_even2 459877 1679616 r
theorem D_step6 (r : Nat) : T (459877 + 1679616 * r) = 689816 + 2519424 * r := T_odd2 229938 839808 r
theorem D_step7 (r : Nat) : T (689816 + 2519424 * r) = 344908 + 1259712 * r := T_even2 344908 1259712 r
theorem D_step8 (r : Nat) : T (344908 + 1259712 * r) = 172454 + 629856 * r := T_even2 172454 629856 r
theorem D_step9 (r : Nat) : T (172454 + 629856 * r) = 86227 + 314928 * r := T_even2 86227 314928 r
theorem D_step10 (r : Nat) : T (86227 + 314928 * r) = 129341 + 472392 * r := T_odd2 43113 157464 r
theorem D_step11 (r : Nat) : T (129341 + 472392 * r) = 194012 + 708588 * r := T_odd2 64670 236196 r
theorem D_step12 (r : Nat) : T (194012 + 708588 * r) = 97006 + 354294 * r := T_even2 97006 354294 r
theorem D_step13 (r : Nat) : T (97006 + 354294 * r) = 48503 + 177147 * r := T_even2 48503 177147 r

theorem D_iter (r : Nat) : iter 14 (363358 + 1327104 * r) = endpoint r := by
  show iter 14 (363358 + 1327104 * r) = 48503 + 177147 * r
  show iter 13 (T (363358 + 1327104 * r)) = 48503 + 177147 * r
  rw [D_step0]
  show iter 12 (T (181679 + 663552 * r)) = 48503 + 177147 * r
  rw [D_step1]
  show iter 11 (T (272519 + 995328 * r)) = 48503 + 177147 * r
  rw [D_step2]
  show iter 10 (T (408779 + 1492992 * r)) = 48503 + 177147 * r
  rw [D_step3]
  show iter 9 (T (613169 + 2239488 * r)) = 48503 + 177147 * r
  rw [D_step4]
  show iter 8 (T (919754 + 3359232 * r)) = 48503 + 177147 * r
  rw [D_step5]
  show iter 7 (T (459877 + 1679616 * r)) = 48503 + 177147 * r
  rw [D_step6]
  show iter 6 (T (689816 + 2519424 * r)) = 48503 + 177147 * r
  rw [D_step7]
  show iter 5 (T (344908 + 1259712 * r)) = 48503 + 177147 * r
  rw [D_step8]
  show iter 4 (T (172454 + 629856 * r)) = 48503 + 177147 * r
  rw [D_step9]
  show iter 3 (T (86227 + 314928 * r)) = 48503 + 177147 * r
  rw [D_step10]
  show iter 2 (T (129341 + 472392 * r)) = 48503 + 177147 * r
  rw [D_step11]
  show iter 1 (T (194012 + 708588 * r)) = 48503 + 177147 * r
  rw [D_step12]
  show iter 0 (T (97006 + 354294 * r)) = 48503 + 177147 * r
  rw [D_step13]
  rfl

theorem Dupper_step0 (r : Nat) : T (3270221 + 11943936 * r) = 4905332 + 17915904 * r := T_odd2 1635110 5971968 r
theorem Dupper_step1 (r : Nat) : T (4905332 + 17915904 * r) = 2452666 + 8957952 * r := T_even2 2452666 8957952 r
theorem Dupper_step2 (r : Nat) : T (2452666 + 8957952 * r) = 1226333 + 4478976 * r := T_even2 1226333 4478976 r
theorem Dupper_step3 (r : Nat) : T (1226333 + 4478976 * r) = 1839500 + 6718464 * r := T_odd2 613166 2239488 r
theorem Dupper_step4 (r : Nat) : T (1839500 + 6718464 * r) = 919750 + 3359232 * r := T_even2 919750 3359232 r
theorem Dupper_step5 (r : Nat) : T (919750 + 3359232 * r) = 459875 + 1679616 * r := T_even2 459875 1679616 r
theorem Dupper_step6 (r : Nat) : T (459875 + 1679616 * r) = 689813 + 2519424 * r := T_odd2 229937 839808 r
theorem Dupper_step7 (r : Nat) : T (689813 + 2519424 * r) = 1034720 + 3779136 * r := T_odd2 344906 1259712 r
theorem Dupper_step8 (r : Nat) : T (1034720 + 3779136 * r) = 517360 + 1889568 * r := T_even2 517360 1889568 r
theorem Dupper_step9 (r : Nat) : T (517360 + 1889568 * r) = 258680 + 944784 * r := T_even2 258680 944784 r
theorem Dupper_step10 (r : Nat) : T (258680 + 944784 * r) = 129340 + 472392 * r := T_even2 129340 472392 r
theorem Dupper_step11 (r : Nat) : T (129340 + 472392 * r) = 64670 + 236196 * r := T_even2 64670 236196 r
theorem Dupper_step12 (r : Nat) : T (64670 + 236196 * r) = 32335 + 118098 * r := T_even2 32335 118098 r
theorem Dupper_step13 (r : Nat) : T (32335 + 118098 * r) = 48503 + 177147 * r := T_odd2 16167 59049 r

theorem Dupper_iter (r : Nat) : iter 14 (3270221 + 11943936 * r) = endpoint r := by
  show iter 14 (3270221 + 11943936 * r) = 48503 + 177147 * r
  show iter 13 (T (3270221 + 11943936 * r)) = 48503 + 177147 * r
  rw [Dupper_step0]
  show iter 12 (T (4905332 + 17915904 * r)) = 48503 + 177147 * r
  rw [Dupper_step1]
  show iter 11 (T (2452666 + 8957952 * r)) = 48503 + 177147 * r
  rw [Dupper_step2]
  show iter 10 (T (1226333 + 4478976 * r)) = 48503 + 177147 * r
  rw [Dupper_step3]
  show iter 9 (T (1839500 + 6718464 * r)) = 48503 + 177147 * r
  rw [Dupper_step4]
  show iter 8 (T (919750 + 3359232 * r)) = 48503 + 177147 * r
  rw [Dupper_step5]
  show iter 7 (T (459875 + 1679616 * r)) = 48503 + 177147 * r
  rw [Dupper_step6]
  show iter 6 (T (689813 + 2519424 * r)) = 48503 + 177147 * r
  rw [Dupper_step7]
  show iter 5 (T (1034720 + 3779136 * r)) = 48503 + 177147 * r
  rw [Dupper_step8]
  show iter 4 (T (517360 + 1889568 * r)) = 48503 + 177147 * r
  rw [Dupper_step9]
  show iter 3 (T (258680 + 944784 * r)) = 48503 + 177147 * r
  rw [Dupper_step10]
  show iter 2 (T (129340 + 472392 * r)) = 48503 + 177147 * r
  rw [Dupper_step11]
  show iter 1 (T (64670 + 236196 * r)) = 48503 + 177147 * r
  rw [Dupper_step12]
  show iter 0 (T (32335 + 118098 * r)) = 48503 + 177147 * r
  rw [Dupper_step13]
  rfl

theorem G_step0 (r : Nat) : T (1291942 + 4718592 * r) = 645971 + 2359296 * r := T_even2 645971 2359296 r
theorem G_step1 (r : Nat) : T (645971 + 2359296 * r) = 968957 + 3538944 * r := T_odd2 322985 1179648 r
theorem G_step2 (r : Nat) : T (968957 + 3538944 * r) = 1453436 + 5308416 * r := T_odd2 484478 1769472 r
theorem G_step3 (r : Nat) : T (1453436 + 5308416 * r) = 726718 + 2654208 * r := T_even2 726718 2654208 r
theorem G_step4 (r : Nat) : T (726718 + 2654208 * r) = 363359 + 1327104 * r := T_even2 363359 1327104 r
theorem G_step5 (r : Nat) : T (363359 + 1327104 * r) = 545039 + 1990656 * r := T_odd2 181679 663552 r
theorem G_step6 (r : Nat) : T (545039 + 1990656 * r) = 817559 + 2985984 * r := T_odd2 272519 995328 r
theorem G_step7 (r : Nat) : T (817559 + 2985984 * r) = 1226339 + 4478976 * r := T_odd2 408779 1492992 r
theorem G_step8 (r : Nat) : T (1226339 + 4478976 * r) = 1839509 + 6718464 * r := T_odd2 613169 2239488 r
theorem G_step9 (r : Nat) : T (1839509 + 6718464 * r) = 2759264 + 10077696 * r := T_odd2 919754 3359232 r
theorem G_step10 (r : Nat) : T (2759264 + 10077696 * r) = 1379632 + 5038848 * r := T_even2 1379632 5038848 r
theorem G_step11 (r : Nat) : T (1379632 + 5038848 * r) = 689816 + 2519424 * r := T_even2 689816 2519424 r
theorem G_step12 (r : Nat) : T (689816 + 2519424 * r) = 344908 + 1259712 * r := T_even2 344908 1259712 r
theorem G_step13 (r : Nat) : T (344908 + 1259712 * r) = 172454 + 629856 * r := T_even2 172454 629856 r
theorem G_step14 (r : Nat) : T (172454 + 629856 * r) = 86227 + 314928 * r := T_even2 86227 314928 r
theorem G_step15 (r : Nat) : T (86227 + 314928 * r) = 129341 + 472392 * r := T_odd2 43113 157464 r
theorem G_step16 (r : Nat) : T (129341 + 472392 * r) = 194012 + 708588 * r := T_odd2 64670 236196 r
theorem G_step17 (r : Nat) : T (194012 + 708588 * r) = 97006 + 354294 * r := T_even2 97006 354294 r
theorem G_step18 (r : Nat) : T (97006 + 354294 * r) = 48503 + 177147 * r := T_even2 48503 177147 r

theorem G_iter (r : Nat) : iter 19 (1291942 + 4718592 * r) = endpoint r := by
  show iter 19 (1291942 + 4718592 * r) = 48503 + 177147 * r
  show iter 18 (T (1291942 + 4718592 * r)) = 48503 + 177147 * r
  rw [G_step0]
  show iter 17 (T (645971 + 2359296 * r)) = 48503 + 177147 * r
  rw [G_step1]
  show iter 16 (T (968957 + 3538944 * r)) = 48503 + 177147 * r
  rw [G_step2]
  show iter 15 (T (1453436 + 5308416 * r)) = 48503 + 177147 * r
  rw [G_step3]
  show iter 14 (T (726718 + 2654208 * r)) = 48503 + 177147 * r
  rw [G_step4]
  show iter 13 (T (363359 + 1327104 * r)) = 48503 + 177147 * r
  rw [G_step5]
  show iter 12 (T (545039 + 1990656 * r)) = 48503 + 177147 * r
  rw [G_step6]
  show iter 11 (T (817559 + 2985984 * r)) = 48503 + 177147 * r
  rw [G_step7]
  show iter 10 (T (1226339 + 4478976 * r)) = 48503 + 177147 * r
  rw [G_step8]
  show iter 9 (T (1839509 + 6718464 * r)) = 48503 + 177147 * r
  rw [G_step9]
  show iter 8 (T (2759264 + 10077696 * r)) = 48503 + 177147 * r
  rw [G_step10]
  show iter 7 (T (1379632 + 5038848 * r)) = 48503 + 177147 * r
  rw [G_step11]
  show iter 6 (T (689816 + 2519424 * r)) = 48503 + 177147 * r
  rw [G_step12]
  show iter 5 (T (344908 + 1259712 * r)) = 48503 + 177147 * r
  rw [G_step13]
  show iter 4 (T (172454 + 629856 * r)) = 48503 + 177147 * r
  rw [G_step14]
  show iter 3 (T (86227 + 314928 * r)) = 48503 + 177147 * r
  rw [G_step15]
  show iter 2 (T (129341 + 472392 * r)) = 48503 + 177147 * r
  rw [G_step16]
  show iter 1 (T (194012 + 708588 * r)) = 48503 + 177147 * r
  rw [G_step17]
  show iter 0 (T (97006 + 354294 * r)) = 48503 + 177147 * r
  rw [G_step18]
  rfl

theorem Gupper_step0 (r : Nat) : T (11627477 + 42467328 * r) = 17441216 + 63700992 * r := T_odd2 5813738 21233664 r
theorem Gupper_step1 (r : Nat) : T (17441216 + 63700992 * r) = 8720608 + 31850496 * r := T_even2 8720608 31850496 r
theorem Gupper_step2 (r : Nat) : T (8720608 + 31850496 * r) = 4360304 + 15925248 * r := T_even2 4360304 15925248 r
theorem Gupper_step3 (r : Nat) : T (4360304 + 15925248 * r) = 2180152 + 7962624 * r := T_even2 2180152 7962624 r
theorem Gupper_step4 (r : Nat) : T (2180152 + 7962624 * r) = 1090076 + 3981312 * r := T_even2 1090076 3981312 r
theorem Gupper_step5 (r : Nat) : T (1090076 + 3981312 * r) = 545038 + 1990656 * r := T_even2 545038 1990656 r
theorem Gupper_step6 (r : Nat) : T (545038 + 1990656 * r) = 272519 + 995328 * r := T_even2 272519 995328 r
theorem Gupper_step7 (r : Nat) : T (272519 + 995328 * r) = 408779 + 1492992 * r := T_odd2 136259 497664 r
theorem Gupper_step8 (r : Nat) : T (408779 + 1492992 * r) = 613169 + 2239488 * r := T_odd2 204389 746496 r
theorem Gupper_step9 (r : Nat) : T (613169 + 2239488 * r) = 919754 + 3359232 * r := T_odd2 306584 1119744 r
theorem Gupper_step10 (r : Nat) : T (919754 + 3359232 * r) = 459877 + 1679616 * r := T_even2 459877 1679616 r
theorem Gupper_step11 (r : Nat) : T (459877 + 1679616 * r) = 689816 + 2519424 * r := T_odd2 229938 839808 r
theorem Gupper_step12 (r : Nat) : T (689816 + 2519424 * r) = 344908 + 1259712 * r := T_even2 344908 1259712 r
theorem Gupper_step13 (r : Nat) : T (344908 + 1259712 * r) = 172454 + 629856 * r := T_even2 172454 629856 r
theorem Gupper_step14 (r : Nat) : T (172454 + 629856 * r) = 86227 + 314928 * r := T_even2 86227 314928 r
theorem Gupper_step15 (r : Nat) : T (86227 + 314928 * r) = 129341 + 472392 * r := T_odd2 43113 157464 r
theorem Gupper_step16 (r : Nat) : T (129341 + 472392 * r) = 194012 + 708588 * r := T_odd2 64670 236196 r
theorem Gupper_step17 (r : Nat) : T (194012 + 708588 * r) = 97006 + 354294 * r := T_even2 97006 354294 r
theorem Gupper_step18 (r : Nat) : T (97006 + 354294 * r) = 48503 + 177147 * r := T_even2 48503 177147 r

theorem Gupper_iter (r : Nat) : iter 19 (11627477 + 42467328 * r) = endpoint r := by
  show iter 19 (11627477 + 42467328 * r) = 48503 + 177147 * r
  show iter 18 (T (11627477 + 42467328 * r)) = 48503 + 177147 * r
  rw [Gupper_step0]
  show iter 17 (T (17441216 + 63700992 * r)) = 48503 + 177147 * r
  rw [Gupper_step1]
  show iter 16 (T (8720608 + 31850496 * r)) = 48503 + 177147 * r
  rw [Gupper_step2]
  show iter 15 (T (4360304 + 15925248 * r)) = 48503 + 177147 * r
  rw [Gupper_step3]
  show iter 14 (T (2180152 + 7962624 * r)) = 48503 + 177147 * r
  rw [Gupper_step4]
  show iter 13 (T (1090076 + 3981312 * r)) = 48503 + 177147 * r
  rw [Gupper_step5]
  show iter 12 (T (545038 + 1990656 * r)) = 48503 + 177147 * r
  rw [Gupper_step6]
  show iter 11 (T (272519 + 995328 * r)) = 48503 + 177147 * r
  rw [Gupper_step7]
  show iter 10 (T (408779 + 1492992 * r)) = 48503 + 177147 * r
  rw [Gupper_step8]
  show iter 9 (T (613169 + 2239488 * r)) = 48503 + 177147 * r
  rw [Gupper_step9]
  show iter 8 (T (919754 + 3359232 * r)) = 48503 + 177147 * r
  rw [Gupper_step10]
  show iter 7 (T (459877 + 1679616 * r)) = 48503 + 177147 * r
  rw [Gupper_step11]
  show iter 6 (T (689816 + 2519424 * r)) = 48503 + 177147 * r
  rw [Gupper_step12]
  show iter 5 (T (344908 + 1259712 * r)) = 48503 + 177147 * r
  rw [Gupper_step13]
  show iter 4 (T (172454 + 629856 * r)) = 48503 + 177147 * r
  rw [Gupper_step14]
  show iter 3 (T (86227 + 314928 * r)) = 48503 + 177147 * r
  rw [Gupper_step15]
  show iter 2 (T (129341 + 472392 * r)) = 48503 + 177147 * r
  rw [Gupper_step16]
  show iter 1 (T (194012 + 708588 * r)) = 48503 + 177147 * r
  rw [Gupper_step17]
  show iter 0 (T (97006 + 354294 * r)) = 48503 + 177147 * r
  rw [Gupper_step18]
  rfl

theorem E_step0 (r : Nat) : T (1937908 + 7077888 * r) = 968954 + 3538944 * r := T_even2 968954 3538944 r
theorem E_step1 (r : Nat) : T (968954 + 3538944 * r) = 484477 + 1769472 * r := T_even2 484477 1769472 r
theorem E_step2 (r : Nat) : T (484477 + 1769472 * r) = 726716 + 2654208 * r := T_odd2 242238 884736 r
theorem E_step3 (r : Nat) : T (726716 + 2654208 * r) = 363358 + 1327104 * r := T_even2 363358 1327104 r
theorem E_step4 (r : Nat) : T (363358 + 1327104 * r) = 181679 + 663552 * r := T_even2 181679 663552 r
theorem E_step5 (r : Nat) : T (181679 + 663552 * r) = 272519 + 995328 * r := T_odd2 90839 331776 r
theorem E_step6 (r : Nat) : T (272519 + 995328 * r) = 408779 + 1492992 * r := T_odd2 136259 497664 r
theorem E_step7 (r : Nat) : T (408779 + 1492992 * r) = 613169 + 2239488 * r := T_odd2 204389 746496 r
theorem E_step8 (r : Nat) : T (613169 + 2239488 * r) = 919754 + 3359232 * r := T_odd2 306584 1119744 r
theorem E_step9 (r : Nat) : T (919754 + 3359232 * r) = 459877 + 1679616 * r := T_even2 459877 1679616 r
theorem E_step10 (r : Nat) : T (459877 + 1679616 * r) = 689816 + 2519424 * r := T_odd2 229938 839808 r
theorem E_step11 (r : Nat) : T (689816 + 2519424 * r) = 344908 + 1259712 * r := T_even2 344908 1259712 r
theorem E_step12 (r : Nat) : T (344908 + 1259712 * r) = 172454 + 629856 * r := T_even2 172454 629856 r
theorem E_step13 (r : Nat) : T (172454 + 629856 * r) = 86227 + 314928 * r := T_even2 86227 314928 r
theorem E_step14 (r : Nat) : T (86227 + 314928 * r) = 129341 + 472392 * r := T_odd2 43113 157464 r
theorem E_step15 (r : Nat) : T (129341 + 472392 * r) = 194012 + 708588 * r := T_odd2 64670 236196 r
theorem E_step16 (r : Nat) : T (194012 + 708588 * r) = 97006 + 354294 * r := T_even2 97006 354294 r
theorem E_step17 (r : Nat) : T (97006 + 354294 * r) = 48503 + 177147 * r := T_even2 48503 177147 r

theorem E_iter (r : Nat) : iter 18 (1937908 + 7077888 * r) = endpoint r := by
  show iter 18 (1937908 + 7077888 * r) = 48503 + 177147 * r
  show iter 17 (T (1937908 + 7077888 * r)) = 48503 + 177147 * r
  rw [E_step0]
  show iter 16 (T (968954 + 3538944 * r)) = 48503 + 177147 * r
  rw [E_step1]
  show iter 15 (T (484477 + 1769472 * r)) = 48503 + 177147 * r
  rw [E_step2]
  show iter 14 (T (726716 + 2654208 * r)) = 48503 + 177147 * r
  rw [E_step3]
  show iter 13 (T (363358 + 1327104 * r)) = 48503 + 177147 * r
  rw [E_step4]
  show iter 12 (T (181679 + 663552 * r)) = 48503 + 177147 * r
  rw [E_step5]
  show iter 11 (T (272519 + 995328 * r)) = 48503 + 177147 * r
  rw [E_step6]
  show iter 10 (T (408779 + 1492992 * r)) = 48503 + 177147 * r
  rw [E_step7]
  show iter 9 (T (613169 + 2239488 * r)) = 48503 + 177147 * r
  rw [E_step8]
  show iter 8 (T (919754 + 3359232 * r)) = 48503 + 177147 * r
  rw [E_step9]
  show iter 7 (T (459877 + 1679616 * r)) = 48503 + 177147 * r
  rw [E_step10]
  show iter 6 (T (689816 + 2519424 * r)) = 48503 + 177147 * r
  rw [E_step11]
  show iter 5 (T (344908 + 1259712 * r)) = 48503 + 177147 * r
  rw [E_step12]
  show iter 4 (T (172454 + 629856 * r)) = 48503 + 177147 * r
  rw [E_step13]
  show iter 3 (T (86227 + 314928 * r)) = 48503 + 177147 * r
  rw [E_step14]
  show iter 2 (T (129341 + 472392 * r)) = 48503 + 177147 * r
  rw [E_step15]
  show iter 1 (T (194012 + 708588 * r)) = 48503 + 177147 * r
  rw [E_step16]
  show iter 0 (T (97006 + 354294 * r)) = 48503 + 177147 * r
  rw [E_step17]
  rfl

theorem Eupper_step0 (r : Nat) : T (17441171 + 63700992 * r) = 26161757 + 95551488 * r := T_odd2 8720585 31850496 r
theorem Eupper_step1 (r : Nat) : T (26161757 + 95551488 * r) = 39242636 + 143327232 * r := T_odd2 13080878 47775744 r
theorem Eupper_step2 (r : Nat) : T (39242636 + 143327232 * r) = 19621318 + 71663616 * r := T_even2 19621318 71663616 r
theorem Eupper_step3 (r : Nat) : T (19621318 + 71663616 * r) = 9810659 + 35831808 * r := T_even2 9810659 35831808 r
theorem Eupper_step4 (r : Nat) : T (9810659 + 35831808 * r) = 14715989 + 53747712 * r := T_odd2 4905329 17915904 r
theorem Eupper_step5 (r : Nat) : T (14715989 + 53747712 * r) = 22073984 + 80621568 * r := T_odd2 7357994 26873856 r
theorem Eupper_step6 (r : Nat) : T (22073984 + 80621568 * r) = 11036992 + 40310784 * r := T_even2 11036992 40310784 r
theorem Eupper_step7 (r : Nat) : T (11036992 + 40310784 * r) = 5518496 + 20155392 * r := T_even2 5518496 20155392 r
theorem Eupper_step8 (r : Nat) : T (5518496 + 20155392 * r) = 2759248 + 10077696 * r := T_even2 2759248 10077696 r
theorem Eupper_step9 (r : Nat) : T (2759248 + 10077696 * r) = 1379624 + 5038848 * r := T_even2 1379624 5038848 r
theorem Eupper_step10 (r : Nat) : T (1379624 + 5038848 * r) = 689812 + 2519424 * r := T_even2 689812 2519424 r
theorem Eupper_step11 (r : Nat) : T (689812 + 2519424 * r) = 344906 + 1259712 * r := T_even2 344906 1259712 r
theorem Eupper_step12 (r : Nat) : T (344906 + 1259712 * r) = 172453 + 629856 * r := T_even2 172453 629856 r
theorem Eupper_step13 (r : Nat) : T (172453 + 629856 * r) = 258680 + 944784 * r := T_odd2 86226 314928 r
theorem Eupper_step14 (r : Nat) : T (258680 + 944784 * r) = 129340 + 472392 * r := T_even2 129340 472392 r
theorem Eupper_step15 (r : Nat) : T (129340 + 472392 * r) = 64670 + 236196 * r := T_even2 64670 236196 r
theorem Eupper_step16 (r : Nat) : T (64670 + 236196 * r) = 32335 + 118098 * r := T_even2 32335 118098 r
theorem Eupper_step17 (r : Nat) : T (32335 + 118098 * r) = 48503 + 177147 * r := T_odd2 16167 59049 r

theorem Eupper_iter (r : Nat) : iter 18 (17441171 + 63700992 * r) = endpoint r := by
  show iter 18 (17441171 + 63700992 * r) = 48503 + 177147 * r
  show iter 17 (T (17441171 + 63700992 * r)) = 48503 + 177147 * r
  rw [Eupper_step0]
  show iter 16 (T (26161757 + 95551488 * r)) = 48503 + 177147 * r
  rw [Eupper_step1]
  show iter 15 (T (39242636 + 143327232 * r)) = 48503 + 177147 * r
  rw [Eupper_step2]
  show iter 14 (T (19621318 + 71663616 * r)) = 48503 + 177147 * r
  rw [Eupper_step3]
  show iter 13 (T (9810659 + 35831808 * r)) = 48503 + 177147 * r
  rw [Eupper_step4]
  show iter 12 (T (14715989 + 53747712 * r)) = 48503 + 177147 * r
  rw [Eupper_step5]
  show iter 11 (T (22073984 + 80621568 * r)) = 48503 + 177147 * r
  rw [Eupper_step6]
  show iter 10 (T (11036992 + 40310784 * r)) = 48503 + 177147 * r
  rw [Eupper_step7]
  show iter 9 (T (5518496 + 20155392 * r)) = 48503 + 177147 * r
  rw [Eupper_step8]
  show iter 8 (T (2759248 + 10077696 * r)) = 48503 + 177147 * r
  rw [Eupper_step9]
  show iter 7 (T (1379624 + 5038848 * r)) = 48503 + 177147 * r
  rw [Eupper_step10]
  show iter 6 (T (689812 + 2519424 * r)) = 48503 + 177147 * r
  rw [Eupper_step11]
  show iter 5 (T (344906 + 1259712 * r)) = 48503 + 177147 * r
  rw [Eupper_step12]
  show iter 4 (T (172453 + 629856 * r)) = 48503 + 177147 * r
  rw [Eupper_step13]
  show iter 3 (T (258680 + 944784 * r)) = 48503 + 177147 * r
  rw [Eupper_step14]
  show iter 2 (T (129340 + 472392 * r)) = 48503 + 177147 * r
  rw [Eupper_step15]
  show iter 1 (T (64670 + 236196 * r)) = 48503 + 177147 * r
  rw [Eupper_step16]
  show iter 0 (T (32335 + 118098 * r)) = 48503 + 177147 * r
  rw [Eupper_step17]
  rfl

theorem D_meet (r : Nat) : iter 14 (D r) = iter 14 (9 * D r - 1) := by
  have h1 : iter 14 (D r) = endpoint r := D_iter r
  have h2 : iter 14 (9 * D r - 1) = endpoint r := by
    have : 9 * D r - 1 = 3270221 + 11943936 * r := by unfold D; omega
    rw [this]; exact Dupper_iter r
  rw [h1, h2]

theorem G_meet (r : Nat) : iter 19 (G r) = iter 19 (9 * G r - 1) := by
  have h1 : iter 19 (G r) = endpoint r := G_iter r
  have h2 : iter 19 (9 * G r - 1) = endpoint r := by
    have : 9 * G r - 1 = 11627477 + 42467328 * r := by unfold G; omega
    rw [this]; exact Gupper_iter r
  rw [h1, h2]

theorem E_meet (r : Nat) : iter 18 (E r) = iter 18 (9 * E r - 1) := by
  have h1 : iter 18 (E r) = endpoint r := E_iter r
  have h2 : iter 18 (9 * E r - 1) = endpoint r := by
    have : 9 * E r - 1 = 17441171 + 63700992 * r := by unfold E; omega
    rw [this]; exact Eupper_iter r
  rw [h1, h2]

/-- Q-equivalence form: under a T-invariant predicate P, meeting arms give
    P x ↔ P (9x-1) with no price/fee hypothesis. -/
theorem q_of_meet {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n))
    {x k : Nat} (meet : iter k x = iter k (9 * x - 1)) :
    P x ↔ P (9 * x - 1) := by
  have key : ∀ (k : Nat) (y : Nat), P y ↔ P (iter k y) := by
    intro k
    induction k with
    | zero => intro y; simp [iter]
    | succ k ih =>
      intro y
      show P y ↔ P (iter k (T y))
      exact (inv y).trans (ih (T y))
  rw [key k x, key k (9 * x - 1), meet]

theorem D_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    P (D r) ↔ P (9 * D r - 1) := q_of_meet inv (D_meet r)

theorem G_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    P (G r) ↔ P (9 * G r - 1) := q_of_meet inv (G_meet r)

theorem E_q {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (r : Nat) :
    P (E r) ↔ P (9 * E r - 1) := q_of_meet inv (E_meet r)

end Row314Mersenne550QD
