import Collatz.Community.Ledger.TriplingProfile214DataA
import Collatz.Community.Ledger.TriplingProfile214DataB

/-! The whole certificate tree for profile (2;1,4). -/

namespace CollatzConjecture.TriplingProfile214

def root : Cert := (T (T (T (T (H (T s0 s1) (H s2 s3 s4) (T s5 s6)) (H (T s7 s8) (T s9 s10) (H s11 s12 s13))) (T (H (H s14 s15 s16) (T s17 s18) (T s19 s20)) (H (T s21 s22) (H s23 s24 s25) (T s26 s27)))) (T (T (T (H s28 s29 s30) (H s31 s32 s33)) (T (H s34 s35 s36) (H s37 s38 s39))) (T (T (H s40 s41 s42) (H s43 s44 s45)) (T (H s46 s47 s48) (H s49 s50 s51))))) (T (T (T (H (H s52 s53 s54) (T s55 s56) (T s57 s58)) (T (H s59 s60 s61) (H s62 s63 s64))) (T (H (T s65 s66) (T s67 s68) (H s69 s70 s71)) (H (H s72 s73 s74) (T s75 s76) (T s77 s78)))) (T (T (T (H s79 s80 s81) (H s82 s83 s84)) (T (H s85 s86 s87) (H s88 s89 s90))) (T (H (H s91 s92 s93) (T s94 s95) (T s96 s97)) (H (T s98 s99) (H s100 s101 s102) (T s103 s104))))))

theorem root_leaves : leafCount root = 6042 := by decide +kernel

end CollatzConjecture.TriplingProfile214
