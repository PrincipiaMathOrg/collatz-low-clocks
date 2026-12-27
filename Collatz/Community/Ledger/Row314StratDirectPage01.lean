import Collatz.Community.Ledger.Row314StratDirectCore

namespace CollatzConjecture.Row314StratDirect
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

theorem ray209952_100644 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 20 ≤ price A X G (231885874+483729408*z)) (live : Live (231885874+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (231885874+483729408*z)) : Q P (231885874+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=158) (j:=204) (by decide +kernel)
  | succ t =>
    have he : 231885874+483729408*(t+1)=715615282+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨715615282,483729408⟩) (clock:=13) (gs:=[⟨⟨14296163122,9663676416⟩,30,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨715615282,483729408⟩) (g:=(⟨14296163122,9663676416⟩ : Form)) (amount:=1) (limit:=20) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨14296163122,9663676416⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (14296163122+9663676416*t)%4718592=8266546%4718592
        omega
      exact (Row314StratifiedPrice.of_A G (by change (14296163122+9663676416*t)%2304=2098; omega) (low_at (f:=(⟨14296163122,9663676416⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_86820 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 959 ≤ price A X G (200035378+483729408*z)) (live : Live (200035378+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (200035378+483729408*z)) : Q P (200035378+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=153) (j:=110) (by decide +kernel)
  | succ t =>
    have he : 200035378+483729408*(t+1)=683764786+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨683764786,483729408⟩) (clock:=13) (gs:=[⟨⟨655673840434,463856467968⟩,34,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨683764786,483729408⟩) (g:=(⟨655673840434,463856467968⟩ : Form)) (amount:=1) (limit:=959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨655673840434,463856467968⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (655673840434+463856467968*t)%28311552=34919218%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (655673840434+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨655673840434,463856467968⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_92868 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 120 ≤ price A X G (213969970+483729408*z)) (live : Live (213969970+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (213969970+483729408*z)) : Q P (213969970+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=131) (j:=131) (by decide +kernel)
  | succ t =>
    have he : 213969970+483729408*(t+1)=697699378+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨697699378,483729408⟩) (clock:=13) (gs:=[⟨⟨83629495090,57982058496⟩,31,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨697699378,483729408⟩) (g:=(⟨83629495090,57982058496⟩ : Form)) (amount:=1) (limit:=120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨83629495090,57982058496⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (83629495090+57982058496*t)%28311552=25482034%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (83629495090+57982058496*t)%2304=2098; omega) (low_at (f:=(⟨83629495090,57982058496⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_16836 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 959 ≤ price A X G (38792242+483729408*z)) (live : Live (38792242+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (38792242+483729408*z)) : Q P (38792242+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=119) (j:=133) (by decide +kernel)
  | succ t =>
    have he : 38792242+483729408*(t+1)=522521650+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨522521650,483729408⟩) (clock:=13) (gs:=[⟨⟨501055017778,463856467968⟩,34,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨522521650,483729408⟩) (g:=(⟨501055017778,463856467968⟩ : Form)) (amount:=1) (limit:=959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨501055017778,463856467968⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (501055017778+463856467968*t)%28311552=25482034%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (501055017778+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨501055017778,463856467968⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray331776_75627 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 108593741303 ≤ price A X G (174246706+764411904*z)) (live : Live (174246706+764411904*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (174246706+764411904*z)) : Q P (174246706+764411904*z) := by
  cases z with
  | zero => exact meet inv (i:=202) (j:=137) (by decide +kernel)
  | succ t =>
    have he : 174246706+764411904*(t+1)=938658610+764411904*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨938658610,764411904⟩) (clock:=20) (gs:=[⟨⟨94931992018,77309411328⟩,33,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨938658610,764411904⟩) (g:=(⟨94931992018,77309411328⟩ : Form)) (amount:=1073741824) (limit:=108593741303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314FootRank.Foot (value (⟨94931992018,77309411328⟩ : Form) t) := by
        refine ⟨Row314FootRank.b729_494,.of729_494,Row314FootRank.b729_494[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (94931992018+77309411328*t)%18874368=31669714%18874368
        omega
      exact ownlow G (g:=(⟨94931992018,77309411328⟩ : Form)) t (by decide +kernel) (by change (94931992018+77309411328*t)%576=82; omega) hit

theorem ray373248_173028 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 540 ≤ price A X G (398658610+859963392*z)) (live : Live (398658610+859963392*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (398658610+859963392*z)) : Q P (398658610+859963392*z) := by
  cases z with
  | zero => exact meet inv (i:=154) (j:=111) (by decide +kernel)
  | succ t =>
    have he : 398658610+859963392*(t+1)=1258622002+859963392*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨1258622002,859963392⟩) (clock:=17) (gs:=[⟨⟨678889313074,463856467968⟩,34,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨1258622002,859963392⟩) (g:=(⟨678889313074,463856467968⟩ : Form)) (amount:=1) (limit:=540) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨678889313074,463856467968⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (678889313074+463856467968*t)%28311552=34919218%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (678889313074+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨678889313074,463856467968⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray373248_297444 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 540 ≤ price A X G (685313074+859963392*z)) (live : Live (685313074+859963392*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (685313074+859963392*z)) : Q P (685313074+859963392*z) := by
  cases z with
  | zero => exact meet inv (i:=120) (j:=196) (by decide +kernel)
  | succ t =>
    have he : 685313074+859963392*(t+1)=1545276466+859963392*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨1545276466,859963392⟩) (clock:=17) (gs:=[⟨⟨833508135730,463856467968⟩,34,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨1545276466,859963392⟩) (g:=(⟨833508135730,463856467968⟩ : Form)) (amount:=1) (limit:=540) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨833508135730,463856467968⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (833508135730+463856467968*t)%28311552=16044850%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (833508135730+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨833508135730,463856467968⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

end CollatzConjecture.Row314StratDirect
