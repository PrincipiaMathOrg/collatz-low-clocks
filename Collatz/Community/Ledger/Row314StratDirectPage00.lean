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

theorem ray23328_14244 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 360 ≤ price A X G (32820274+53747712*z)) (live : Live (32820274+53747712*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (32820274+53747712*z)) : Q P (32820274+53747712*z) := by
  cases z with
  | zero => exact meet inv (i:=133) (j:=190) (by decide +kernel)
  | succ t =>
    have he : 32820274+53747712*(t+1)=86567986+53747712*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨86567986,53747712⟩) (clock:=13) (gs:=[⟨⟨31129325362,19327352832⟩,31,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨86567986,53747712⟩) (g:=(⟨31129325362,19327352832⟩ : Form)) (amount:=1) (limit:=360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨31129325362,19327352832⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (31129325362+19327352832*t)%18874368=24366898%18874368
        omega
      exact (Row314StratifiedPrice.of_A G (by change (31129325362+19327352832*t)%2304=2098; omega) (low_at (f:=(⟨31129325362,19327352832⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray73728_14126 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 67162546377947971930093 ≤ price A X G (32548402+169869312*z)) (live : Live (32548402+169869312*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (32548402+169869312*z)) : Q P (32548402+169869312*z) := by
  cases z with
  | zero => exact meet inv (i:=95) (j:=133) (by decide +kernel)
  | succ t =>
    have he : 32548402+169869312*(t+1)=202417714+169869312*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨202417714,169869312⟩) (clock:=21) (gs:=[⟨⟨368490207538,309237645312⟩,35,true⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨202417714,169869312⟩) (g:=(⟨368490207538,309237645312⟩ : Form)) (amount:=36893488147419103232) (limit:=67162546377947971930093) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314FootRank.Foot (value (⟨368490207538,309237645312⟩ : Form) t) := by
        refine ⟨Row314FootRank.b81_53,.of81_53,Row314FootRank.b81_53[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (368490207538+309237645312*t)%37748736=62544178%37748736
        omega
      exact Row314StratifiedPrice.of_foot G (by change (368490207538+309237645312*t)%2304=2098; omega) (low_at (f:=(⟨368490207538,309237645312⟩ : Form)) (by decide +kernel) t) hit

theorem ray124416_6569 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 18098957566 ≤ price A X G (15137074+286654464*z)) (live : Live (15137074+286654464*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (15137074+286654464*z)) : Q P (15137074+286654464*z) := by
  cases z with
  | zero => exact meet inv (i:=181) (j:=135) (by decide +kernel)
  | succ t =>
    have he : 15137074+286654464*(t+1)=301791538+286654464*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨301791538,286654464⟩) (clock:=17) (gs:=[⟨⟨5086988434,4831838208⟩,29,true⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨301791538,286654464⟩) (g:=(⟨5086988434,4831838208⟩ : Form)) (amount:=1073741824) (limit:=18098957566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314FootRank.Foot (value (⟨5086988434,4831838208⟩ : Form) t) := by
        refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (5086988434+4831838208*t)%147456=198802%147456
        omega
      exact ownlow G (g:=(⟨5086988434,4831838208⟩ : Form)) t (by decide +kernel) (by change (5086988434+4831838208*t)%576=82; omega) hit

theorem ray209952_162852 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 120 ≤ price A X G (375213106+483729408*z)) (live : Live (375213106+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (375213106+483729408*z)) : Q P (375213106+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=230) (j:=230) (by decide +kernel)
  | succ t =>
    have he : 375213106+483729408*(t+1)=858942514+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨858942514,483729408⟩) (clock:=13) (gs:=[⟨⟨102956847922,57982058496⟩,31,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨858942514,483729408⟩) (g:=(⟨102956847922,57982058496⟩ : Form)) (amount:=1) (limit:=120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨102956847922,57982058496⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (102956847922+57982058496*t)%28311552=16044850%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (102956847922+57982058496*t)%2304=2098; omega) (low_at (f:=(⟨102956847922,57982058496⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_22884 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 120 ≤ price A X G (52726834+483729408*z)) (live : Live (52726834+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (52726834+483729408*z)) : Q P (52726834+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=159) (j:=102) (by decide +kernel)
  | succ t =>
    have he : 52726834+483729408*(t+1)=536456242+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨536456242,483729408⟩) (clock:=13) (gs:=[⟨⟨64302142258,57982058496⟩,31,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨536456242,483729408⟩) (g:=(⟨64302142258,57982058496⟩ : Form)) (amount:=1) (limit:=120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨64302142258,57982058496⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (64302142258+57982058496*t)%28311552=34919218%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (64302142258+57982058496*t)%2304=2098; omega) (low_at (f:=(⟨64302142258,57982058496⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_149028 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 160 ≤ price A X G (343362610+483729408*z)) (live : Live (343362610+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (343362610+483729408*z)) : Q P (343362610+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=119) (j:=195) (by decide +kernel)
  | succ t =>
    have he : 343362610+483729408*(t+1)=827092018+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨827092018,483729408⟩) (clock:=13) (gs:=[⟨⟨132185465650,77309411328⟩,33,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨827092018,483729408⟩) (g:=(⟨132185465650,77309411328⟩ : Form)) (amount:=1) (limit:=160) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨132185465650,77309411328⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (132185465650+77309411328*t)%4718592=8266546%4718592
        omega
      exact (Row314StratifiedPrice.of_A G (by change (132185465650+77309411328*t)%2304=2098; omega) (low_at (f:=(⟨132185465650,77309411328⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

theorem ray209952_156804 {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (cheap : ∀ b, Row314JointCheap.ExtraCheap b → A b) (z : ℕ) (grow : 959 ≤ price A X G (361278514+483729408*z)) (live : Live (361278514+483729408*z))
    (below : TriplingAgreementBelowWith (weight A X G L) P (361278514+483729408*z)) : Q P (361278514+483729408*z) := by
  cases z with
  | zero => exact meet inv (i:=268) (j:=268) (by decide +kernel)
  | succ t =>
    have he : 361278514+483729408*(t+1)=845007922+483729408*t := by omega
    rw [he] at grow live below ⊢
    apply replay inv (f:=⟨845007922,483729408⟩) (clock:=13) (gs:=[⟨⟨810292663090,463856467968⟩,34,false⟩]) (by decide +kernel) t
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl
    · apply pay (f:=⟨845007922,483729408⟩) (g:=(⟨810292663090,463856467968⟩ : Form)) (amount:=1) (limit:=959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) grow _ live below
      have hit : Row314JointCheap.ExtraCheap (value (⟨810292663090,463856467968⟩ : Form) t) := by
        refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
        change (810292663090+463856467968*t)%28311552=16044850%28311552
        omega
      exact (Row314StratifiedPrice.of_A G (by change (810292663090+463856467968*t)%2304=2098; omega) (low_at (f:=(⟨810292663090,463856467968⟩ : Form)) (by decide +kernel) t) (cheap _ hit)).le

end CollatzConjecture.Row314StratDirect
