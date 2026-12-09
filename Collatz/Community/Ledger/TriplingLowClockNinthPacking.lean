import Collatz.Community.Ledger.TriplingLowClockNinthRank
import Collatz.Community.Ledger.TriplingLowClockWordsA
import Collatz.Community.Ledger.TriplingLowClockWordsB

/-! The two accepted low-clock dictionaries are reused. Extra entries encode
the replacements on the nineteen old leaves reached by the new residue. The
base-six word decoding and postfix tree decoding follow the accepted low-clock
certificate. -/
namespace CollatzConjecture.TriplingLowClockNinthTree
open TriplingLowClockListRank (NCover nSafe)
open TriplingLowClockNinthRank (banned)

private def extra : Array ℕ := #[
0x90002a617f8e26,0x3f3253ce23692e7d50e026,0x8e313c8fcfaca55d7b83826,0x8e313c45d5c23675d50e026,
0x13feec79d20f4fa5557b83826,0x14c113f84c5b9c7eb49961d3d7b83826,0x7a2d5961e23a1389c8f3151d5d50e026,0x111d8fde78726e09658819c2dbea50e026,
0x112e6091c3d015e2a2a271a88d2d50e026,0x691175190287cf5aa7f262f7ed57b83826,0x268283b48f016fc3989004bac32ca50e026,0xec4171e4dc1ea9f285beaef66b92bb83826,
0xec67477845b1639b4f39f4bb3a697b83826,0x56fac8e1ef48c91d41d557cf4df215d0e026,0x56fac8e1ef4cb0f1ee283c173f1cca50e026,0x56fac8e1ef48cea7f5d55727d3f05150e026,
0x5895b74b89d627df3c6319d011ed4d93e026,0x56a2f714ffc046b4b1cc7dafac5f6d93e026,0x213934042ef44ecca323011e436f0abb83826,0x213934042ef610b92feaf99f917c321243826,
0xc3b443fc5a63c33d2fc09c6afb0aef5d0e026,0xc2f3d6ba4b702725d292a459f2d8b2593e026,0x4accad9d0e0c7937a90b315e26f5d749b83826,0x4accad9d0e0d05d19146d97844dfd8abb83826,
0x4accad9d0e0c79ff2a5b314699cd97a7b83826,0x4ac0b50969a5b19cfd19dbfe20e56246243826,0x4b067723e7c85a8af04720a642852b21243826,0x54e5bf24719e49d75e7bdef7b43d37a1243826,
0x54e5bf24722cbdc7eadbf30ddd4433a1243826,0x1fd58c83e52b4f9db5b15ba08075def8aece026,0x1b85598f7cb607b7f43f55f9ff119fc6a50e026,0x1b6a6a434ad7608b2d603d7d376f7c170d3e026,
0xa84c86a15f9c108f953bc44a4b4d866c9b83826,0xbf05a8168d541546b9f1a105662675d81243826,0x47a07c28c3a0e4d2543d581d60a04850beece026,0x3f10dc387c67e39dcda17ec6af1d9dc18aece026,
0x17a6f947fa6ea2db5d9c312830cbad70016243826,0x8b5315666759871652a2156ba42a24c2e5cd3e026,0xb8e9ef8a4e6a7f7c44d45279ad23d41ab7f93e026,0x19e5ef4d34d1881a6b7e3317256c803edf26d93e026,
0x750425b4b25f242f1b118efda07208d75e3a1243826,0xbc3f1bb13f6e62412764f7ff064fce63fa481a018aece026,0x1a60e71ca33ad5377c0d7c627cec2b78201034eb2b7f93e026,0x1a7ad18e0917282db9884aca1cad089db7443d41ab7f93e026,
0x3b94577f9463ff9242f74983fb9d4dbf3dc6234eb2b7f93e026,0x88871546dbf6220ad32910744592c4e77b83771d41ab7f93e026,0x33344bb462971c2f1b0fec2c4fccd82e4720e15d2fa2a29243826,0x333c7ee243d1d26f0483c77b1958de272bf858008e22a29243826,
0x12d9efaf5df88d0c8bf13a5e85780634f339310999eb2b7f93e026,0x12c6e725d95e2550cef1b08aa1936e68d4a6d9d6bd41ab7f93e026,0x73481d7d189300fc840377d95a43339e795b6d35d2fa2a29243826,0x2a40d8324f3602b8e7f20aac2fa9f4b71d403afe59b6cc830d3e026,
0x37e7501a4a9e8deea73ee7136e6d5b02900a4cf8219eb2b7f93e026,0x2a3f881529212b278025bdbefcc0853a014156b271d41ab7f93e026,0x29666be4cc5de005fe3244d8e7b53a164b4635cf562f0c1b297b83826,0x29666becde5f9ae31bdf2b77a4f5367c8cb457e8b2808e22a29243826,
0xd6ba6e298a63265eb3da7186b166dd88a5e3af9646809eb2b7f93e026,0x5204f483a12c0ae7fe70f51ff09300c1be8e501b1d613a08f316243826,0x5d2672d503d3db6bf2f9647c195ae8c4da4fccb0ff93658ec3a1243826,0x1e32377dd775f174e5a014a58f458cb5d26fe54f695570a81ab7f93e026,
0x27ea3f8600ae6c91cb78b441a0f084caa9a12cdb9a3ef1d41ab7f93e026,0x157f4001569cfc6ec19853b14955c61e18603dac94daeec918e95238a50e026,0x5b792d814dde00ac2b630585c9305979b38c78b5c685fcfad02a5fc95238a50e026,0x5b7655dc3cd572dc58bf7168936c51a18b8a9d9ae6a1ee5579f783d41ab7f93e026,
0x6669d526bc6d0f7616c218b3736054f8ade8272f28453ae32613918bb9ffc6d93e026,0x1cf15765e85cc2dfd5f37f49e56187761d608be6c6ee333805a652f6dad34b7f93e026,0x1cf0712aaf3f8957b81492e21680adea7b8ca3d9a35d21d449b02c8b3d41ab7f93e026,0x1d0dc6c3af162e0a71ff2cf4c6853c8d7791a7e89fd2d54937029ada7d41ab7f93e026,
0xb18fe70fbbd1a6912128551685992481be30c92554fbc05303769b4c3eff2a29243826,0x41140f14123a0355113e14211902899d1f0a00018a6355e6d5380687a627f4ba1243826,0x415eff3849e0203485197e95ad9caa0eddb5757301dbcc21005a652f6dad34b7f93e026,0x18f83c7e369764c497b1a1fd68fdc738152ed551ca7c1c82e058dc40a2dab8cbabb83826,
0x18fc3c27665a720836e505fbcfa4c6330b4b46ae63b1664f2b03769b4c3eff2a29243826,0x1c5bb9c56ec51e78b0c03394ae8c5584809f27ca660ebe24ddb2670cc008e22a29243826,0x92813ce81731a74c13e8279892a4af173e221dfcb669db6b41f2752c6f1d41ab7f93e026,0xaa3f37641dc3aa9350f6ba2b562c2c611144b5f782a0bc85f0f7029ada7d41ab7f93e026,
0x382e881bfad4a2ab15739a5f2591ccc79ff244c2b01be21ee48d0dc40a2dab8cbabb83826,0x3fce61fc393b848f8db0740e88bbc05904ee5782f78a17ce421abeaa80008e22a29243826,0x14af0ec0cf5ee262a5410709643c297f1990a024c629cdebb8b29e5c3be5fc95238a50e026,0x8f905c7780c5ea42fecd051d9ce63660ffdde88bb83559e76a83ce6b2d4e08e22a29243826,
0x8f905c7780c5ea42fecd0520b3a5b7adbc639cb50e86d51492f084b13cf008e22a29243826,0x7e7cf087762f815fe77246feefd39c98d9e7924f69850a47efe55484462408e22a29243826,0x684c819bc1cd9f1d53f9de53144090419e3c537560a384b9b90545f7029ada7d41ab7f93e026,0x11086df3780f5b0f862df05f276b15736c17906674e972f15b7867af5f76724563032307bce026,
0xca7b9403f755fc9b56186e7f5597742570143e75b652f56f2c890065984bc63d8113b4e45a43826,0x4a42c5fed132207ad34d931f818cf49a74baff032757cd73320ad12bb405a652f6dad34b7f93e026,0x1f2da87ef2fd354b9ae6207690794e088aaddbd68c5a77514494221adae1a03c624ec3d41ab7f93e026,0x3c5e1dd80085dfe48ba21d4a6f5394b580edad597ace0a492117ca1c0b5826e556e3e4694fb0f5d0e026,
0x2c93cd869c71bcc629a31c51ec0f79093ae4bca36a82fe63bed17905a86f7b41abeaa80008e22a29243826,0xe1cb35b6082c002f21b05c8fec43cfabac6b248d0ba224be7c1838e00808151d09c192cae30f34aec9b83826,0x47715c3c358da3b4a7606a12214dea03c894167fb2ada3dfd09dcdb66e3fc43e7653af7029ada7d41ab7f93e026,0x1f3df7795a91ab971c0b576f0fa4558db9881260e69258a297f6e8e6dec2550d6f02663c1834260b6469b4c3eff2a29243826]

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k+1, m+1 => if m=0 then [] else (m+1)%6 :: unpack k ((m+1)/6)

def look (i : ℕ) : List ℕ :=
  unpack 400 (if i<635 then TriplingLowClockWords.dictA[i]! else if i<1270 then TriplingLowClockWords.dictB[i-635]! else extra[i-1270]!)

/-- A postfix token stream, lowest token first, under a leading 1: two bits `3` and eleven bits
of a word index push a word leaf; `1` and `2` join the top two or three trees; `0` joins the top
three word leaves into a fork leaf. -/
def dec : ℕ → ℕ → List NCover → List NCover
  | 0, _, st => st
  | _, 0, st => st
  | k+1, m+1, st =>
    if m=0 then st
    else if (m+1)%4=3 then dec k ((m+1)/8192) (.word (look ((m+1)/4%2048)) :: st)
    else if (m+1)%4=1 then
      (match st with
       | r :: l :: t => dec k ((m+1)/4) (.two l r :: t)
       | _ => st)
    else if (m+1)%4=2 then
      (match st with
       | r :: m' :: l :: t => dec k ((m+1)/4) (.three l m' r :: t)
       | _ => st)
    else
      (match st with
       | .word r :: .word m' :: .word l :: t => dec k ((m+1)/4) (.fork l m' r :: t)
       | _ => st)

def tree (n : ℕ) : NCover := (dec 100000 n []).headD (.word [])

theorem two {x y : NCover} {a s : ℕ} (l : nSafe banned 38 38 x a (2*s)=true)
    (r : nSafe banned 38 38 y (a+s) (2*s)=true) : nSafe banned 38 38 (.two x y) a s=true := by
  simp only [nSafe,Bool.and_eq_true]; exact ⟨l,r⟩

theorem three {x y z : NCover} {a s : ℕ} (l : nSafe banned 38 38 x a (3*s)=true)
    (m : nSafe banned 38 38 y (a+s) (3*s)=true) (r : nSafe banned 38 38 z (a+2*s) (3*s)=true) :
    nSafe banned 38 38 (.three x y z) a s=true := by
  simp only [nSafe,Bool.and_eq_true]; exact ⟨⟨l,m⟩,r⟩


end CollatzConjecture.TriplingLowClockNinthTree
