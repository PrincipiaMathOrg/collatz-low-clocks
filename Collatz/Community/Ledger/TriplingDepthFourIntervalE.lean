import Collatz.Community.Ledger.TriplingDepthFourCover
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t59_0 : NCover := tree 0xc03bc07780ef
theorem c59_0 : gSafe mask 38 38 t59_0 591 1728 = true := by decide +kernel
noncomputable def t59_1_0 : NCover := tree 0x16a4f469e8cd7bc8d5d3d1c8d5d3d1a7a34f46a868c0f1a82d38f7d9efb8f7d9efb4b0ea1aad0fae85430faec79e1659800301e71b63196632cc351c04bc097812f
theorem c59_1_0 : gSafe mask 38 38 t59_1_0 1455 3456 = true := by decide +kernel
noncomputable def t59_1_1_0 : NCover := tree 0x1603ce079c0f3b0ef71def0ef71def475fc77b8ef71dee3bdd969337c961d337a5874b0f19b74cde99bd33782acc0018fcb542a7a1acd5e3cd53daa7cd53daa7a58754d1386bb5356d38e8d7ba7a34f469e8e4f4693be93d1a7a393d191974f469e8d3d1c1a8e196632ccee1c770c6598cb358ebdc75ee3af666dcebd9d7b93d1c9e8d2779d7b3af703a307460e8d875b900f201f1d7b64b1e75ecebd854b42a5a58f
theorem c59_1_1_0 : gSafe mask 38 38 t59_1_1_0 3183 6912 = true := by decide +kernel
noncomputable def t59_1_1_1_0 : NCover := tree 0xb404ef0006093d3d1a547d2ade0b6c09de000c127a547d05b655bea1966800c65986a390018cb3196749e8d3d19af793d1c9e8e88cba7a34f469e8d3d1a7a34cee9e8d409be000c1d9c446e2236446e223675fc88d911b423de000c22d8507
theorem c59_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_0 6639 13824 = true := by decide +kernel
noncomputable def t59_1_1_1_1_0 : NCover := tree 0x6590c1c860ccdba1834306a970c2b1a226d436989f34e6e35dd1aeea18360d470cb319670cb38659a24f196632ce196632ce92138cb3196632cc659ca5c30ac61a8e52e18563196632ce835d679cc03fa7a3a4f4727a34f46465d3d1a7a34f469e8d50c1aa9cdd0da627cc44da158d2e18d77
theorem c59_1_1_1_1_0 : gSafe mask 38 38 t59_1_1_1_1_0 13551 27648 = true := by decide +kernel
noncomputable def t59_1_1_1_1_1 : NCover := tree 0xcaa45ba19670cb319670cb3449e32cc659c32ce19672427196632cc6598cb30d4683b7a196632ce8659a427196632cc65986a38659c32ce196632cd1278cb3196750cb319670cb31966893c6598cb38659c32ce484e32cc6598cb319661a8e4f46aaa1b1c965a5bf93d1a7a335ee916d076f27a34f466bde35ee9e8d3d1d27a34f4727a34f4711974f469e8d53769eed3d1aaac7cd5c9a156d48ae1afc1dba916e92c3b01b92c3b01b4b0f301b336ec06d80dac598cb31c598cb3199b75064580033abe7a1c44fa8cf
theorem c59_1_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1_1 27375 27648 = true := by decide +kernel
noncomputable def t59_1_1_1_1 : NCover := .two t59_1_1_1_1_0 t59_1_1_1_1_1
theorem c59_1_1_1_1 : gSafe mask 38 38 t59_1_1_1_1 13551 13824 = true := pair c59_1_1_1_1_0 c59_1_1_1_1_1
noncomputable def t59_1_1_1 : NCover := .two t59_1_1_1_0 t59_1_1_1_1
theorem c59_1_1_1 : gSafe mask 38 38 t59_1_1_1 6639 6912 = true := pair c59_1_1_1_0 c59_1_1_1_1
noncomputable def t59_1_1 : NCover := .two t59_1_1_0 t59_1_1_1
theorem c59_1_1 : gSafe mask 38 38 t59_1_1 3183 3456 = true := pair c59_1_1_0 c59_1_1_1
noncomputable def t59_1 : NCover := .two t59_1_0 t59_1_1
theorem c59_1 : gSafe mask 38 38 t59_1 1455 1728 = true := pair c59_1_0 c59_1_1
noncomputable def t59 : NCover := .two t59_0 t59_1
theorem c59 : gSafe mask 38 38 t59 591 864 = true := pair c59_0 c59_1
noncomputable def t86_0_0_0 : NCover := tree 0x2b0cfb19f6b0cfb19f6715d81ad8cfb19f6c33ec67d835b81ad8cfb19f70cfb19f6715da19f633ece2b8cfb19f6cd56c67dc33ece2b8cfb07bea97bc17bc13ec67dc33ec27d8cfb
theorem c86_0_0_0 : gSafe mask 38 38 t86_0_0_0 1215 41472 = true := by decide +kernel
noncomputable def t86_0_0_1 : NCover := tree 0x2ab0cfb867d835719f60d5d581abc0d5c67d8cfb19f70cfb06af0cfb06ae33eda19f60d5c67d8cfb06af0357867d8cfb06ae33ee19f60d5e19f633ec1abb433ec67d835706ae33ed867d8357867d835719f6d035719f633ec1ab8cfb0b4eaa1870b46aad035719f633ec67d835781abc33ec1ab8cfb19f70cfb867d835719f60d5e06af0cfb06ae33ec67da33781abc33ec1ab8cfb19f683e3606af035719f633ec67da167e06ae33ee06ae33ec67dd433ec67d9c5719f633ec67dc33ee19f70cfb867d8cfba19f6698c67d8cfb19f633ec67d8cfb
theorem c86_0_0_1 : gSafe mask 38 38 t86_0_0_1 21951 41472 = true := by decide +kernel
noncomputable def t86_0_0 : NCover := .two t86_0_0_0 t86_0_0_1
theorem c86_0_0 : gSafe mask 38 38 t86_0_0 1215 20736 = true := pair c86_0_0_0 c86_0_0_1
noncomputable def t86_0_1 : NCover := tree 0x84bb
theorem c86_0_1 : gSafe mask 38 38 t86_0_1 11583 20736 = true := by decide +kernel
noncomputable def t86_0 : NCover := .two t86_0_0 t86_0_1
theorem c86_0 : gSafe mask 38 38 t86_0 1215 10368 = true := pair c86_0_0 c86_0_1
noncomputable def t86_1_0 : NCover := tree 0x55962c8e591c67d8f7358b23964719f646dd4de6c591c67d9647288ea3cc67da345e867d96472c8e591cb23a2c5d5929396472c8f16474a4e591d58b2396474a4eb25272c8e591e2c8e949cb23b16472c8e949c14d6025ca55b16474a4e591e2c8e591d293b25272c8e591d62c8e949cb23c591cb23a527929396472c8ec591cb23a527564a4e591cb23b16472c8e949e4a4e591cb23b16472c8e949e4a4e591cb23c591d293964755619f68efd1dfc8efc67da3bf6477e8efc67dc33ed1dfa3bf591df8cfb477f23bf477e33ed867da3bf477f23bf19f68efe477e33ed1df8947
theorem c86_1_0 : gSafe mask 38 38 t86_1_0 6399 20736 = true := by decide +kernel
noncomputable def t86_1_1 : NCover := tree 0xaaa0f9e421e33ed087b210f421e33ee19f6843d087ac843c67da10f9087a10f19f6c33ed087a10f90878cfb421eac843d0878cfb867da10f421ec843c67da10f9087a10f19f6b0cfb421e843e421e33ed087b210f421e33ee19f6843d0878737
theorem c86_1_1 : gSafe mask 38 38 t86_1_1 16767 20736 = true := by decide +kernel
noncomputable def t86_1 : NCover := .two t86_1_0 t86_1_1
theorem c86_1 : gSafe mask 38 38 t86_1 6399 10368 = true := pair c86_1_0 c86_1_1
noncomputable def t86 : NCover := .two t86_0 t86_1
theorem c86 : gSafe mask 38 38 t86 1215 5184 = true := pair c86_0 c86_1
noncomputable def t112_0_0 : NCover := tree 0x84bb
theorem c112_0_0 : gSafe mask 38 38 t112_0_0 1087 20736 = true := by decide +kernel
noncomputable def t112_0_1_0 : NCover := tree 0x2b5309f585da8a4f0021800b48e62c070006130d84fb09fa613e29fd84fb09f613eb0bb5149e0043001691ce91a58d23c00184c31a47800309874318c117822f16b78003098608be475e348f0006130e475e8ebc64f6000c261ac644e3226644c1a1c644cc89c644cc89828f40086002d2398a4f6176a0f7d50e1e185b0006164d55683b2c3483bac7f541cce000cdd79a6b54a78182c0018c131c86890b551137801701063e43002e020d473ce005c041a8536d3c791cb557ea7ac7fe6005c041aa134fde8088c00184bf0b1eb309fa3226644c1a199130cc1a8bb2c0e19835176581d95ba165d4389843fc001859b4a2ea0bdd2f7afb3
theorem c112_0_1_0 : gSafe mask 38 38 t112_0_1_0 11455 41472 = true := by decide +kernel
noncomputable def t112_0_1_1_0 : NCover := tree 0xb2dbbe322719138c89828f3226644e0686644cc89d309f613ecc27d84fbaaf6ddec27e613f309f14fec27d84fadbbea045e08bc631822f81178c63045f48d2d53da34b91a5a34b54f68d2e43bf21dfa7116877d0efa1df43be877e43be58cd0efd5022f045e318c117c08bc1178c639c45ce22dc4596339c45ce22dc45ce22dc45b88b7117234b953da34b46972a7b46968d2e81a19913322719138c89828f3226644cc89d429fd84fb09f613ec27e9d57b09f613ec27d84fb09f
theorem c112_0_1_1_0 : gSafe mask 38 38 t112_0_1_1_0 32191 82944 = true := by decide +kernel
noncomputable def t112_0_1_1_1 : NCover := tree 0x19526ce8a633e9ebf8d084385d304de8b59c00182ff07c74c27d84fcc27c53fb09f613ea10870ba609bd147b800305fe0f8d49b3a7d3c531afe363227191332260d0e8c899913051e644cc89d19133227028f3226644cc89c0d0cc899913
theorem c112_0_1_1_1 : gSafe mask 38 38 t112_0_1_1_1 73663 82944 = true := by decide +kernel
noncomputable def t112_0_1_1 : NCover := .two t112_0_1_1_0 t112_0_1_1_1
theorem c112_0_1_1 : gSafe mask 38 38 t112_0_1_1 32191 41472 = true := pair c112_0_1_1_0 c112_0_1_1_1
noncomputable def t112_0_1 : NCover := .two t112_0_1_0 t112_0_1_1
theorem c112_0_1 : gSafe mask 38 38 t112_0_1 11455 20736 = true := pair c112_0_1_0 c112_0_1_1
noncomputable def t112_0 : NCover := .two t112_0_0 t112_0_1
theorem c112_0 : gSafe mask 38 38 t112_0 1087 10368 = true := pair c112_0_0 c112_0_1
noncomputable def t112_1 : NCover := tree 0xaab2af33236ea4c9d632f7034332f665eccbd9327264e932760cf2a4c9d833a4c9d264e932732f691b75e66ca97d52fca97d52faa5f6952faa5f54bea97d52fca932732f64c9c993c93274993a65ec993aa65ec9939327264f2fef018b981b5c770a5cc00180035fdebfbe2c6716332c6603173036b75c062e606d6ebc08be18c608bc117c318c117822f552faa97d264e93274cbd932756e78f73564d8d17458bab6f55018947439ba8b3
theorem c112_1 : gSafe mask 38 38 t112_1 6271 10368 = true := by decide +kernel
noncomputable def t112 : NCover := .two t112_0 t112_1
theorem c112 : gSafe mask 38 38 t112 1087 5184 = true := pair c112_0 c112_1
noncomputable def t69_0 : NCover := tree 0x5506a7438cd1bfa37f54177892fc001825709e7237f46ff031f46fe8dfe46fe8dfea46fe8dfcbaba37f46fe8dfd1bfa14fb0006000c0f782e7
theorem c69_0 : gSafe mask 38 38 t69_0 735 5184 = true := by decide +kernel
noncomputable def t69_1_0_0_0 : NCover := tree 0x1550c8ea89cf4265a252c265a92bd871a205300061d3c43daaa63b414f6a05cf3dac22c897a63b566793bb443fa89d3196e32dc27f9647
theorem c69_1_0_0_0 : gSafe mask 38 38 t69_1_0_0_0 3327 41472 = true := by decide +kernel
noncomputable def t69_1_0_0_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_0 : gSafe mask 38 38 t69_1_0_0_1_0 24063 82944 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_0 65535 10616832 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_0 5373951 21233664 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_0 15990783 42467328 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_0 37224447 84934656 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_0 79691775 679477248 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_0 419430399 2717908992 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_0 1778384895 5435817984 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_0 4496293887 10871635968 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_0 9932111871 43486543872 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_0 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_0 31675383807 86973087744 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_0 : NCover := tree 0x152c8ea96474b23aaaa892d4496b2535929aac94d5929ac94d64a6ac94d64a6ac94d5929ac94d564a6b2535929ac94d64a6b253555929ac94d5929aabbdb55dedabd7355eb9af5cd5557ae6bd735eb9af5cd57ae6af5cd7ae6bd7357ae6bd7357ae6af5cd7ae6abd735eb9d5205f40be753d02fa05f062d80030006817e0a7d800300070027c0018003818f831f818f831f818f831f818fb60f063e0c7c29f6000c001853ec00180037ae6f5cdeb9bd737ae6f5cdeb9bd737ae6f5cdeb9bd737ae6f5cdeb9bd7377b6ef6ddedbbdb77b6c94d929b25364a6c94d929b25364a6c94d929b25364a6c94d92996472c8e591cb2396472c8e591cb239647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_0 75161927679 173946175488 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_1 162135015423 173946175488 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1 75161927679 86973087744 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1 31675383807 43486543872 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0 9932111871 21743271936 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_1 20803747839 21743271936 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1 9932111871 10871635968 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1 4496293887 5435817984 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1 1778384895 2717908992 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0 419430399 1358954496 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_1 1098907647 1358954496 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1 419430399 679477248 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0 79691775 339738624 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_1 249561087 339738624 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0 79691775 169869312 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_1 164626431 169869312 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1 79691775 84934656 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1 37224447 42467328 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1_1 15990783 21233664 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0_1 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_1_0 t69_1_0_0_1_1_0_0_0_0_0_0_1_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0_1 5373951 10616832 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_1_0 c69_1_0_0_1_1_0_0_0_0_0_0_1_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0_0 t69_1_0_0_1_1_0_0_0_0_0_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_0 65535 5308416 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0_0 c69_1_0_0_1_1_0_0_0_0_0_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0_1 2719743 5308416 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0_0 t69_1_0_0_1_1_0_0_0_0_0_1
theorem c69_1_0_0_1_1_0_0_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_0 65535 2654208 = true := pair c69_1_0_0_1_1_0_0_0_0_0_0 c69_1_0_0_1_1_0_0_0_0_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0_1 1392639 2654208 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0_0 t69_1_0_0_1_1_0_0_0_0_1
theorem c69_1_0_0_1_1_0_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_0 65535 1327104 = true := pair c69_1_0_0_1_1_0_0_0_0_0 c69_1_0_0_1_1_0_0_0_0_1
noncomputable def t69_1_0_0_1_1_0_0_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0_1 729087 1327104 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0_0 t69_1_0_0_1_1_0_0_0_1
theorem c69_1_0_0_1_1_0_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_0 65535 663552 = true := pair c69_1_0_0_1_1_0_0_0_0 c69_1_0_0_1_1_0_0_0_1
noncomputable def t69_1_0_0_1_1_0_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_0_1 397311 663552 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0_0 : NCover := .two t69_1_0_0_1_1_0_0_0 t69_1_0_0_1_1_0_0_1
theorem c69_1_0_0_1_1_0_0 : gSafe mask 38 38 t69_1_0_0_1_1_0_0 65535 331776 = true := pair c69_1_0_0_1_1_0_0_0 c69_1_0_0_1_1_0_0_1
noncomputable def t69_1_0_0_1_1_0_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_0_1 : gSafe mask 38 38 t69_1_0_0_1_1_0_1 231423 331776 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1_0 : NCover := .two t69_1_0_0_1_1_0_0 t69_1_0_0_1_1_0_1
theorem c69_1_0_0_1_1_0 : gSafe mask 38 38 t69_1_0_0_1_1_0 65535 165888 = true := pair c69_1_0_0_1_1_0_0 c69_1_0_0_1_1_0_1
noncomputable def t69_1_0_0_1_1_1 : NCover := tree 0x9647
theorem c69_1_0_0_1_1_1 : gSafe mask 38 38 t69_1_0_0_1_1_1 148479 165888 = true := by decide +kernel
noncomputable def t69_1_0_0_1_1 : NCover := .two t69_1_0_0_1_1_0 t69_1_0_0_1_1_1
theorem c69_1_0_0_1_1 : gSafe mask 38 38 t69_1_0_0_1_1 65535 82944 = true := pair c69_1_0_0_1_1_0 c69_1_0_0_1_1_1
noncomputable def t69_1_0_0_1 : NCover := .two t69_1_0_0_1_0 t69_1_0_0_1_1
theorem c69_1_0_0_1 : gSafe mask 38 38 t69_1_0_0_1 24063 41472 = true := pair c69_1_0_0_1_0 c69_1_0_0_1_1
noncomputable def t69_1_0_0 : NCover := .two t69_1_0_0_0 t69_1_0_0_1
theorem c69_1_0_0 : gSafe mask 38 38 t69_1_0_0 3327 20736 = true := pair c69_1_0_0_0 c69_1_0_0_1
noncomputable def t69_1_0_1 : NCover := tree 0x2aa449d80f0e7e0c6dfc9acd3598e53a4d669acd02fa6b34d6749acd359c817d359a6b3897fa6b34d670e534d669acda4d66394d359c4bfd359a6b3a4d669acd02fa6b34d66d26b3902fa6b34d669ace4d669acc97fc9acd3598e53541f5a24cc1f5a0fac39d888f54757c921e4d664bfd359c9acc729a6b3a4d669acc729c9acc97fa6b3490ea192d249688834c6e9ad34443a91fb54c4ba2063000630dc6e794bfa4d664bfd359c9acd3598e539359c9acd02fa6b34d6689db51756ac6ca618737
theorem c69_1_0_1 : gSafe mask 38 38 t69_1_0_1 13695 20736 = true := by decide +kernel
noncomputable def t69_1_0 : NCover := .two t69_1_0_0 t69_1_0_1
theorem c69_1_0 : gSafe mask 38 38 t69_1_0 3327 10368 = true := pair c69_1_0_0 c69_1_0_1
noncomputable def t69_1_1 : NCover := tree 0xaaa0bdd2f784fb0a7d8003000683576925b9073496e92de496e91ed25ba13dd73b84bb
theorem c69_1_1 : gSafe mask 38 38 t69_1_1 8511 10368 = true := by decide +kernel
noncomputable def t69_1 : NCover := .two t69_1_0 t69_1_1
theorem c69_1 : gSafe mask 38 38 t69_1 3327 5184 = true := pair c69_1_0 c69_1_1
noncomputable def t69 : NCover := .two t69_0 t69_1
theorem c69 : gSafe mask 38 38 t69 735 2592 = true := pair c69_0 c69_1
noncomputable def t24_0_0 : NCover := tree 0x1601b6036c06db4175f000645ae25364a6c2ebe000c8b5929b5130d800302de06ed96f9cb7cd6f9c717d6f99c5f5be71293252744a4ce2f9c5f25264a4e8795aba70baf800322d71687821c6000c05196872d0e0bcf000645ae8179e000c8b598c305e7800322d60bcf000645ac179e000c8b5d011b0236046c08d811b
theorem c24_0_0 : gSafe mask 38 38 t24_0_0 123 1728 = true := by decide +kernel
noncomputable def t24_0_1_0 : NCover := tree 0xab20abe9051a0a344f6828d49dfa7b2d9df87a768cfd99fb414610d300164a3ccfd82af41475154b9057954b2a96552caa5c552caa5c552caa5adeba364f1c5f38be6c9e38be6c9ce2fd48819c00180df433d8621c0018ddf50c4380031bbe19ec40ce000c06fa2831263800301bf0ae0c0018003932fa20670006037d0cf618870006377d4310e000c6ef867b1033800301be033f0006000d55ec6376c33d8819c00180dfa4c8726434c8726433f96990d321a6439321a6438fe9a6434c872343913da27b913da34344f689ed4ecfa67ec45daaf631bb619ee516ed9bb30cb65e9c0e1a070d16ed9bb30cb65e9c3076051c32dc047c08f811f
theorem c24_0_1_0 : gSafe mask 38 38 t24_0_1_0 987 3456 = true := by decide +kernel
noncomputable def t24_0_1_1_0 : NCover := tree 0x16038e071c0e3d45eacbd5c5ead80597ab2f5717ab0ebb80031e465ead6a33f63cac79599fb1e5667ee33f667ed623d19fb2a8e67ecaa399fb54e56327c159d490de921bc2e7f00063c8d21ba437486e90dd21ba437921b95f3486e90dea95d7d217b279e85ecd4fa82b3464fa72b50f15800306f64aacaa3a954743c56000c1bd92ab54e56327c1598ae0c0018003019f80030006a8c9f4e560acd4955878ac001837b2a8f2597553958c9f0566954743c56000c1bd92ab4b2f4a15d42b8619c0018f23942ba857126180031e46a15e85746000c7918ae8c0018f23920fa41f8e1fa41f483f0ae8c0018f2315d180031e470ae8c0018f23533e1fc300063c8c5746000c791d1c5f38be768e3b46717ce2f9da3
theorem c24_0_1_1_0 : gSafe mask 38 38 t24_0_1_1_0 2715 6912 = true := by decide +kernel
noncomputable def t24_0_1_1_1 : NCover := tree 0xc40dd4295c40dc81bd1c5f206e40dc81b903750f8f1037881bc717c81b9037206e40de206f1037881b903738be40dc81bad103733f640dc81b90376206e40de206e40dccfd87c74295d19fb206e40dc81b9037
theorem c24_0_1_1_1 : gSafe mask 38 38 t24_0_1_1_1 6171 6912 = true := by decide +kernel
noncomputable def t24_0_1_1 : NCover := .two t24_0_1_1_0 t24_0_1_1_1
theorem c24_0_1_1 : gSafe mask 38 38 t24_0_1_1 2715 3456 = true := pair c24_0_1_1_0 c24_0_1_1_1
noncomputable def t24_0_1 : NCover := .two t24_0_1_0 t24_0_1_1
theorem c24_0_1 : gSafe mask 38 38 t24_0_1 987 1728 = true := pair c24_0_1_0 c24_0_1_1
noncomputable def t24_0 : NCover := .two t24_0_0 t24_0_1
theorem c24_0 : gSafe mask 38 38 t24_0 123 864 = true := pair c24_0_0 c24_0_1
noncomputable def t24_1 : NCover := tree 0xc01dc03b8077
theorem c24_1 : gSafe mask 38 38 t24_1 555 864 = true := by decide +kernel
noncomputable def t24 : NCover := .two t24_0 t24_1
theorem c24 : gSafe mask 38 38 t24 123 432 = true := pair c24_0 c24_1
noncomputable def t104_0 : NCover := tree 0xaab0b2754062c9d8593aa03164f0b27164ea80d95018b27164ec2c9c593aa03654062c9c593c2c9d5018b27128ea2c5d6164eadbc593c2c9c593ab6f656de2c9c593c2c9d5b78b276164e2c9d1a2eb26d597998b27164e46de164f0b278593c2c9c593c2c9e164e2c9e163e2c9c5938b27164e2c9c593b0b27164eb73c7b9aae77e5166348d459b28b351668f1c9918737
theorem c104_0 : gSafe mask 38 38 t104_0 3967 10368 = true := by decide +kernel
noncomputable def t104_1_0_0_0 : NCover := tree 0x2ca23d33eae09bd430e168d07c6c0dea80d39a5f034e069c0d381a7034e069e034e069e273e069c0d3aa168d0c3add3581b83e365da6bb4d769d2d37969bad37969bad37969bcb4dd69bcb4dc58fad375a6eb4dd69bad37
theorem c104_1_0_0_0 : gSafe mask 38 38 t104_1_0_0_0 9151 82944 = true := by decide +kernel
noncomputable def t104_1_0_0_1 : NCover := tree 0x5645a68b4e45a72e1f45a68b4d169d4908b41006b51c2d9829dd2958cdf5053ba52b19be08035a8e16cc845c908b5ac1829dd2958cdfa94079a77501ea03d407ca03e501e2c7d407a80f9407a80f9407ca03d4078b8f501e908b414ee94ac66fb58395ac1829dd4038cdf2116908b41006b51c2d9829dd2958cdfa52ce696cd2dc696d4b39a5b52ce908b41006b51c2d9829dd2958cdf5053ba52b19be08035a8e16cc845d44e7c0d381a7034e069c0d3c069e034e069e34be069c0d381a761eef0f771eef0f771eef43ddc7bbd0f771eee2c7c7bb8f771eee3ddc7bbc3ddc7bbd0f7787bb8f77a1eee3dde163e3ddc7bb8f771eee3ddc7bb8f77
theorem c104_1_0_0_1 : gSafe mask 38 38 t104_1_0_0_1 50623 82944 = true := by decide +kernel
noncomputable def t104_1_0_0 : NCover := .two t104_1_0_0_0 t104_1_0_0_1
theorem c104_1_0_0 : gSafe mask 38 38 t104_1_0_0 9151 41472 = true := pair c104_1_0_0_0 c104_1_0_0_1
noncomputable def t104_1_0_1 : NCover := tree 0xaae06e1a4f0d278693c349e1a4e349e1a4e349e163e349c6938d271a4e349c693ac349e8693d4349e1a4e349c58f8d271a4e349c6938d271a4e349c6938d2786938d278693c349c693c349e1a4f0d271a4f0b1f1a4e349c6938d271a4e83df8693c349c693c349e1a4e349ea163e349c6938d271a4e349c6938d271a4ea97bc17bb7bf
theorem c104_1_0_1 : gSafe mask 38 38 t104_1_0_1 29887 41472 = true := by decide +kernel
noncomputable def t104_1_0 : NCover := .two t104_1_0_0 t104_1_0_1
theorem c104_1_0 : gSafe mask 38 38 t104_1_0 9151 20736 = true := pair c104_1_0_0 c104_1_0_1
noncomputable def t104_1_1 : NCover := tree 0x84bb
theorem c104_1_1 : gSafe mask 38 38 t104_1_1 19519 20736 = true := by decide +kernel
noncomputable def t104_1 : NCover := .two t104_1_0 t104_1_1
theorem c104_1 : gSafe mask 38 38 t104_1 9151 10368 = true := pair c104_1_0 c104_1_1
noncomputable def t104 : NCover := .two t104_0 t104_1
theorem c104 : gSafe mask 38 38 t104 3967 5184 = true := pair c104_0 c104_1
noncomputable def t22_0 : NCover := tree 0x8077
theorem c22_0 : gSafe mask 38 38 t22_0 363 864 = true := by decide +kernel
noncomputable def t22_1_0_0 : NCover := tree 0xd083f107f083f841f883f841f883f841f9d3f107e20fea107e20fc0bf6000c017883f107e20fc41f883f
theorem c22_1_0_0 : gSafe mask 38 38 t22_1_0_0 795 5184 = true := by decide +kernel
noncomputable def t22_1_0_1 : NCover := tree 0xb50a34c001802f851a6000c0178a34c001802f4d638711c0019b0f14698003005e28d3000600bc51a6000c017d40f0f000600be07878003005e2e6c1e1e000c01783c3c001802f14698003005e28d3000600bea8503977f140e281c5038a07140e1ecc51a6000c0178a34c001802fa14698003005e1f97000600bc50b8a34c001802f851a6000c017a719c388e000cd898a34c001802f6913098d1b0cb7516132c27161396786ae6cb0996132c26584cb0996138b09c22dcb0996132c270a1752169c8713098d1b0cb68984c68d865b55277ecdac3d382af5445dab3cb431ae000c001a5e8d3ace22fd52b9d9f433da0d83000e091c6edb2a6b07878003005e281e13098d1b0cb626131a36196c4c26346c32da26131a36196e0085800300071d233a46748ce91c047c08fc047c08f811f
theorem c22_1_0_1 : gSafe mask 38 38 t22_1_0_1 2523 5184 = true := by decide +kernel
noncomputable def t22_1_0_2 : NCover := tree 0x5568b27c6a9cb27964f354f164f83db87b706661edcb27a87a75677e7b2c9df82af13098d1b0cb6047d54e07aa040b61ae4f9d102180032f1e9c4c1a6e29bc3d5d07b74e318069c00180034034e000c001c1edc19987b755c89ad0cd5883ba837faeeb6d5e31b5476fff1aa7941766a9d354e282cd53a6a9d05d852b5250e8cbf54eeaa99b54e1e9787678e59ccf5d87c740e3aa4aad3d1e0ddd409de000c23993fb550d06a583489da9da74ed39503479ba90471bee3c2d13fea9bcb49865f5559b71b6e38425e000c957b6e36dc69a07177e82d9c00187c31406969700d580030cfe4ffc64f82b3
theorem c22_1_0_2 : gSafe mask 38 38 t22_1_0_2 4251 5184 = true := by decide +kernel
noncomputable def t22_1_0 : NCover := .three t22_1_0_0 t22_1_0_1 t22_1_0_2
theorem c22_1_0 : gSafe mask 38 38 t22_1_0 795 1728 = true := triple c22_1_0_0 c22_1_0_1 c22_1_0_2
noncomputable def t22_1_1 : NCover := tree 0x1601b6036c06db3420fe107e28df0006028c41f883f841f883f946b883f107e20fd841fd083f332620fc41f883f04c9800302de06ee8d53c67ccd5399f333e741edc19987b70f6e10d7131e54dd44c36000c0b781bb5745a953b829ae10dc0dfc905cb9da417482e0a9d54a9dd286350c6ca18dac9a8639431a8633f9f286350c7286350c6584d43182a79745c1acb0006028d745ae8b5d1681bb81326000c0b78264c001816f98abaaf7705460993000605bc1326000c0b7c046c08d811b
theorem c22_1_1 : gSafe mask 38 38 t22_1_1 1659 1728 = true := by decide +kernel
noncomputable def t22_1 : NCover := .two t22_1_0 t22_1_1
theorem c22_1 : gSafe mask 38 38 t22_1 795 864 = true := pair c22_1_0 c22_1_1
noncomputable def t22 : NCover := .two t22_0 t22_1
theorem c22 : gSafe mask 38 38 t22 363 432 = true := pair c22_0 c22_1
noncomputable def t35_0_0 : NCover := tree 0xaca06ee51e5cd7cd6bbb5f36be6d7cd5265a19ce9a79a1f343e6ab77213e87cd054eb494dd531a5374a6ea98c1b5a65754153c05f70f1e310c915d122b2456a99c915922b5a95d5a1f343e687cd0f9a1f343e619ce9265a4cb9265abd5c26ae000c9cda4cb4996932d03774d7cdaf9cd7cdaf9aa376be6d7ce82eb6000c051c3afc75f834b1d7e175b0006028ea808585d6c00180a30216042c085810b8085810b8085810b49af05d6c00180a382eb6000c05198c70bad80030146175b0006028d5af981bb549b60a9d499687ce0236046c08dc036c06d80db
theorem c35_0_0 : gSafe mask 38 38 t35_0_0 187 1728 = true := by decide +kernel
noncomputable def t35_0_1_0 : NCover := tree 0xca4c4c0e3959b62b374566cacdc566cacdd55159b2b37159b8913922755749a9775d26852b3dae566cacd959b2b36566cacd959b2b36566cacd959b2b36566cacdb1313898993138989d1313391e4c4c989931326264c4c0e3cadce56e6adce068eadcd5b9cadce56e6adce95b9ab73a56e62c7d5b9ab7356e6adcd5b9ab73
theorem c35_0_1_0 : gSafe mask 38 38 t35_0_1_0 1051 3456 = true := by decide +kernel
noncomputable def t35_0_1_1_0 : NCover := tree 0xc047c08f811f
theorem c35_0_1_1_0 : gSafe mask 38 38 t35_0_1_1_0 2779 6912 = true := by decide +kernel
noncomputable def t35_0_1_1_1_0 : NCover := tree 0x2b0f7f87bfc3dfe1efeb01361eff0f7f34063dfc7bf836f1efe3dfc7bfc3dfc7bfc3dfe87bf8f7f87bfc3dfc7bfc3dfc58f8f7f1efe3dfc7bf8f7f815782af055f50ffb87fd8ffb1ff63fee1ff70ffba1ff6680c7fd8ffb1ff63fec7fd8ffba246f16db246e48de246e042c91bc1bdf0006037e06963afc75f8ebfa8f35b3673cd6cd9e046ecd9cf358233a2e8f174736065d1e2e8e5d1e3b2e5d1cba3834f96f381a380d1ade70346aaa228f0006000c070e000c0298360c01582474987945b505985270cf6a22ee2136426d6bd9d9f
theorem c35_0_1_1_1_0 : gSafe mask 38 38 t35_0_1_1_1_0 6235 13824 = true := by decide +kernel
noncomputable def t35_0_1_1_1_1 : NCover := tree 0x1a1a5ea65b038634bea1a5f0d2f86978d2f86978d2f86978d2f163e34bc6978d2f1a5e34bc6978d2f
theorem c35_0_1_1_1_1 : gSafe mask 38 38 t35_0_1_1_1_1 13147 13824 = true := by decide +kernel
noncomputable def t35_0_1_1_1 : NCover := .two t35_0_1_1_1_0 t35_0_1_1_1_1
theorem c35_0_1_1_1 : gSafe mask 38 38 t35_0_1_1_1 6235 6912 = true := pair c35_0_1_1_1_0 c35_0_1_1_1_1
noncomputable def t35_0_1_1 : NCover := .two t35_0_1_1_0 t35_0_1_1_1
theorem c35_0_1_1 : gSafe mask 38 38 t35_0_1_1 2779 3456 = true := pair c35_0_1_1_0 c35_0_1_1_1
noncomputable def t35_0_1 : NCover := .two t35_0_1_0 t35_0_1_1
theorem c35_0_1 : gSafe mask 38 38 t35_0_1 1051 1728 = true := pair c35_0_1_0 c35_0_1_1
noncomputable def t35_0 : NCover := .two t35_0_0 t35_0_1
theorem c35_0 : gSafe mask 38 38 t35_0 187 864 = true := pair c35_0_0 c35_0_1
noncomputable def t35_1 : NCover := tree 0xc01dc03b8077
theorem c35_1 : gSafe mask 38 38 t35_1 619 864 = true := by decide +kernel
noncomputable def t35 : NCover := .two t35_0 t35_1
theorem c35 : gSafe mask 38 38 t35 187 432 = true := pair c35_0 c35_1
noncomputable def t119_0_0 : NCover := tree 0xa8ff35445683c34456aa291c03f6000c3718a474bffa15bca19b2e5f5cbeb97d9a41b48369072a68f29c6a1cb0dcf4a1b9d0e5a9a3ca718e7b1cf639ee96398e7b1cf639ec73dd43f4c7e9c0fec7e98fd3a56163f4c7e98fd31fa63f4cf8dc429e885390a7214e429c853c429c853d10a791177800b22060b1b5016129c85390a7214e429c85381ef
theorem c119_0_0 : gSafe mask 38 38 t119_0_0 799 20736 = true := by decide +kernel
noncomputable def t119_0_1_0 : NCover := tree 0x55501383d3512ead69d5760ebb3d589dbf536d3eb434fde93bd277a4f3d276896f49e9a25bd2b7a573d2b1a7ef4ade95b3d2f9e97bd2f68970d3f7a5ef4bde0fab69759f6dcfd50cb9800305e60f3d51cb857b50dfa2b5d283aaada70ae6aaec324fe49fd0dd69d5c1e582ef
theorem c119_0_1_0 : gSafe mask 38 38 t119_0_1_0 11167 41472 = true := by decide +kernel
noncomputable def t119_0_1_1_0_0 : NCover := tree 0x1518fa6fbd466daadd3d235af4cdd9fa9d7558cbab6bd9bfa9db601fb9af
theorem c119_0_1_1_0_0 : gSafe mask 38 38 t119_0_1_1_0_0 31903 165888 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0_0_0_0 : NCover := tree 0x14167e000c3858707
theorem c119_0_1_1_0_1_0_0_0_0 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_0_0 114847 2654208 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0_0_0_1_0 : NCover := tree 0x28907500698007096ecaaea04ef495be955677a7c755ebb517551ec62273000e12dc71daab768aea41bd20de01b7000e12dd554a9391af4a93a4b9d83d8f5f1c6ea4fc0226001c25baaa93f471baa92e760f6549d2a4e46bc7af8044c00384b7500db8007096e41bc837aad45d5ebab3bd3e3ad15d471da3d8c44e6001c25baab70e05800300268fcd551c76889cc00384b71ec6aadda2baa7c759deabd76a2ea806dc00384b720de41bd51c6e8f5f5235e549d2a4e92e760f6a4fc0226001c25b94cb3c6e0b5f004e0c9e554f8eb3bd57aed45d68aeaab7471da2273000e12dc7b1aaa4fd1c6ea9527235ea4b9d4abfaaaec09265e9ca1bac9f2a4e3d7c0226001c25ba41bd00db8007096e41be62d60fdcec385eb214e3f4e077180030027197f374e78fcde58d3f
theorem c119_0_1_1_0_1_0_0_0_1_0 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_0_1_0 1441951 5308416 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0_0_0_1_1 : NCover := tree 0x68de583b8c00180138cbf9ba73c7e34fe214e3f4d8276ba5b400b600ac25ba005b005612dd52b6e38fc20b600ac25b8048c01584b7
theorem c119_0_1_1_0_1_0_0_0_1_1 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_0_1_1 4096159 5308416 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0_0_0_1 : NCover := .two t119_0_1_1_0_1_0_0_0_1_0 t119_0_1_1_0_1_0_0_0_1_1
theorem c119_0_1_1_0_1_0_0_0_1 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_0_1 1441951 2654208 = true := pair c119_0_1_1_0_1_0_0_0_1_0 c119_0_1_1_0_1_0_0_0_1_1
noncomputable def t119_0_1_1_0_1_0_0_0 : NCover := .two t119_0_1_1_0_1_0_0_0_0 t119_0_1_1_0_1_0_0_0_1
theorem c119_0_1_1_0_1_0_0_0 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_0 114847 1327104 = true := pair c119_0_1_1_0_1_0_0_0_0 c119_0_1_1_0_1_0_0_0_1
noncomputable def t119_0_1_1_0_1_0_0_1 : NCover := tree 0xa62b
theorem c119_0_1_1_0_1_0_0_1 : gSafe mask 38 38 t119_0_1_1_0_1_0_0_1 778399 1327104 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0_0 : NCover := .two t119_0_1_1_0_1_0_0_0 t119_0_1_1_0_1_0_0_1
theorem c119_0_1_1_0_1_0_0 : gSafe mask 38 38 t119_0_1_1_0_1_0_0 114847 663552 = true := pair c119_0_1_1_0_1_0_0_0 c119_0_1_1_0_1_0_0_1
noncomputable def t119_0_1_1_0_1_0_1 : NCover := tree 0xa387
theorem c119_0_1_1_0_1_0_1 : gSafe mask 38 38 t119_0_1_1_0_1_0_1 446623 663552 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1_0 : NCover := .two t119_0_1_1_0_1_0_0 t119_0_1_1_0_1_0_1
theorem c119_0_1_1_0_1_0 : gSafe mask 38 38 t119_0_1_1_0_1_0 114847 331776 = true := pair c119_0_1_1_0_1_0_0 c119_0_1_1_0_1_0_1
noncomputable def t119_0_1_1_0_1_1 : NCover := tree 0x554f963c4d3e5a4ab
theorem c119_0_1_1_0_1_1 : gSafe mask 38 38 t119_0_1_1_0_1_1 280735 331776 = true := by decide +kernel
noncomputable def t119_0_1_1_0_1 : NCover := .two t119_0_1_1_0_1_0 t119_0_1_1_0_1_1
theorem c119_0_1_1_0_1 : gSafe mask 38 38 t119_0_1_1_0_1 114847 165888 = true := pair c119_0_1_1_0_1_0 c119_0_1_1_0_1_1
noncomputable def t119_0_1_1_0 : NCover := .two t119_0_1_1_0_0 t119_0_1_1_0_1
theorem c119_0_1_1_0 : gSafe mask 38 38 t119_0_1_1_0 31903 82944 = true := pair c119_0_1_1_0_0 c119_0_1_1_0_1
noncomputable def t119_0_1_1_1 : NCover := tree 0x2a83db321ea973f39ae5cfcb65a147
theorem c119_0_1_1_1 : gSafe mask 38 38 t119_0_1_1_1 73375 82944 = true := by decide +kernel
noncomputable def t119_0_1_1 : NCover := .two t119_0_1_1_0 t119_0_1_1_1
theorem c119_0_1_1 : gSafe mask 38 38 t119_0_1_1 31903 41472 = true := pair c119_0_1_1_0 c119_0_1_1_1
noncomputable def t119_0_1 : NCover := .two t119_0_1_0 t119_0_1_1
theorem c119_0_1 : gSafe mask 38 38 t119_0_1 11167 20736 = true := pair c119_0_1_0 c119_0_1_1
noncomputable def t119_0 : NCover := .two t119_0_0 t119_0_1
theorem c119_0 : gSafe mask 38 38 t119_0 799 10368 = true := pair c119_0_0 c119_0_1
noncomputable def t119_1 : NCover := tree 0x82e7
theorem c119_1 : gSafe mask 38 38 t119_1 5983 10368 = true := by decide +kernel
noncomputable def t119 : NCover := .two t119_0 t119_1
theorem c119 : gSafe mask 38 38 t119 799 5184 = true := pair c119_0 c119_1
noncomputable def t88_0_0_0 : NCover := tree 0x503deaa0efce69a75305d6aaa4f5248e249b0006448d49dba68f50e586e752ffeae1d148e807ec00186e3148e886b431d83c3
theorem c88_0_0_0 : gSafe mask 38 38 t88_0_0_0 2079 20736 = true := by decide +kernel
noncomputable def t88_0_0_1_0 : NCover := tree 0x8353
theorem c88_0_0_1_0 : gSafe mask 38 38 t88_0_0_1_0 12447 41472 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_0 : NCover := tree 0xa83d3404eca86ef137e8e6d5663a50b7f772bfbb5663a50b51cda26fc3779eaf8f579eaf87159eaf3d5f4a8e6d0dde26fd7f76acc74a174962d679a58b5473686ef137ea942d663bfbb57f76acc74a16a39b44df86ef544df86ef4736a942d663bfbb57f76a50b598ea39b437789bf5437789bf4736bfbb5663a50b50e9857f
theorem c88_0_0_1_1_0_0 : gSafe mask 38 38 t88_0_0_1_1_0_0 33183 165888 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0_1 : NCover := tree 0x2aca70ad3856387f4ef637bd385626ee5137670ad470fe9dec6f79c2b38574a70ad3856387f4ef637bd137670ae59e6962d2c5aa387f4ef637bce159c2b4e1589bb5137670ad38569c2b1c3fa77b1bdea9c2b1c3fa77b1bde70ad137670ad4e1589bb4e15a387f4ef637bce15ca8e1fd3bd8def385670ad385626ecf57a9c2b470fe9dec6f79c2b44dd9c2b54962783000612bda69e099eaf3d5e7abcf57c7abe3d5ef06cf579eaf3d5f1eaf87159eaf3d5e7abea7b0efc6ea24e6261c939927324e6599e24e649ce24e65fec939bf1b7b0ea217d135eeddd9fc1bedb20d7106b7f0efebdec3cf48d9e0bc0ab782f3e577caf029e180ef48e180ef48c6038637
theorem c88_0_0_1_1_0_1 : gSafe mask 38 38 t88_0_0_1_1_0_1 116127 165888 = true := by decide +kernel
noncomputable def t88_0_0_1_1_0 : NCover := .two t88_0_0_1_1_0_0 t88_0_0_1_1_0_1
theorem c88_0_0_1_1_0 : gSafe mask 38 38 t88_0_0_1_1_0 33183 82944 = true := pair c88_0_0_1_1_0_0 c88_0_0_1_1_0_1
noncomputable def t88_0_0_1_1_1 : NCover := tree 0x284f341778959c0018257
theorem c88_0_0_1_1_1 : gSafe mask 38 38 t88_0_0_1_1_1 74655 82944 = true := by decide +kernel
noncomputable def t88_0_0_1_1 : NCover := .two t88_0_0_1_1_0 t88_0_0_1_1_1
theorem c88_0_0_1_1 : gSafe mask 38 38 t88_0_0_1_1 33183 41472 = true := pair c88_0_0_1_1_0 c88_0_0_1_1_1
noncomputable def t88_0_0_1 : NCover := .two t88_0_0_1_0 t88_0_0_1_1
theorem c88_0_0_1 : gSafe mask 38 38 t88_0_0_1 12447 20736 = true := pair c88_0_0_1_0 c88_0_0_1_1
noncomputable def t88_0_0 : NCover := .two t88_0_0_0 t88_0_0_1
theorem c88_0_0 : gSafe mask 38 38 t88_0_0 2079 10368 = true := pair c88_0_0_0 c88_0_0_1
noncomputable def t88_0_1 : NCover := tree 0x82e7
theorem c88_0_1 : gSafe mask 38 38 t88_0_1 7263 10368 = true := by decide +kernel
noncomputable def t88_0 : NCover := .two t88_0_0 t88_0_1
theorem c88_0 : gSafe mask 38 38 t88_0 2079 5184 = true := pair c88_0_0 c88_0_1
noncomputable def t88_1 : NCover := tree 0xab50065c00180030597800300061d6f0006000c165e000c00182cbc00180030597800300060b2f0006000d2c8ed23bf90eb7800300068065c00180030c8e8efd1dfa3bf477e8efc27fa1cdda421f158b421e843d087a10f421ec843d087c843d087c562d087a10f50c97210f9087a10f9087a10f2b16843d35a75210f421e562d087a10f421e843d555cee13dd58366c39d10e6affadf97a271da93aba2b4437a270d455863f06aea82f74bde13ed6d5e89cb41ada0d6c43b84bb
theorem c88_1 : gSafe mask 38 38 t88_1 4671 5184 = true := by decide +kernel
noncomputable def t88 : NCover := .two t88_0 t88_1
theorem c88 : gSafe mask 38 38 t88 2079 2592 = true := pair c88_0 c88_1
noncomputable def t109_0 : NCover := tree 0x551c26aa55bc16daa9e334f818cff4c1e8557347e97db0756417e92d7a5af92d7a5af92d7c96bd2d79a334b5e96be4b5f25af4b5e517d2d7b50788c00180f34896912d225a44b48970788c00180f34896912c09780ef
theorem c109_0 : gSafe mask 38 38 t109_0 655 2592 = true := by decide +kernel
noncomputable def t109_1_0 : NCover := tree 0x282e7503deb2c1b85b1c2d8c5b1c2d8c5b1c676c5b18b63583746ddd60d9b7736eeb06c175d50b6385b1a74b16c62d8c5b18b63a16c719db16c62d8c5b18b6316c62d8d50786587c88394eb9b0d9b77929d6d7ecdbb9b77a1fef0ff75a53b59b1fee3fdea8ced8b6316c62d8c5b18b6316c62d8c7fb8ff7
theorem c109_1_0 : gSafe mask 38 38 t109_1_0 1951 5184 = true := by decide +kernel
noncomputable def t109_1_1_0_0_0 : NCover := tree 0x56aa864783ef191e323c6478c8fa83ad8c8f191e323c6478c8f191f15a34d46823d5839a861c2d1a0f8c37d6000c17fd294b0b86170d4a585c398bbca0dd8bbb17798bbb17794a3b17762ef203b901d8b6316c62d8d5839a861c2d1a0f8c37d6000c17faa298cfa793675fc6d0b63711e53be99f1b3e329de53bca7794ef65685ec2ff3000653ce17f9800329e62ff3000653ce85fe6000ca798bfcc00194f33e562ff3000653cc5fe6000ca798bfcc00194f34cd38745c0019de72c46f0cdb77d3083711e2d8d841d308367c6cf8d841b083
theorem c109_1_1_0_0_0 : gSafe mask 38 38 t109_1_1_0_0_0 4543 41472 = true := by decide +kernel
noncomputable def t109_1_1_0_0_1 : NCover := tree 0xaa97bc17bd2fb39bdfb7bf1461800b03eedefdbdfb7bf559c79b8f39c79b8f39c79a97cd0e2e075700066afdc79d05c397a995a3191ec5dd9f18b635421fe000c2cd87134a2e165d9317c98bc5b1b923a4c5ecf8d9f1a62f4c5e0f7d69a998b6347674cf8d9f1b53399f1b3e36a66d4cda99ae5cc527ce06d85dd30bb617730bb5ea6c2ed85db0bb
theorem c109_1_1_0_0_1 : gSafe mask 38 38 t109_1_1_0_0_1 25279 41472 = true := by decide +kernel
noncomputable def t109_1_1_0_0 : NCover := .two t109_1_1_0_0_0 t109_1_1_0_0_1
theorem c109_1_1_0_0 : gSafe mask 38 38 t109_1_1_0_0 4543 20736 = true := pair c109_1_1_0_0_0 c109_1_1_0_0_1
noncomputable def t109_1_1_0_1 : NCover := tree 0x84bb
theorem c109_1_1_0_1 : gSafe mask 38 38 t109_1_1_0_1 14911 20736 = true := by decide +kernel
noncomputable def t109_1_1_0 : NCover := .two t109_1_1_0_0 t109_1_1_0_1
theorem c109_1_1_0 : gSafe mask 38 38 t109_1_1_0 4543 10368 = true := pair c109_1_1_0_0 c109_1_1_0_1
noncomputable def t109_1_1_1 : NCover := tree 0x150e6ea2cd44a3aa035468bac9b55264ea65ec993932758339327579991b747b9adcf55b78b17
theorem c109_1_1_1 : gSafe mask 38 38 t109_1_1_1 9727 10368 = true := by decide +kernel
noncomputable def t109_1_1 : NCover := .two t109_1_1_0 t109_1_1_1
theorem c109_1_1 : gSafe mask 38 38 t109_1_1 4543 5184 = true := pair c109_1_1_0 c109_1_1_1
noncomputable def t109_1 : NCover := .two t109_1_0 t109_1_1
theorem c109_1 : gSafe mask 38 38 t109_1 1951 2592 = true := pair c109_1_0 c109_1_1
noncomputable def t109 : NCover := .two t109_0 t109_1
theorem c109 : gSafe mask 38 38 t109 655 1296 = true := pair c109_0 c109_1
end CollatzConjecture.TriplingDepthFourInterval
