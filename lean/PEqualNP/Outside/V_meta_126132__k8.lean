import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126132__k8
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 3 → Bool) : Bool := (118 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 4 (rowFun 3 fn) rows

def kw : List Nat := [
0x8370000001b0350680cc000320000000000000000000000000000000000000c41802f0000b80000005a0b00002b0000a81482800009c1302504808c000220420800f81e0000740e01b0000000d000000000000000000640001800005c0b0150000000a0130000480881000003c0700d01802c0500901001c0300500800c01001,
0x8000ce00033065000190000000c6000310610c017c0005e0ba1700000000016c2d0590b015c2b0550a8000298520a21402784e09a00000000000000000000000000000000000000000000000000000001302584a09200000000000000240000000000000008e11822844086000210000821001f83e07a0000003c0760e81c838,
0x800114224000000002204388610a21000083104000000810000000000000000000000100000000000fe0000007e0fa0000007c0f61e8000790f0000000000ee1d83a8740e61c800000000000000000e21c0000000000000000000000000000000000000000001bc0006e0da00036000000000000000001ac0006a00000034868,
0x800000000000000000000000000000000000000000000000000000000000027c00000000000000000000000000013c274000001380004d800134264000001300000000012e2584a80000000000000128000498921220000000000000000000000000000000000000009000023c0000011c0000008d0000000008c11600000000,
0x800000000000b40002cc000b20002c4000b015e2b800000000000000000000000000000000000000000000000000000000000015a00000000000000000000002b000000000000000000000000000015600000000000000000aa00000054800000000000a814e000000a614a290000000000000000000028c00000000288508a0,
0x8df000378000dd0003706d8da1b20006c0001ae0006b0d5000350698d21a23400000019e33800000000000668cc00000000000000000000cb194000000000000000000000000000000192000000c80000000000000000063800000000630c5000000620c3000308000c10003005f8be17a2f05d8001740005c8b80002dc5b0b5,
0x8000000000000020400080800000400000ff00000000000000000000fe0000007e8fc1f60007d0f91f0000000f71ec3d4000f41e6000790f11e03bc770000003b4000ec000000758ea1d2000000e80000000000000000000000000000000000000000000000039c000001cc0007280000039000000000000718e21c2000000e0,
0x92023e4780000023a000000000000000000023800000000000000000000000008d800000468000000004648c0000000000011722c4540000022800000113000000001122224400000021e0000000021c4340010c216000851092100000000020e0000010620a4100010300000000000000000000000000000000000000000000,
0x94b294524a4000000000a394628a510a19422825009f8000004f89e93c2760000013a2724e09b8000004d89a934266000001322624c000000000000000000004bc0000000000000000000000000000004b8000000000000012d00000000000000000960000000000012b2544a4000000004a09392624a4909192200048400000,
0x800304604c017f000000bf17d2f8000bd97a2f25e0bb80000000000000000000001762ea5d000000000000b99722e25c0000000000000016f2dc000b680000000000000000000b616b2d45a4b41672cc594b21632c4584b015f2bc00000000000000ae95c2b6568ac9582ae558aa954000000000002a6548a895029e538a694c,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c598a312000c4187000000c3185000610c1800,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019031e6380000000000000000000000000000000000000000000000000000000c698c000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]


noncomputable def kk : List Nat := unpack 11 kw

def pw : List Nat := [
0x93981a4a5ff92a80249a019270013b4351bc32201c8b85522a60c8998262042c370030d2435de8a738002c8e94b38e5308d94938a5288c9473865213412823e4fce4940a1e4f43690a4ce4960512180a489000b500c4c65414180e48d110d20504d665142812491220f00944e6069297fe4aa0092680649c004ed0d46f0df190,
0x925814486029224002d403131950506039234443481413599450a049244883c02513981a4a5ff92a80249a019270013b43519200e4542a113304c408586e0061a4869172dcef4531be320474a591b292464a3a6825047c9fd0f27a1b48526724b02890c052448005a8062632a0a0c072468886902826b328a14092489107804a,
0x9130cec7c8f31722a1a8c911f27f43c9e86d2149d497a6d25899c92c0a2430149120016b01c9191928e01898a221a50249211b2932a0a082826a9107811d297328a104a27300c93c0124cffc9540d25200276993216c442986e0064480386922245cb69152d8efc549bc322474a591b292464a3a6a25647c9fd0f27a1b485267,
0x9980009d4d112e814660002723424b6051980009b8d012c8146600026d33e4ae051980009a8cf1288146600026833a4960519800099cce140a1e65c001c93364fe8799700047ccd13ea1e65c0006d3324c287997001028cc1439da64c0050f32e4f276993000694cb13b9da64c000fb32a4ea7699300012cca00722e1c48a868,
0x8d305454d6681d19c0146a9591a6558689541ae4dc004ca4445e4d38092fe24cbe8922f6244bc89000060107b8434c00c3591e0d24318f071626170369994ea6893419d0001b88b9a50061ac8a869218c58343130b61b4cca6d33e9a0ce8000dc454d20030d64543491062c19d8a8620da6653699f4d46780006e22668c97c0a,
0x9ac00a344198cf064b6c740d32b00900082b1a6b34d50d52b60a49b0d726e09c75000994e15182222fa6ac028d303e3440f0cf03a0006b0d459a6a80f0d000ab30698cf2f60a8d40d52b434cab8d726e5e4d3800994e15182222f66a4190ce00ab6c740d12aa0900082926c35c9b8271d434cab8d52b4002653854605ec151a8,
0xba7346130d81aa1aa080002001acb34d78511f00187b9815f84187a9801e65fc7897e1f665400252334670cf1a0460134d70201a8015660d31a65f46897c19e5ec151ac2fc024be9ab2f66a4bc9a71ae4dcc093800080265385460888d68051a60d06883319e0c96d8e81aa570120010524d86b93704e3a8004ca70a8c0bf82a,
0xb5c18ed606080400055ca680317c0245b2b302eabc092ab01801c5a95d268001004a840a824569b32a45680400916c564a89572a0aac0715d268001004a81626c80497f10c5f44297b1085e441800400601bb9b100c3dc280f10843d41f0f307abf481af21f0bc0790f92d61180104920a3eccaced32612cca0004a491d24a0f,
0x8826c632cad008004000ac94f00a314048b62ae5395c01b5600555580d00e2d4ae9340008025420641c2bcda87b6ac2e8ad008008000ac94f0062dc048b62ae539568105560345700415a6cd0406b40818d0105d63045d8a110624430038b51664ccae9341626ca549474dc6813519e4d0674001194001a4da0082b21fcad87d,
0x97c0123480297f11a5ec460d505a344160cf056df4712d31c235c9b9812700026517805481c13a2836e020ad8822b2205b18cb004000ab94d00a314048b6570069580145560305600415e6d50787340e1a58f91e62e454350030d26d0589b22ba4d05993300e2d65494740215c3790b4ea6893699f0da6653399c000c408c9b6,
0xb791105f00497b3745fcdc8d726e6049c0d3370002651780548110122544e8ac138d43760b8670055a8394689556fe2386b9370013281522b04e3486a17b374014678271a208d680dd59c35dbd88b6f2224000d640880912a2704e3486a17f372224bf0096f035cbe9582f655d678243024e0004ca2f00a90122504e34cdc158,
0x8d32ae0026502a1a809d1597b37c6ed1506c44c1911205e63045d8a110624430340030d64558b06a4506dd030c440a2f80100000a2e46a9bc996525371a04d46793419d0da6653699f0001b88d97800c0a956aae562021ad8274046f40497f2b85f4ad97b2b46049c0009945e0150d5378014678271a208d680dd59c35dbd88a,
0x84b32800123a4a0903d4e19b074c288268fd3446317904300094a6520f46291d248d31f03cce11b074c288268f734462d7803c00094a6520f46291d248d31f03c4e08061ee1407c8521ea1387984d1e21307d99500083d18afc380014678271a208d680dd59c35c699586f6229bc8881ae4dc004ca05435013a2544e5f4df9ba,
0x94955803d5781256005159817570068048b6556031ab87a6b41f9ae87f9da64cd29964da67d371a04d46793419d0da6640006e38e9488da224002b4ac82738c018799c21e27047d99500094a6520f46291d248d31e83d87c1c500411c7f84d1eebdc25af008012cca00040682123a4d0903dce200209a3f8238f25ea11d7883e,
0x8f838a3dce20f5386124822fc380348028d105e33c172d41cadfc4797e0125f4df97b37c92c55a4c1588a836248154898322461508902f3c1228f088c31822eef888b14220ef086b122181a00186b22ac583523035a8a0dbb8434c81862a0e1988246380400000c5c20237a6049c00716a354de02b1a6b34d78d726e5e4d3ccb,
0x8d304834411ad01b4b386a2260c88902f314220c48860d726f32ca4a6a33c9a0ce800236350128693903dd7804148c2a11205e7784358910c0d000c3591e63c1d5181ae0985acd100a3425a8cf96933a5a0cd9674d0674369994ea68a7699334a6580006e38e9488d8f938e5acd100a09a3dcd096a33e5a4ce96833659d78041,
0x8b840a2f86a9bc001328bc02a55cd5912a2745609c019cb00000c65805198000032b9010d8d071ca00000c6580519883cd338535a8c43ab1f23c1a8018693900900082738cd88408291a46049c00716a354de02b1a6b34d78d726e5e4d3ccb292ae00d00916caac062753441b4cc8000dc71d2911b4448005695939201467827,
0x87d6ae1ecad0082b2724ab94d0122d95c01a5600515781255803d5580c052348c09381f271cae9349524c4038b51aa6f0158d359a6bc6b9372f269e659491f6654259944da67d371a04d46793419d0da6653a9a20001b8e3a52236889000ad39a018798431ee1007883c5e63f5788f71f6654000f848e925018f409a730dda03,
0x83d5e43e1780f21f6654000f848e925010f408e738030f708a3c4210f307abc87c2f01e41180104d3983d4e1a4b156f048a3160d48a0dba0217281862a051820100000339609800a2a0d8920552260c8918542240bc094e431822eef888b14220ef086b122181a0018492081ac8f2fc380c783aa3035ae10d320e394d8841359,
0x9491f271d371a04d46793419d0da6653a9a20001b8e3a52236889001d000c3dc230f30863c41e2f31fabc47b84c00411ce70f538692c55bc1228c583522836e8106020618a80c5d4cb292918543bc21a920553be2223ecca84b3289b4cfa6a33c9a0ce80038e46cbc0f8054ab157ab16ac1203482700a73c030f10843dc1f8f3,
0x80539e5f80497b37c5f4df8260028a8362260c88902f025390c608bb14220c48860680061248206b23cbf0e031e0ea8c0d6b8434c838e5362104d643eb570f65680415929e0245b15729cae00dab002aab809aad020aac068ae0082b4e68d53782c4d915d2682cc9982b1a72a498acd35e01c5a8291a45e4d38d726e6049c4cb,
0xb771a0b346797934e35c9bccb2929d4d126d33e1b4cc8000dc46d1120104e74c0497b37c5f4dfa2a0d8898322240bcc608bb14220c488618127132ca4a6e3409a8cf26833a0008d97804e3501517e0d2748020b101c2bc06aaa166008000091782b4078b32672a49880717600100804404ab0e89b81a46e5028bf4062dc01000,
0x9571a4014689d519e7506b9373024e06a9bc001328bc02a04a8a11817e3ac248be00970a3a0bd9555b40ccc0938001328bc02a04a8c0bf0d13aa024be8922f6231c28e86fa3816d0325a40ac00178300095142302fc33cea0051a60d06882c19e0ad6d8e95a6385188754521a98f91e62e454350030d2748bf88705634c6a821,
0x9c80480046a9bc1ae4de659491f6654259944dc6813519e4d06753a9a24da67d3399c0da6640006e38e46c141781f0099010090900a8ec8061e60dc7883c5dc3c47b9875e23dc7d9950003e004a4448e3d0269d800c3cc218f10783dcc3af31fabc47b84c00411ce70fb32a12cca0001f08080484848e3d1249d70125f4ac17b,
0x86e38e9488da22008808ed9aa1aa619660d30008886b009056768030f10903dc1f8f307abd87faf01e41180104d3b0930563c2232c643622b1c6b54178d000a34c148cf04eb406d2260c8c50893bf154924eb8f5386918543bc21cc4c2f2251aade44497e3ac8c43aa4b1568a43524514ac7c8f3c122cc5c8abbb2121a801869,
0x9dd00c3dc1d0f509c3cc268f1098bbc76afd2083ecca8004a43e100a4409277076aee074914528f600ceec848f509c3cc268f10981a801afd2081a4e40483b2090008d53780aced00800000c59aab0182b0020b10222bc082ac3a22cc99ca926201c5d8291a45e4d38d726f32ca48f938e09ce9a003a03eccaa673381b4cc800,
0x8f15ee1257883d5de0dc6b937996525228a5776425371a04d0674259944ce670001c72363501286b0903ccef0051a20bc6982919e09d6a0e35a03691506c44c1918c119628449e18ac77e2a9268ff4923e02300209a3c57b8485e6109778361ae4de6594948a295dd9094dc6813519e0966513399c00071c8d8d404a1ac240f1,
0x8ce00a898320d304834411b14224b386a3bf1548902f2491f0c4887046004ef45404d1e291ce1af3088bbc1c0d726f32ca4a4514aeec84a4b156f048b26a33c9a0ce84b3289b4cfa67338000e391b1a8094358481ea77c028cf05c34c120d1046b5071ace1a88a8362240bcc608cb1221cf0c563bd1509347fa471e41180104d,
0x8b32672a4a297e3ac8c43aa290d491452b1f23cc5c8abbb2121a801869390090008d53782b40782b3b4ab45e8291a45e4d38d726f32ca48f938e09ce9a003a0694cb04b3293b4c98fb32a9d4d126d33e99cce06d332000371c74a446d11203012784552491f2ef88939d138c543226a33c000e391b0d611cd1a263c009d680da,
0x9de1e27746a9bc05637c6982919e09d680da1ae4de6594908c0093419d34a65a769931f66542599400071c8d9781f01201286b09889cf10e05a40b1be08d1a00146982940c319588161600105781355e30d0208b19e09dbd0db5a0369131e0344028230023425982698733e594ce96433658c7b0061ea77c799de1e2774249dc,
0x9e333e26ccd89a1ea110788427383e5790f84902a9df1123467818a86444e788230029965247d9959da64cd29964d46782599400071c8d9781f01201286b098790030f72c83ccaf8fb32b3b4c98001f0130780f433a78c542471e6ef08739b130c4c2f1a20148946a1a12cc67cb299d2c866cb1acf0463d8030d000a3d4ef8f3,
0x8f938e9a0ce86d332000371c74a446d11203090094f31ac0563acbf0095b63a0be9ab2f66a5c21a641c13c7b0061e60dc788361ea11d770f15e83f97e106098791188754962ad228a563e479e0916776424bc9a73024e2659491f66553a9a24da67d3399c00071d2911b4443e0240250d6794ef0d531c3c8030f72cc6800519d,
0x91b444350f490977429435003488770349c80907981200105634d669aa1aa512541e7012785011db0523486b9379965247c9c704e74d001d04ce670369990001b8e3a52236888021e80082c4070af01a2b4062aa166008000b326601c99000402010044a83ce364151bc59c0991205e1a87218910c0d000c359e52f269e65949,
0x9ec0082c40e0af0362b40d000164ae0f58a24603acd100a5b60d4d096641e1407b00633e284ce8a033627c269061ea1387984d1e2131d39055fa410d29969da64c7d9950009487c0d5056124f51dc48a294241e5776424350030d27201200105634d669aa0523486b9379965247c9c704e74d001d04ce670369990001b8e3a52,
0x94f2ae5395580d15c010569ed1627b0049862ba4d0599330546f2549441a87a4021e8400740bc9a79965251185923401d298b238c5dc899a322a6908b9a50de42c8c9b623e66a769934ce670003c8620470f70082b61e0ac8776a82d0ab94d556030ae93400080402ca80102b4f68082b6548ac9512ae540ae9340012a0040b1,
0x8df23401d6802a2326d1020c04022d08985322a1508b8556284415580d55c04c8f99a4d4678003110d2470578d5056d50029f1016714ba1c32e6470bb9bd15a6fc571c115e724cdd0f32f3b4c9800790718f800b38e5d4e29743865cc8e1ee0de42cde8ad37e2b8e08af39266e879974ce670003c86207bc3c15a010d505a159,
0x8e65a237d678d94541b1130644481798910c6284418c1174dc6813519e4d0674000691ac3501591b3e639d170705b00c48d0074183248c9b4004001009e700a7c5b00806aa1e0ad0082b253c049860546f0bc95922614c8a85422e1558e11b00e4c8ae9349965055b0192ae5388f99a4e4684003110d2472540af1aa7c832227,
0x8680061ac843103de5749a02926c35c9b98127132ca08fb32a12cca26d33e47ccd2673381b4cca6a33c9a0ced0f32e9b8d00007901ba540af3ec53cac00801230cad9f440818d000562ba4d1570132ae5380031162b2a0579193ea2d0021e70125e4ac87c6b21f5aa878556034004a815e804ad9f400a34c180d105033c112d5,
0x8e15a40b0680051a60a4678275a0375bd88b40a30c0414f2b0020249dc2b67d0bf0094006c4bc8832f66f8be9bf6ec344130010567cc129c84541b1130644481787c9c74441608d0072327d5669aa1aa7c8ab94e55c04c8985322a1508b8554a62c98910c6284418c11723a5d5230a8778435240aa77c445228a538c7c1dd907,
0xcca23688c7c2003f47b45600400879c589ec0127e07a9f70927705993300094923a494892a0570f82b4804fc80f55a2f45600440475c5897a00091d248b215c3e0ad0481e8024fc00208e3c8268f15e20f977838096650002474881207a9f700c3dc228f10843cc1eaf21f0bc079046004134ec0f538692c55bc1228c5835228,
0x94115e7d87d9950966513399c0da665371a04d46793419d000f20374a82367f0f68ac008010f38b13d82cc998009502b9008083f60187b8391e60dc788365dc3c42600208e7387a9f7406098249ea59e3646a1f3054004138d104a339bb9b159a6bc149361ae4dcc09384481798910c1f6654259944d0674002520d291d24a44,
0x91d2ea718f811f33543ccba6e34099cce06d3329a0ce8007901ba541fd3883d8032091903c4210f307aac80c2f21f0bc0790b0008118010ad2f0808eb84d3b0020fd9570f2d5c3d8f53ee568fc8493b8800fd0f938e8882c253164918543bc21a920553be222930563c2230914529c63e0eec838680061ac843103de2cc99ccb,
0x82b3e6b34d50d726e0a49b02539132ca4a220b04680391928e5fca28d52892a0fe91d2ea1a0019130a64542a1170aa1ac843103de718f811f33543ccb86d33299cce0007901b8ff0041620605680f566321568bd0107ed0406b4041750005623001c8d9fc15e7d85993322614c8a85422e1558910c63045c340030d6421881ef,
0x8f84060655b8ca15c7ec021e741a1bc0498895251d0005662042d8e91c4e46853399c0001bc8ca0223e9d4d13c840000035a01160838391c23084600391b3fe4743b31e2401b8ff253164718f81170aa4542a1130a6c40f791f3349d4d100079080058a300e8710c2b1e2401b8ff275344001e411b3fe20cbc1d26ec34413001,
0x99d00046837ca844a814051a32d6684b519f2d2674b419b2ce694cb4ed326000260f94080187a8381e60dc788361ee13d770ec5f8408230020923d5cd0993445d92205a38a5d02698a4a41d98f12048e1848e0072328088a85422e1548985362042d8990f1f6654259944d06753399c23e6693a9a2a1e65c0011a0df32907225,
0xa07010564a795b3e855ca70ae3f65749a00095002100a06010564a795b3e855ca70ae3f68001c8f600c3d41c0f306e3c41b2ee1d8118010491ea02466b9a13283901a440b491c30b1321e5749a2b83d62cc999a22ec3e50204d31532ca09c52e8470039194044542a1170aa44c29b102163ecca84b32943ccba6733847ccd268,
0x8020928207ca041f665425994000914262464909307b20900c3d4250f30863c41e2f7200bcc7d2f11e83ecca80048c921260f81ec1250400519e09c6a8251a6090688235a0379670d8054004138d104a3391109544e275018407303bdce8fb5e23d02400208e3b17783959a6bc25994000914262464900a06b1a3448801bb0f7,
0x82926cae0f5ccb2822cc999c52e89483b31e2403e5020f6412934373192349243331522691c30b1321e134c52440b4470039194044542a1170aa44c29b1021612cca26733847ccd26833a9a8cf26e3409d4d150f32e0008d06f95082d03b773620012284c48c9207b8281ac600d1a24400828030f50703cc1b8f106cbb876046,
0x9934d06740006948c834a34a84163d904a4d0dc924332470c2134c52440b44700391940445c2a9150a844c29b19234c5489b1321ec408591f3349b8d026a33c9a0cea673380008d06f418010568121620445781055c309560bc40a119018405e63e9788f4090008239025fa13d078cd0108190020a44a814d11763024e06b937,
0xa0615e7d6549474101ad0105d4006d1881b623001c8ea0e63045d8a1106244303400322e6948a9a422668c37a0c23e669371a04d46793419d0da66435a010004690780b38e5d4e29743865ccdf8a638229dde10d37a2a5df1110d000ce499ba1e65d3519e0d6804369994d06740006e23a838bb9c715047430312218ef086ced,
0x8f50703cc1b8f106cbb87891a41e9a0ce86d3321ad00ced3263ecca8004883d826a1827132d0800030285c9bccb4200006ba1626d32d08000052854b950f32e46907800386850b8d0f32e4690780038284cb850f32e4690780037e848b7d0f32e4690780037a844a491a41e00265a100082c40c0ad01e2cc99ab3190ab45e808,
0x825390354de2310eac7c8e8d742c0a50a91a41f32d083c84009d4d10000d25e01521a1a2ddcd88260028044a02b3e6094e42cd354680050d531a68c4b18142e0a50a91a41e35d0b1a532d32d080001f03c4cd069730678ce223432105788f74481792320d624430340030de614e28a3776290e317723a169880594440ec7c006,
0x84c1e271d0ea1b33a278cf89b740405ce0fc7323b82400208e3e1260ac4902a9e111877c4447ca045e61097b848336574259944dc6813519e9da64c002440983c4e386943881a54944400080049da1a87cd660d3054868bc9a744686665a1023483c6ba160003c4cd0697303e0cf19c436014698341a20cc678325b63a413001,
0xa1d09a860c0a170528548d20f1ae858d2996996840259949da64c7d99538c87835a010da664002441ec88c7a2201468882c1c430ac408591a41e99cce0007741bd0f97438802c8e177a1e65ce0a13386850e499b37a844dfa129da64c001c643c28d110583886158810b0dc00c34a1c7762908d20f4ce670369990d680400244,
0x8483ee674b099b2c03d11024641a1a00186f43eeec520f94081350c18142e0a50a91a41e35d0b1a532d32d084ed3261ad0086d3327190f0004883d911a211a2ddcd88260028044a02b3e6094e42cd354680050d531c67c4b9a312ce687b3991dc120010471e466caf2f107a3c80319d3c6919068680061bd0fbbb1483e5020f1,
0xa0d4481798910c952518cd96333a590cf9651ec885112220d000c37a1f776290d29960966527699399684035a010da664e321e23483d3419d0009106aa2340d2a4a2200040024ed0d43e6b306982a4345e4d38d742c46907ccb42000034a22444345bb9b104c005008940567cc129c859a6a8d000a1aa63cd18967323b8cf962,
0x9997748953399c4d46793419d00088c6a22614a911121c643c001dd225120e14751784340980082b3e6094e40d54468c43ab1f23a1a00186f43eeec5202942a469078d742c9d4d13c84001b4cc86b4027190f0004888904b3991dc68805048004684b30471e413478af107ebbc1ca0304c805032cf1b2024c302a3785e4aca46,
0xa2a44488d138000d28a42c11a41e88d138006228a0de1792b23511302b3121b80186920ec402cccb4204690786d3321ad00a67338ee91280044689c028d3060344140cf044b54722d11b8b3c6b026002094672cd3540acc4a250bec4c87a270cac5489a2b0dac648d06e0061a483b100b235d0b02942a46907a6e3401ad0086d,
0x40186b4021b4cc86f4541a51480045642d3399c6228a00006f]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F kk 11 pw (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (118 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 3 4 fn rows (by decide) unsat

-- gate elimination by restriction: the lemma and its helpers are adapted from the public proof of L-meta-70670
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def f0 (x : Fin 6 → Bool) : Bool := (9223372034350819840 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (2147449072 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (32620 : ℕ).testBit (tableIndex x)

theorem e0 : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem e1 : (fun x : Fin 4 → Bool => f1 (insertBit ⟨0, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem e2 : (fun x : Fin 3 → Bool => f2 (insertBit ⟨0, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lo2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e2]; exact sub_lower)
  exact h

theorem lo1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [e1]; exact lo2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 8 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    7 (by rw [e0]; exact lo1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩], 13⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126132__k8

theorem PEqualNP.Outside.V_meta_126132__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223372034350819840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223372034350819840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126132__k8.upper, PEqualNP.Outside.V_meta_126132__k8.lower⟩
