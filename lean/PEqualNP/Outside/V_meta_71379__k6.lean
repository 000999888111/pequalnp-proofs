import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71379__k6
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (60640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw : List Nat := [
0x100037400000000000000000001f0000000000000000000000000000000000000dc06e0006d87b022138000001b4000000000000006c87a000000000d8000000000000001e4000d71ac1e0268770120300100301600402006,
0x10760e841039000000000000a4384000000000000000010214400000000000000381c0000000000000000002500037c4007f0fc140278000000006f0000000000000000000000000000000000000fa0000000000000000000,
0x1000000000000000000000000000000000000000000e810a00000000000000000000000000000000009c42000106000000001ce000000e6000000000e50000000000000000000000000390000000000007185304c00071000,
0x11e60007900011401c788001e000000000000224778001dc000000000000002a00000000000000000000000ed110000000ec0000000000010e218000000003ac000001d40f00d81a0320600b8001d20000000000000000000,
0x100000000000000158000000000000000000000000000000000000000003e0000f70240007b000000000000000aa0000000000000000000000000000f50000000000000000000000000000000000003d00008b03e00000000,
0x100000000000000000000001fa0001400007a000000001f800000000000000000000000000000000000000000000000000571183ec000001f40007c8000000000000000000000000000000000000000000000000000000000,
0x111e00000101000000001000000000000000000000000000000000ff11c2347f0000000000000000000000000000000000000000000000000000000000000000000000000001f0000b0000000000000000000000000000000,
0x1000000000000000000000000000000000126000491090000008400020e000000000000000010600000000000000000000000000000000000024400105000000000900000008200000040c000002040000000000000000000,
0x12244440000005200000000220000000000001002d09d0000000009c0000002c89b1340000000000043c0002007e2640009812e2584a8000000008710d21842c0000000000000000000000000000000000000000042800094,
0x10000000000000029809800234000528000000002100000000000000000000000a4000000001190004600000000045c000000000000000000028c10800144284000000820002d80d0002804f91613c4540002a22844c00000,
0x10004780000000000000000000000538000000000005f0bc174000000000002e00023a4700011b00000000000000000000000000000000000000000000000000000000000000002b000000000000000000000000000000000,
0x1000000548000000000000000000000000000000000000000000000000000000000246000000000000000012208803800000242000000000862a0000000000009011f00000000000000000000000c00000000000000000000,
0x125049c000000002ac930000000000000024a000000000000000000000000000000000000000000000000000000000000000000000000aa000000000000000000000000000000000248000000000000000004500000000000,
0x100000000000000000000002644c40013025e2cc0012e05c11896800000000320000c60b49612b000000590b100000000000000000000000c42c00000015e0000000015c2b4000002542b000000000000308000000009482c,
0x100000000000000000000000000000000000000000000000000000000000005c8b82700000000000000000000000000000000cc0000013726c2dc000b60ca000000000002d45a000000000000000000009a93400000000133,
0x10601a00000009200000000028028001420000002414117e000000000000000014027e19c000000002f80000008e4f89e8000000005e8000002f09e0bb000000000082760001793a00000000139000000000ba00000000000,
0x100000000000000000a39461860000000000000000000000000000001840000004a0000000003206200000000000000a28c100000000000000000351440000000000000000000000000000a18000d2000000c00000000001c,
0x1000000ab80000000000156000000000002aa550000002a6000a9000000544a80000000000014f000000a714d000000a60c5296528a48c400000000000000000a400000000000000000000000000000000000000000000000,
0x10965a00280000059c199662ca590000002c6588b0960000000af81501e074000002bc5740015c0000000000000000000000000000000002b600000000000000000000000000015a000000000002b20000000000056000000,
0x100000000000000000081782ee5d8ba97406a348398d11a0000b99722e2000b816f0005b8000000000000000000008c390710e01bc6786e0681b43602219c1ac668cc0000000000000032c650c91905b4b616b18e318b5169,
0x1000000000000000000000000000000000000000000000000000007500000000000000000000000000000000000000000000000000000000e8000000000005e81b02403c058000000000006984c000000000000005e400000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b1aa00000000000000000000000000000000000000000000000000000003503b000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x124e0015f94a2cb77cbd800406524b25df2f60009d9482c777cbd8000d64e8ae5df2f60025f1272932e8a425a0bb2f4a50062baa3093cbf1895e8190382bcaf89d5ac2cc1a8b14b32972d4a6cb72a12e4a94c12a8002ef97b,
0x15ae550accbe24e001691532b12f8938005a2548abcbe24e001679512ad2f893800598540aacbe24e0016514f2a72f893800590538a8cbe24e0016394d29f2f89380058a530a74be24e0016194b2992f893800582310624be,
0x1274b20a72c329777cbd800b5a7e48700770e0583600025c0043381b0d22ec9a9702665b89896d8b61022810e2721289b804af40c95f94a0d64e89d94859453d608c4bbe5ec005ad3ee49cadcbe24e0016e1552b52f893800,
0x18c62922b1112721289b804af40c8fb9273f24389d94857e5283593a5a454d6394dbbe5ec005ad3f65580093102e4bc0ab8600e1b0000670261a4231352e24ccb7c5913b1484d9390944dc0257a0647dc9393b290afca506b,
0x125e055c30070d8000348690ce04e2f1188b2278fe0763f6558fc90e3ee49cff96726e0110096827212abd0322765215f94a0d64e967951590539019490016b4888012660609881d25e055c30070d8000338310d211c9a972,
0x106a428041cb21a724861c7216714851cf21c0021d1cc0ec1d8ff9773fa5d8fd9753f25d0fb9732705e101949bbe5eed69110008008c161b5a444001cf21c582d691100041c2515fb5a444000390640049a81926608c9881d,
0x17261a1c88675183a43600fb5a4448384a0720c96e1555a454d6514f59053aef97b400460003872723f4111cc010410011cb1fc724469c71187147e9030fc4043e8ff09e3f42741c154d5092dad22273c871070940014683a,
0x129eb20a70004b67309b9041fa19c1d0e82700e8113721d16b4888005569e4e69051d2088820023981d8818261fe148808391fa0e21d8b96d22d9b08b26be18c1b00306a429558f95423dd4c8f352e3c41d87374a30dcd8c1,
0x1290001c38cb0103c44325c14ce245d00400b1402c00901a00c2da8e0c0cb026b240f0c8c260360063280503505a3446a0cf0ea3343a36104ad581200703834c0757b00899003390012a601045a036b04622002300e4192ca,
0x103834c0719b0295ec021360024e47e92f02c4d40c93102e4cc0c13b290001c3b2d4ca3cc059990ac65c459951f4fa82e00400a00c2d9932d2c8c2625a03401c0e19b0295ec021360024e47e92f02c4d40c93102e4cc0c13b,
0x1000e1cff0560166642b197116fa82e00400a6546300924464c62b2e1b6c8c3b80703866c0a000af499d2d8cd00416c2e3eb0ac0100299801600c2d9972d8654b59932d4c8c6a8ce01432c7880901a3446d0cd0209680d007,
0x166c3706800a19a16c018a719e1e86584d65a3cd370114cc079320067340c1c902f720024330003360506980e0da5e6bd8044b40689b0012723f43493926a0649981826205c978165a454d6514f5905383593a2765215f94a,
0x127ae4477b8a1d61ac9d2c829cb0ca58002621b0458000ce0bc3493b7263c9c40ea0d64e96514f5823100012f0d8170000670601a4a039b1eae387686b274b48a9ac729a0009986c0b6328cc00b01248ccb8c932a320c98c7,
0x10bc65c6499519064c63b231ac96c1d99b0295ec021360024d46a92f0b84c44593901e4cc2d86d00e4eca42bf2948008c5df2f6001c30d11b4000349430ce025cb0f47223c03593a59e5456414e0004d4360d500019c04869,
0x16be1141d0c820e128002a152ea50e61041fc3f064808396338e486d38e0cce286c204008808c739e43ad691120e128002a1528730820fe1f80e86400306a1901b8b06d220dae0510720c8002a15284041d0c719466005809,
0x152097c8203a19200c1a82c06e2b5af83a840400810023983247f8c820231c1c83220e128002a152ea514825f2083f01d0ca0060d41603b2540dc5635f102d747035806e0e41900052ea51480ff190008818262020e5b4865,
0x12a6b28a7ac829c1ac9d13b290afca55df2f6001c332c4ca3240110304c4041c8fd070da432b5f08a0e8648ff19041c25000542a654ba94524a412f90419400c1a82d06e185b08256b41407e0ca0720c8002a1532a5d4a292,
0x100a654630090bc64c62b401baca06c3261aec8c3b8cc01400c538cf0f432c268070ba96c1d8d301c66c0a57b0084d8009351aa4bc2e1311164e4079330b61b4038d11b473c875ad2228008c2c729ab0ca5ac5298b70aaad2,
0x10e2724381c70de71437104194a5414c5717ce384429107ea4c142aa236a8009298040a580626223f14c9e4550cd1b0a3c620631680dc58026fc87d8660006580586927c66413b8a1d8e3029bf42409788ea600be9e092004,
0x103f1640628c056a5c2283a0447300435e1c272c389c90e071c379c50dcd543fa5b0764d8009351aa4bc2e1311164e4079330b61b40386b274afca52c829c8008c5ad22273c8713b29177cbd80070c9948284d010734749cb,
0x138a4103d00a1961ec6787c66a2a19d8a91a603abd8041a2369368547325113985573e5149b00126a3549785c26222c9c80f26616c368072765215f94a400462ef97b5ae55168952000e186606900a1dc0006905c19c09c4e,
0x10511549f9070940e4195ad2228008c2c5298b0ca5abf294000e39040d2314010ff09e3f425b540567143d10104240c199070956b48880051871c8203b14e0ac1d0cb6aa1387e0022061b0808cd1fe332d691120e1280028c,
0x16ac0922701f1f80094607a2061b0808cd1fe3309d9485823115f94a0d64e966150400462d691120e128001c52082b42835b15e3f0010340063fc3503b14e0dc5690306640410c2211d0807fa8d03f13c1729107f14c23293,
0x157e5283593a59453d0011820e12ad691100071c8203b0d82152e89926c004ff05626a0d499823262074978152721cdc40bc70c01c360000ce50a2e9168a22694d93251e2ac3482e3fa25cfd8963f2254fb89407432db10e3,
0x14be2709b0013fc1589a83526608c9881d25e0549c8737142f5c30070d80003381b8b6082298595324c5488ae3fa25cfd8963f2254fb8946c0149ac03789c07c7f00251829c7e84b38a2b4808212060cc348c52765216194b,
0x10464c40e92f02ae180386c0007f4879f913619c099fb22a7dc8a45405114c2cc59018a4857a91252a5c3113b290afca506b274b20a720023000227426846d6dac06806a1e80183724c0d4550390640020e35451a0e839887,
0x15905389d9480d64eaef97b4004601c83220e12ad6911000730e390412a0692d89826c004ff0562723f49a83526608c9881d25e055c30072765215f94a001138fe1fa3f07d83689403496c4c1360027f82b1391fa4d41a933,
0x13fa278fc89d8a0162310a58b428a2c05a51c181501355304b94b06306c00c1a87a89e0f9468736bc0e1ad0506b237dab0246aa1387e0021fe1a81d86c0d231481833202086181088504121390384423a0e88c5823116514f,
0x10660140184300a299978366481e00480d194029960c91a23506787519a1d06980e70e0680385d4ba2193301e4c801abd8044b63a1c48ba7240bdc800926c0043300026a3549888b25e1709985b27203c368943f6290fb840,
0x111a7dc201fd14177cbdac5298b28a7ac829c4eca406b2748008c2c729a41c255ad2220022d9fa398724820fc0740dc27008392244e58908604da1412f06c00c1a82d6d2209b082539e4381c832000a854c9cc38c7107e83a,
0x101c01c0e2610a69980f26400c7fc1a57b008e343339205ee4004936002198001351aa4c44592f0b84cc2d93901e1b44a45405113c1f2920c2a343986908e7e48835a100d5427c560523f80129416240c369010d709080c1d,
0x12f6b5caa2d12a4b48a9aca29eb20a713b2901ac9d20023000233c610d81a02800a1961ec6787c66a2a19d8a90009c9360d21a03300284f00a00c218050becbc1b3280f23280500901a3340832c192e1c2b0d12f433c698d3,
0x1088fd890bf40840080280509e024068cd0203446d32c192e1c2b19b02834c070070389cc2aa6d0a89b808a6603c990031ff0695ec0239f184e646039a060e4817b900124d8008660004d46a9311164bc2e1330b64e407ddf,
0x126608c9881d25e055c986870c01c360500d21a4fc9178cc0aa300418bc28d520b853c2d14e13486824e17106858414fb8403fa2809d94859453d5f94a59e5450011800116cfd1cb06e0bc0599707a64c7e19904e6541e3fe,
0x114b18c8ca6f1ece6c60aab2391b48d2791f0e946186c0684d8009350324bc0b13102e4e47e9330307f82b5ad22241c252002304eca42dc2ab77cbdad22a6b28a7ac829c001c383702a229330a126c004ff0562723f49a835,
0x126a0649781626205c9c8fd2660601b8150720c900118bbe5ec9d948000e1c1d01d044410011cc0ec3f41c10304c0ec981011c43fc2943b172d7c31b6916cd84592970b51644fa65112e4433a9914516c50a67114e4c342a1,
0x10d80d0fe8d13f61c8fc8d03ee33c9b0013fc1589c8fd26a0649981826205c9781620e129001185905396394d58652d608c4bbe5ec9d948000e1c0a80306a4294603e89c250360343fc158fb8cf3fa344fd8723f23409b001,
0x10001b40b0022060e8808511fe0dc7e82420a379af12c6ba4adac8ae6ae2adaa9280740754b85a52844d4805951c26a2c89f8ac44a2909c8a02654603e4ca225310ee4bc21d2e08589c251c886771c505c50bd7102f12d01a,
0x10015ec008012765209980f27205c9881925e0609a81a0004d80e8d50da0580013503422c368160004c40c85c0da0580012f03016c368160004cc0780f400462ef97b0da0580013902e369c38150003440380757e529c3815,
0x152c032310318b004c7e84b38a2b47f8d238e1b08384a40046169153590538001040ce0ec0a014af60040019b01c03abd80100034c0c01caf60040000702e0edc381526c0740025b01e1caef97b26c074001fb0080109b01d,
0x101a3340832c19266c0700702ee1c0a8004de9943481400440c3f1010fad5015a8d03f13c1706800019c0a0ff1a43f4259c70d8714569070948008c2bf2941ac9d06d02c0008203b032008818262020e5b48656be11550012,
0x1160a8463aa5054a5414c6728d15c239c515ad7028b6c10871c109c90d60ec0ca00230b20a713603a73c872d22a60e4192d72a8b1ca6dad222000821010d20680599707a64c2b99904e6541e3fe088fd02100200a0143b809,
0x1336038038171a201c6981826c075001185ae5503681639e438fd8040720c9c38155a454d6514f5905383593ab5a44400104202070062970c51602442711ee4403265028730041cb1269b808c3526ee682483400718c09037,
0x10040140284f4da41e178b44e61554f84173e30a308508cc0a8e60085482dce582f06c00c0480d19a0401a864658325500124dc045320068c40c5cd0308b406dc80090cc0003481a3921ace38216d8211b488338a2b41d819,
0x121c7ec020008b6730e31041f80dc108508cc0aa300415482dd4f0b306c00c1a82c6d839db30e66be0e94b00c8b004c330000da059001180720c96414e0d64e8001030d00e80d00b32e0f4c985733209cca83c7fc111fa042,
0x10da0581c83200e05d6414e0d64e9c38155a454d6514f0004107e86801602ccb83d32615ccc82732a0f1ff0447e810932006720025370117340c0cd80e26c0756915359053800067006010041c909c7145683b03272c179cf,
0x139a4253904f86a2e13685454a0a9cc8c08ce1423004153c2cc1b00306a0b5b30e56c2094e28ad0760654c0208b406d500128c40c46681000801401804012035960c94c8019c80090cc000688071a60609b01d40046168952,
0x100a00c02103034024068cd020cb064a960189900345a03716009b900121980003b0324040e200230b1ca693603a344038d3030b14a60390656b48890709401c0bb8702ab28a7ac829c1ac9d06d02c0008206801c0cce3895,
0x108ca7451c5f0d21a0071070948008c2cf2a2b0ca58002083f01b804052a5058c5717d0908138e1109888f32a1b2338050cb0f2ca42fa610a6e343345405073010a920c20d80183505871c3535f102d68400fe0043f405804,
0x116b18824c31124e6c08a6f02899003390091164061cc010a5c161cb19c72436b5f0747145683b03271c6286801c8008c2d22a64d80eac829c73c875ad2220008210306a02c011031c83fc1bb65266d6456101038a441fc53,
0x152e3207f00220602c1a00306e010e28ad0760648081c38e3154883f8a61194a8298ae11c3400e26c0756514f400460688071a6062bd80139e438038175a454dc38155905388384a0720c96394d58652c001041f804c092a1,
0x15905389b01d5a454d6514f0720c9608c40004100101e7242fd338438b6081978365324b46500a852240678d3394020e6892392246180b5540048010058c4124028777360440480d19a04137814658325320067201222c80c,
0x119e1d4e688f84c1894b00c8b0121c88064ca051370114cc079cd0497242fe318128b6081508645320b41a00306e181b48826c2095ab0241f804d478588a22ec3400e076064038174b603dc38151a201c69818af600500118,
0x1016135c3815208008002650141c6d6911208008001cb00e1c2d6911208008001c900a1bed6911208008001c70081bad6911208008001c50061fd2d80f2080080035500201401843012179978366461300287719402866874,
0x140046146003001138000000da0583593a0ce008000680020adaa8010740100028c0060256414e72200c0006700408882002b5a444e600b0000e80200626c0753280a000e440180839e438e280338e010e5807392014001cc,
0x4172bf2941a000c4e0000000001f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 4 3 fn rows (by decide) unsat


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


def f0 (x : Fin 6 → Bool) : Bool := (16909539410841305088 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3939035648 : ℕ).testBit (tableIndex x)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨1, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨2, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [f2_eq]; exact sub_lower)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f1_eq]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 10]] 11

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 6 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_71379__k6

theorem PEqualNP.Outside.V_meta_71379__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909539410841305088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909539410841305088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_71379__k6.upper, PEqualNP.Outside.V_meta_71379__k6.lower⟩
