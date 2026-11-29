import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75139__k6
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (60128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw : List Nat := [
0x10002200008700000056886000000000ac00000000000000000000000002ac000aa0760004288407420c000001042a4000000000004088000000000000000000000000000c00007f0fc2a01787d0120800300d00e01000803,
0x10b42241f03d0000000000007800000000000000000000b22e000000000000000b70000000000016c2d45a058000000598570ac1542a0001642c4580000000000000000000000000000000000af15c0000000000000000000,
0x1000000000000000000000000000000000000000000bb11c000000000000000000000000000000000234000ba000000000001180fc2d800000000000b900000000000000000000000000000000000022c0008a04200000000,
0x10c20005f000000038300000be00000000000098000000bc000000000000002000000000000000000000000000000000005d00000000000038000000000001700000017a0441882504808c110001780000000000000000000,
0x1000000000000002400000000000000000000000000000000000000000000000027000000000000000006000000003c000630000000000000023c000620000000000000000000000000000000000002fc0000001000000000,
0x10000000000000032000000000000638000000000000018c00000000000000320910000000000000000000000000000000c518830c00000184000608410000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000004900000000000000000348000d11a033c67000000000000000000000000000000000000000000000cd198000000000000000000000032c000ca000000000c90000000000000000000000,
0x1000000000000000000000000000000000000254000000000006e0db00025000000000000000000000000000000000000000000000000da1b224c000001b00006b8d61aa0006a00000034c000000000000000000000000000,
0x11ca00000000052000000000000000000000039000000000000000e30000001400000000000000000388000120000000000000000000000000000708e01be37800000000000000000000000000000000000000000000000dd,
0x1000000000000000c8000000000000000000000000017000000000eb000000000ea000000000e900000000000000000000000000000000000000005800000000000001d00000000a000000738001cc0000001d00000000000,
0x1000000000000000000000000000019800000000000190263b0000000000002180000010800000000000000000000000000000000000000000000000000000000000000000000065000000000000000000000000000000000,
0x1000000000001e826000000000000000f30000000000000000000000000000000001e4000000f10000000000006811000000000000000001e019c000ef0000007709700000000000000000000960cc3b40000000000000000,
0x11f60007d0000003e47c000000000000001ee0000000000000000000000000000000000000000000000000000000000000000000007b09a000000000000000000000000000000000000000000001321a0000000003d400000,
0x10000000000000000000000206000000000004080010103611c000002000007f8001fc0a8000000000007e846000000000000000000000008a00000000000000000000003f0000000000003500000026c348000000000001a,
0x100000000000000000000000000000000000000000000000000000000000000009d212000000000000000000000000000000000000000001381ac000000004200000020e0008300020a0ac000000000000010400000000000,
0x102a43c000000e000000000020050000000000001b035094000000000000000006f21c1b8000000000000000013c1b400000000000000000001241606c0000000000521a0000f10c0900000010b0000000010a00000000000,
0x100000000000000000898001420000000000000000000000000000000000000000022428025800000444000000e20000000003e058000000000004f8380000000000000000000000000000000002200000003700000000018,
0x100000000000000000001210000000000024047c0000023c0008e8000004708d8000000000011a0000008c9180000008b8a322c4548a0a2000000000000000002684c00000000000000000000000000000000000000000000,
0x109e290010000004c41c93025e4b80000025a4b09592a0000009482d0181380000025049c0012600000000000000000000000000000000024a000000000000000000000000092000000000000002460000000000048800000,
0x1000000000000000001714528850ca1141280000000000000009f93e27a0009e13b0004e8000000000000000000014c3d0790f01dc3b0750e81cc290510a04e49c000000000000000004dc9b0000004d4000002684cc39132,
0x100000000000000000000000000000000000000000000000000000a6000000000000000000000000000000000000000000000000000000029c534000000005300014b14a1ec00000294524a41470000000000000051800000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a780014e00000000000000000000000000000000000000000000000000000000003e000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x11f40015f91525f77ca7800406450975df29e0009d91325b77ca78000d6430935df29e0025f0fa2292e889a5a0252f48a80624ea307d4bf1455e81c038250af8865ac2601a8964b322d2d48c4b72372e48ecc123e002ef94f,
0x15b847c924be1f40016b91e2472f87d0005a6474914be1f40016811c2432f87d00059e46c904be1f40016511a23d2f87d0005904648e4be1f4001639182352f87d00058a45c8ccbe1f40016191622f2f87d000582288514be,
0x11f44ec89abf22a1ac862c8232b0c8b5df29e002d69f91c2011c38210d800c970050ce05c3484826a4f09993a2624e62d8e78a03849c84e26e006bd03857e4543590c27644d6511a58228aef94f0016b4fb8fa24b2f87d000,
0x10ce0783483526a4fa308ea8ac3909c84e26e006bd0383ee3e8fc8e127644d5f9150d64316811c58e462ef94f0016b4fd8e200a4c41112f0f4e180206c00619c0786913a4d49e93327716472c521c44e4271370035e81c1f7,
0x126a0909994a2622909787a70c010360030d22783380f8bc3a22c8e63f81f0fd8e23f2384fb8fa3fe28c9b8014024c49c84eaf40e09d91357e4543590c59e46d64119406450005ad1c8014998232622909787a70c01036003,
0x10f441c2700051a0e81a8dd01072c701c91be71c6f1c51ba73c3d0008747303e07c3fe510fe9433f6508fc9413ee5009c145406452ef94fb5a390002001484aed68e400073c3d12ab5a3900010709c4a6d68e40000e41c005,
0x1076535d28a1732441c990f722439460bc0d80b6d68e420e1381c8385b847d6811c59446964119bbe53d000a4000e1c9c8cd0a47300410401872c681c919e71c671c519a40c2b1010aa3fc2a0fd0a70707c3541ef6b4721cf,
0x1206524809481fe51c7e94620e138001ca390718e21040762ec8503a0a4dc85ddad1c800155a7939a4143e052208030e607c20622c7f8892022207e83c876425b39056c2405af8fe06c0001a8dd5563054f8bf5322f94b8bd,
0x13984dc820fd0ce0e85d80c2020f87e8202061647f83d6cc0a9b001a6bc0a41a0000762ec8287c06e3e4e489338e34ce589238a35e0e0d185c36e130d68503648384e0720e0002ab53ea654ba8c4f29b533a654b67345e00c,
0x117a06d2e0327121ac020028a009c04843006109470686582099202f6460b81b0001940181a81a1a22986787b19a295b08206ac15c0384d1a602ebd8014c8035c801353002a2d017582289000a40720e16511a5904640025b,
0x1000e1c65808104008028670123b99b0866562a066006006198678831962080032c4dc995310d21a00184980839224ce58d485c41a130ff06c0001a82938e4e0e29376ce169af83d39e1e81c838b5a3900029f52e7307f83a,
0x10720e0e787ab5a3909d91357e455641195944696811c5b847c003872084043383a15007ccc8c432e30cca8c27d43ac02002006108c98716460b92d03000e134cd82caf60049b0052723349782126a0909882226608c9d913,
0x100e1346980baf6004e68bc5541063604c4f0101d204b53c05a3001e4d8039cc01553002a2d0174cc01dc901452c0262c00f4c8035c801351a046278474b40c09b0052723349782126a0909882226608d6991d58e461000a4,
0x1238b708f80070e4103383a17c00802896006109950816461f4670061962080484319a0e5960934de09931825736129c78498c40c62b01c54026d4a0458602501b0003940201a82a1a2538e485138e140e284f6ce0f9ae03b,
0x10989e0203a4096a780b46003c9b00739802aa600545a02e99803b92028a5804c5801e99006b90026a3408c4f08e9681813600a4e46692f0424d4121310444cc119cf0f56b47210709c4ec89a00148afc8aac8232b288d2d0,
0x15944696411957e4543590c27644c003873fc2ec061030ac4042a8ff0a83f429b540320e85f28d02313c2390709c800522bf22a001c39040ce2a0041cb0ea7243a1c70e671439102018404540ff17a3f45d9cd178aa820c6c,
0x14f01014f0164d80394c00a4cc01d4b0094c8035468118d8131d204b8c0079cc0158b405dc90148b003dc801389e11c330030da52d2d03026c0149c8cd0d242c9a82426608c9882225e084e787ab5a391000a45b847d6811c,
0x12661889786026a17c9885e8d8131d204b730055c901472004ce60083961e4e487838e1dce287627644d000a45b847d6811c5944696411939e1ead68e40004e08286708e020e58793921e0e387738a1d8820a839a2f155041,
0x1022e5c1bb8f068e2c3638905713c0e86800619c2383a0a4730041cb0f27243c1c70ee7143b13905a1b40213b226800522cf236b1c8c2c322cb04512bf22a1ac865ad1c873c3d5df29e001c31050801013c87c26c01555041,
0x108e024218d11083341c80065a9b533a654c4970690060960080189700a2599a8856542040026d4c433c0400608e030818562021547f8541fa14c8384e000d54820410209685913600ad500c9350c24cc2e9310b84bc2da8d,
0x14d499d32a624b89686905302ca7c824600e10bc6d39901c800522d0238001361cd26e1a41a85200401479009030cc855b230fc340498030cc01c090006589b9352654c49686904c00400c19805064cbc1d32405e328030cf,
0x11fa1a42900952e3f62c06f84e355c880d4ca14d360524ba06dc482b4c6095c78344d6239cb8374de099cd89f1a602ebd801400291641195a64756791b58e461608a200099d2d1cd26e1a41a84b096cb0260070240013726d,
0x126c0141b8680760649a8612661749885c51e09c9785b51a045cb83771e0d1c586c8a2121c482b89e0749c82d0da011aa84120a101ab0576c20816511a4002901c83827644d6791b58e461619165822895f915bbe53c00386,
0x100400c198050640240c32f074c9017b2305c01c090004ce9712d0cb0a60080183300a0c80481865e0e99202f6460b8650061a22986787b19a294e684b4cc01dc90368b60286980b00e0494c81a4ba06ebd8014b60401a000,
0x14d8039cc01506c0001a81a53002a2d0176c20801d84652c0262c00f6bc0f1000a458e461641190720e16511a5a0470001372083f4678670100182a80619e214668391a22a99a097658199970330009b533a651a432801854,
0x10761194b0098b003daf03c6b42dc018541a602ebd8014d8039cc0154cc01dc90144c8035c80135904656511a5a0471629174002901c8380004dc820fd19419c040060ac0714a0fc8ae126120d271c095310473981eebd801,
0x1144800520390704ec89ad0238b288d2c82321ac865df29eafc8a80070c3f42a81f3324d8cb9351a00186785532a18cc989019a201f8895652194020023360b13083f71a1b62a0285241101b00006a0694c00a8b405db0820,
0x104ea38340d301601c090360009b00726600e99006d7b00296c080350340ec2313600a4cc312980144bc302960124d42f9310bce600ac5a02ee480a45801ee40098660061a429361040d781e3560ae4e41686d008414202c1,
0x1b5a3900029751c9748183c0000d4148370880ec34b5f07ad682c3571660e41c00052ea49470ff05c0186887e19e1f4668a71960b8003231a4080030d1158334548cf106cd47a32f1e2cb4218080ac32c29a5d036e2435c50,
0x104034c05a5b0215ec00ad323a800521cf0f4b1c8c0390716b47210709cb148bac1144b408e2ca234b208c80070c4dc658670862460f89a3980201b0003961d41a8290761a4e487438e1cce28726be165ab8b539e1e81c838,
0x107cd701db57168400061030783fc172930511543699918ee301fa8f04efd8782600cb14435804004e200d80306697029a9e02c99803a960131800f392029160079050803f42a80702466c163280fecbc1d1930e20240c323,
0x10a071427b5c07673c3d0390716b472000532a51331010740cc4c26f04cff864b9b0946500fc6206265c62aa0136fcc76c3012898c129ca010e3c249cd1231580e41f134a5022836000724288350540ec349c70a071427b67,
0x17120ad2d8100760654681189e075aa84120a1014a81c8ae0d4340030ce10c368045a0471641194002908384e58e4615f9150d6431608a259446962917000e189b8cb06a0e8041cd1b072c494282000d00003708a724289c7,
0x153e0a94b82e6ce1687f00c206229b001a1fa154cd82c3261c5478278a2121498288aa1b8ca8637e23b00100200a0c99202f012061918201a602ebd80100e0499407f4c20fdc690d2020cd4c00a8b40d9c98074ce14d2e81b,
0x17120ae2781d0d000c338430da011aa84120a1007e8554b60408384e0720e1000a45944696991d58e461629175822895f9150d64300038626e32c1781f32e320cc8c67f83cdfa0ef4d80393200d7301c1c806f8c205a2c809,
0x158a45d6811c594469641190d643161916400290001371fe328360370100180d80c2062307f8586d21a9ad84406c0001a83a2020cd4c00a8b40d9c98074ce14c1d8195420c54a81c5260a12e81b51a046319118ae0d62a86e,
0x119a201ff89866e19df889565219402002006151378264c20fd3600e4cc01d3200d736129c686d730055c901472004c330030d2276310318a80a2290e35401a9490445203edb40b96b4161ac0b61a602ccd82caf60056991d,
0x1170408060ff0361b4021050803f42a8070240240c32304034c05d7b00296c080cb05eb5c8f2d323ab408e2ca234b208c86b218b3c8da0014841c272bf22a001c31372000dc1913432c07c670063323286888732a18cc9890,
0x1238b208c80020619c1b01b00c33c568d110e3344333b132cdc3380400400c2a27311e9bc1326c01c99803a6401ae7c5039b094e600ab92028e40098660061a44f4660c918818c5e1d2a904e2a00d4a7081b6c174da046364,
0x189e074340030ce06ce487438e1cce28726c2228368046aa104828404b60416511a400290e787a0720e2d68e457e4543590c000e189b90306c0c40003b20e0d414a9e02ca5804c6003d16007b5f0b2d9845839070800522d0,
0x18a21222781d00e048048186460806980baf6005b385a5a0471000a45904641c8385a64756791b58e461629175822895f915000d512d1371fe328348360340d9c98078b60293384b532068e6008068000e587507606546811,
0x1594469641190d64308384e57e4540038626e4000d80619e11c6888419a0e53600e658131cc0704c8036308167201bd4f82a8b20241a00052e0b81d8194de0993588e4c60954982851e09d4681173627dcb83771e0d22a86e,
0x18c007a2c00f6bc221b383e0720e1000a45a047164119000404338360180001d90206a0a54c00a52c0262d0178b003c330030d2069b00896be0f47f00c2060c41b8320da011aa84120a1007e8554b60406582f0720e1000a4,
0x154a1914a81c51a046339128ae0d62781d0d000c3380c0da011aa84120a1012d8106d8234e284f38e1408001b4002916511a39e1ead68e40720e16b91e58e4615f9150d64300038626e0d80480006a0a81d84653c0594b009,
0x111ad701d90003632c17809030c8c1019b05834c058070255ec00a5b0201b4022d723cb1c8c2d0238b288d2c82321ac86200148afc8a80070c4dc0000a8b40d94c83372601d3384b398020e58dc86a420e48510680001d819,
0x157e454003860ce0040f99526664c990cc00c66466197196344574031eacec4c80400433c238030a89cc47a6304a9b00726600e99006b9f140e3c24b9802ae480a3900261980186906b19832456038a904e29408a0d804b6c,
0x10d000c3380126e0009c82d0da0109d91359e46d63918586459608a20d6432ef94f4002915f915000e18038052661889786026a17c9885e730055c901472004c9c82d0da0109b80027644d6811c59446964119400292ef94f,
0x12720209a80425e000998030004d8050bb70c01c001fe012335c30070004e40402470c01c0013500808dc30070004cc0182270c01c00131002085c30070004bc0000526a1849985d2621709785b72e0ddc78347161b1c482b,
0x170c01c0480400032c018a15b847c36003000e940000baf6000000d3010136bd80000001c0294c0d800c9b00a0000240213f3fc026ef94f26c0280006c0060c1c300726c0280025a00228cff0090015ec0000527644c98801,
0x1008334008000002c5a0800000344020b0682000000cf0042bda0800000334008f64f202402001000d040000200e01404804006000000040021092d00164601c000030003009b00a74a0000027901208069808000c8c03882,
0x100c34c040cf00432c018d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (60128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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


def f0 (x : Fin 6 → Bool) : Bool := (17216961075332443872 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4007717600 : ℕ).testBit (tableIndex x)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨2, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨4, by omega⟩ false x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [f2_eq]; exact sub_lower)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f0 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f1_eq]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 10]] 11

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f0 6 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_75139__k6

theorem PEqualNP.Outside.V_meta_75139__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961075332443872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961075332443872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_75139__k6.upper, PEqualNP.Outside.V_meta_75139__k6.lower⟩
