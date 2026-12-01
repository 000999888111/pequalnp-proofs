import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97764__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
-- The gate-elimination block (stepGate to size_ge_add_one_of_restrict) is by flixen5, from step L-meta-70709 (pull request 74583 of this repository), reused under the repository licence, Apache 2.0.

def fn (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [2,5,6,8,10,13]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
def c_Kw_0 : List Nat := [
0x83c0760e8000000720e01b83606a0d019800000000000000640c4000000000c0178000000000000005c0b40002c0000ac1502905009c1300004a090118220420800001f0000780e81c03600000000034064000000300000b80002c000000000000540a0130240000881001e0380000d01802c0500901001c0300500800c01001,
0x8000de1b83686c0d61a8000690d0000338660ca000320630c41843000000017c2f05d0b80000005b00016800059000000000000b0000000570001582a8540a6000290510a013c0004e0001342600000012c00000094000000490001200000000000000047000118000000000002280008810c21000000104000000800fc1f03d,
0x8001322600009712c0004a8941262484880012023c4708d1180000008b0000004508911021c0000010c0000000010a0000000010820c000001040000000000000040800000200000000fe0003f0000000000007d0001f00007b000000000000001e8000000f21e0000000ee000000760ea1d039800000000390710e000000000,
0x8c800000063800000000000c6000314620c3000000000c2182000600bf0002f8000bd1782ec000000002e8000000002e45c0b716c2d4000b4000000598b21622c05780015c2b4560ab154000548a814e00000000000298000a51480000000014600000000144284000000000005009f0000000009e13a000000001380004d89a,
0x8f4000000798f21e23c0000001de3b8000ed000000000001d8000000000003ac000000003a8748000003a0000e7000000730e51c838c710e11c037c000001bc000000001ba3706d800000368000000003646c000000000000d71ac354000001a8000000d3000000000d21a20006800000033c670cd000000000cc196000650c9,
0x80025c4b49612b2540000012925049c93000000000000000000000012524848c91121240000000000000000011f23c4740011c2360008d000000000000000000008c91822e4588a9142264488891021e4388690c216000000000000008510921041c8310520840c811012003fc7f0fd0000007e0fb1f43e47c0000003dc7b0f5,
0x800000000000000000000000000000000000000000000000004e09b800000000000000000000000000000000000000000000000000000013626a00000000000000000000000000000000000000000000000000000004d0000000000000000000000000000000000000000000000000000000099932000000000000004c49812f,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0x8005b050875cbe272001691411d52f89c80059e500744be2720016513f1cd2f89c8005924f871cbe2720016193d1f377c9c0004064f07c5df2700009d93b1ef77c9c0000d64e876ddf2700025f1391c32e86fa5e1212f4710061dca40564bf1c75e87d0381e4b08655ac1f61a87b4b51c12cc724b71cb2e473cc11d2002ef938,
0x8d10d23389a91c266468989198b61fa2c07b2723f89b8fcaf43e96193d0d64e89d93b5944fd6493ebbe4e0005ad3ee510029310744bc9739019e1b0010691924d48e9332371483c9f801019c6e1fd1127ec441f710c4e47f2011fe4dc7e1ff1fb5e87d13b276b249f06b274b0c9eddf27080c9e2d8284002d6c682863b25f139,
0x87f3f8020fd9453ee510fc8878d050cff8fd26e3f1008ff2723fabd0fa2764ed6193d0d64e9679405944fd0193c0016b4a30052660d09892f25e4b9c50cb0d8008338d80d23389a91e8c62122c07c2723f89b8fcaf43e8fc8878d050cfb9442764ed6193d0d64e9691415924faef9380016b4fd945196e2c1906c0044b802867,
0x8b806a2be1406a84e1941d93252c0fdc80cf532111c98d30d84901c9475944fd0014abbe4e16493e0004e4e394b0107fc919fd2447ec909f92407dc8f93824a80c9e5df2716b4a30004005287adad28c000e79491e96b4a300020e52079dad28c0001c94700a4d41a93125e4cc9812f25ce286586c0041a46b0671a317840c5b,
0x8738421841d9325200e1c50cb542125cd8da0d84901c9475a45050014abbe4e16193d0004e4e594e00840c8810121a3fc858fd21441ca45ad28c0001d10438a534544210c00d0009c800e0dc5c1cb0d87143483b264a401c38a196a64223931a61b0921c72960e4a39cf292b289fa0029577c9c2c327a0009c9cc85253000837,
0x83928e41ca40000da4e4a90041fe0808181d2020707e81a6bc2b9ac0a75200e1c50cb52c0fdc80cf20a460e61500764c83612420e5210014abbe4e2d69465924f96193d0004e41a9510d672003c2929871ca59cb29c714a783b2641b0921cf292800a55df2700009c9cc2a053482914b5a5180003a38a53c008371820d454430,
0x8bc72e3514e08259e5010014a0000ddb206726e7362f95506e9783138b18f08055c520f4b0c9ea002940001bb580ce4dce6a912a854836124bbe4e10014a0004e4a98041fa0c08182f20209c7f8266de315b48c06c22dc1b00106a544829183985415384d5421254c844742379cd8da72634c1d9325944fd691415b050ad6946,
0xd7a4bc650c91972b22459380901000065003006268028961a24186790319a405fb8567e8148038971a63c0002644cf5e92f1932b0018cc85132e140c984e000668ca3ef2ae00c668121964999789d0100000288f1a241c679047dc13cca006006290cc85e32e174c985b1a63c0cd8f100099d3ad7a00c97a021560e09ac2342c,
0xbfa0b0fdc2b99800c65cac9932b06542e4042ac9ac38c2d176a7441c5f2aa97c31c21154a44aa266084e486826e090e686ba74096e806d80712e34c7819b1e35ec7e200294b60a12d2282b289f80006ed61b206726e990e695a00633c058cd24e32c93326122020000031420144b0d1210ffc2d3f40a801c4b8d31e00013226f,
0xb2f022cb0068ca0063449b0cf268334999cd2b434c7800712f5ec7e2740969982126507c4d8029310944d4209330764bc1cba01b6e48683911981980106919d1603ea96162d9415b5e03ed640d1392a64ec9dad8284b289fac927c1ac9d200294000360372083f4ad8031a20306692719e4a06592664c2440400000a27c0189a,
0x9392a6b60a12c327a000e20372083fce306739857c000031260144700924ecb4073260140012f0063289946695e0000144700924ec98050cc00632cae003134fdc2b99800c65cac9932b001c778d31e066c788004ce9bebd25e328338682642ba000028950124999600d0000193219200432cae0000122980189900a2559e018,
0x81164e0246500319a5793584672e3522f0835382ee1606f39401ce486684e2c94b87d8b2331c803e4c85746893719e4d5370481a63c0cd8f132a172021564be0ddc58c78a41e9480a96b006c038efaf63f13a04b4cc1089b005262129d00db25e1009984773435c9a84172434167940400528e79495924f96513f2764ed69141,
0x86919a4d41e1310744e4a993b276b0c9e86b274b249f00026ce44b100526611c9784073435dc90d02620e89a83c27254c9d93b5a45056513f0004d9c88672c2008348cd0ce35c368d37200f9cd84872410c3593a5924f9691415944fc002674ca9b89b96000c65c2d1990b0ff8513fb13e64c8000400000c4c809122cdc0b32f,
0x9681e15ecb28001a659c77d7b2ca000039661f84d8b2000af65940293508a4c419b971aae2c6406800419cb186d19e4cc1d92f072e44b11392a64ec9dacf280b0c9e86b274b249f00026c590029310944d420ba01b6e486812f0724cc1db912c44e4a993b276b60a12ca27e0009b0672c60149983425e0c9c50cb0d800833961,
0x86d1a6e4821b9007d6b4a32002944d8b22c927cb289f86b274b60a10004ce994e696c00840c961012563f49483a0020d4b503716441ca403928e0014ca9684e710e51c81fc410b58042060a0808211fa07db00b46be2c083948000a654b4271fc4101a96a0020d46183b254dbc1883928e001539c606c3fcb48f1af65940019b,
0x8723961b21b0c48602fe140b539e52400299542a9ce61c406a5b8020fd06040c1790104e41496b6f18cda46136117241ca4000532a85539cc1fc0ecb68b9074461b002a2085ac7f96906e2c8e487238e1d8e586c38a1a6130688601d61b0788501b9371605302022d0d14e812dd00db54c22a340dc52e1f62c8cc0cc008348cd,
0x88a5402154c0808b2332340dc8c43622d0d10cc008348cd7200f8368d372410c1c947b5a5190014a5924f96c1425a45056513f0d64e89b16400099d3297000e72c899c7222408021c90cc414121010423f40fc27164d7c588360020d4b71c529e0ecb69cf2936b4a31072900e4a38004caa6550aa752c7307f16f00e71c3b1c9,
0xaa73983fcb98020d2338338d18b01f62d88052c2cd4c8b96be081b00260d64e96493e5944fd0014a0001b07f83b2e4324340028a41e83395f5202a41b00138e431ac01b38a42d6193d0d64e90014a07251ed69460001b0e60ff0684101d1712be0d8009c72180d46183b166414121c5216dbc18b5f0403f8b79cd2d8a5c3eaa6,
0x92864e02c670031965d4cb85a326164039661a659c002641a097c020cc7fe5dc000031460244933d032c98050072cc0013aa5f008334bb08b0045719380900e598002644be6486597500e72c8b9c922c71c8a9c522873ca4dad28c000e61052e801ce59173924588217138e4301d97206a30ce290b6de0c4e7949b5a5180006c,
0x9cc2f60041a8be06e2c41d8ad6d20b9af0216b20701c947000a414b2a12025e803195204330019990b065c2a1930a40244c0cf01e32c06bfb13efd44b32d12a66cb457b2ca34cb38004c8341350052f200c6581819e04d9e8a665e27404000006285ff97719a5d9329701a659c0396600099c6826f4ea97c0217800000c45809,
0x89a4de2819b81720e5210014a5944fd6914159e5016493e5864f43593a26c5900006c19efd1fb0032fa0108182d1fe06db28ba6b22a47e95b06c0048291820e5201c947b5a5180006c520a70801cd0680e8be11339401c1d8ad392448e391138a441ac81d2040107e9341fe4d482974b5a518e794920e522bd96500033d48100,
0x905012244ca90432640d9701365803d9380b0da32dc583600e598cd968af65956193d26c5900025e19e5f80210504640c960fd252d78598ff2540e8be1c50c872c3983516a71c354270cf0c43a4290da730bd9012f4a60402a010aa7441a970faa443d45a1a51886cc5f1ad164674531921a0010671aee4c2139b0909944a267,
0xb5e166994bfa970fb1646729d10717c6b107290800a52cf280b249f0000d81a48003b30200c6580d19a0299689564e2386797e4ca5fc368cb7160d8699675864f49b16400097868005300008338d00d2335c98427200f9339700d64e96513f5924f89b1640001b13297f2e09904aa66136010000032fafdc2bbf50aa66003197,
0x80caf6594cd9680009786898502accc4f0d02f20013226a00a610452a71891a06ec370eee8425a00294b60a11362c8000349cd06a9d0c197c39801c1a8b439644ce491238e445b08285221ea298c953a20e2f8d638a53c1d98139e526d6946400529679405864f40006c0d2a64801033040107e82b20a08c818221fe5c9b20bd,
0x869076620be1cc00e404109c90cc71c2f9cb0ded7c58c271650845542d1760d8009c529ea443d453192a5c3ec5919ca7441c5f1ac73ca483928e800a52cf280b249f2c327a000360690680e8c380106a2d01b95b6c20947e0042066081d98107251c839480001b0349002083f94c9862126600300912265c8419520e64c83327,
0x95d4cc1b6140b55306253a18319e5f8689854be0ddc58c86c009d37048734366318855425e94b87d8b23394887a8a632403966af65949b1645a45050014a5864f56493e00099034835202734c50424ce1b9c90d28522da2d88026c5916513f4005280006906ad84e6a983120b0801816c82f54e8838be3590014a59e5000006c,
0x8d98c6214e490f5425e8e390e5221ea298c952e1f62c8ce19e5f8689854be0ddc58c800a6113584672e354e294f00e59869967af65949b1645944fd0014a39e52569141b5a519679405864f56493e0009903483a06a404c609965e0440100019400c0489119a0286797e1a2614039661a659c0025e00899d9318b0b9010ab194,
0x8cc00632c04b2631633cbf0d130a97c1bb8b190014c226b08ce5c6a9c529e404c603430e0ecc42652fe73ca4dad28c41ca4200294b48a0d7b2cab60a11362c801cb30d32ceb3ca02c327a000360694ce6344eb2e024020000cc00600c468cb012c98c5bee09e650aea66084e486945b100a645ac290d8728039cd3149b82439a,
0xb9308401cb30d32ce4d8b22d2282800a52d828473ca4dad28cb289f86b274b0c9e8004cc3412f18f00000c51809130cf40cb2d01c01cb30000089913a8cd31c01ce59133921c88100438e1da180bf1fe5ce1b0c45402155308a8c43647e93320a5d2340dd736120e698374212d3795d4ea28cca9020040000489867a0659680e,
0xaca27e001330d032214cca1577e8251f708c3365a00025f4ca00cc80000062800489166e0599380919400c6698e4dc121cd0d98c6215508bf4e812e18872740374e40078d2228e390c54e5cc7f18620a0a4e686d3961b1b00b48502d48098c5302001a18738a53e2d0d2076620340024ca5fc368cb00a6006797e7160d8338d0,
0x93f7246500006d32a10c9b1644cc648003923285c133192000994c99093300180489c32e420ca907326419978141a0646bd9653365a00026632404c670031960606681267a2959789b008000019904ea1313203d0124c5d08de72033c360020d2321c50374bc63c338d07261086996700e5989b1645b05096493e0d64e96193d,
0x9a10964d8b23a03360013a1a010a800a54623340015019f0904d8b239a3320013719e100800a545a3300014c19d1b8b60a106632e0023419c1b6b60a106632e001d019b1b0b48a086632e0023119a1aeb48a086632e001cd1991a2b289f86632e0022d1980041b4ca86b2741a4cb0000cc65cc6a663241b4ca8000d265869aca,
0xa00294198cbacf2804d8b2265326998c90d13449b8cf27434034cb3ac327a0012f83a348460820043985b87f8312020b81d8b92060a07e82538a1a5b70c36d02f9b00b48502d6d694620e5215019f54c6854c19d0000d4d19093300180489832e420ca90732641996810af6594cd9684ca64c000d13442290014a8d0670002a6,
0x99253067436995400529679400cc65c9b1644ca64d6193d4e86813719e1a26880025f34a43ce40072000107e9332060b4e385f20a0787f81b39a1c4e586f6ca2ea108aa6b22a6168bb06c004e294f5221ea298c77140dc6600319e03c6580d65a2554e8838be351cb0464d461002178b5a518e794920e522bd96507251c1a9a3,
0x2172021a832869c001a92ac998c92743415ecb28072cc97cd28008086a0aea6632433cd357b2ca344d126e33c994c9a5f34a000ca1a72fc97cd280019e6980210505440c0e9010583f415b61172d60568ff2e4d905e83a348a7441c5f1a8e58232910f49a8c245318e010bc38a06e41ca4266]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (61120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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

def f0 (x : Fin 7 → Bool) : Bool := (340282366841710220355285411732473774080 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446462233660358656 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (4277861376 : ℕ).testBit (tableIndex x)

theorem eq1 : (fun x : Fin 6 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem eq2 : (fun x : Fin 5 → Bool => f1 (insertBit ⟨1, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem eq3 : (fun x : Fin 4 → Bool => f2 (insertBit ⟨1, by omega⟩ false x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower2 : ∀ t : ℕ, HasCircuitSize 5 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq3]; exact sub_lower)
  exact h

theorem lower1 : ∀ t : ℕ, HasCircuitSize 6 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq2]; exact lower2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (32 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq1]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97764__k7

theorem PEqualNP.Outside.V_meta_97764__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710220355285411732473774080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710220355285411732473774080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97764__k7.upper, PEqualNP.Outside.V_meta_97764__k7.lower⟩
