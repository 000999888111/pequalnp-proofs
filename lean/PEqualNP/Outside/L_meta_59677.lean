import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59677

namespace CofactorCertificate
namespace Core
private def chunkGroup0 : List Nat := [0x3ffffbffff8000, 0x7ffff7ffe0000000, 0x1ffffbffff00000, 0x1ffffbfff0000, 0x14d9989b33036, 0x66286ccc4d9986cc, 0xc6b44d998b0d998c, 0xd998954366626ccc, 0x36662426ccc36660, 1]
private def chunkGroup1 : List Nat := [0x3ffff8000, 0x7ffff0000ffffeff, 0xfdffffbffff00000, 0x1ffffbfff0000, 0x457988af3115, 0xe6282bcc457982bc, 0xc21145798b05798c, 0x5798d5415e622bcc, 0x15e62d22bcc15e60, 0]
private def chunkGroup2 : List Nat := [0x3ffffbffffbfff, 0xffffe00, 0x1ffffbffff7fffe, 0xfffc000000000000, 0x14e5e01cbc139, 0x782a72f00e5e072f, 0x4b54e5e0b4e5e08, 0xe5e04153978072f0, 0x39782d872f039780, 2]
private def chunkGroup3 : List Nat := [31, 0xff80000000000000, 0xffffe00, 0x1ffffbffff7fffe, 0xfffc000000000000, 0x105e020bc141, 0x782a82f0105e082f, 0x1105e09505e01, 0x5e04154178082f0, 0x41782d882f041780]
private def chunkGroup4 : List Nat := [31, 0xff80000000000000, 0x7ffff0000ffffeff, 0xfc00000000000000, 0, 0x11600a2c0145, 0x80008b00116008b0, 0x201116000116001, 0x1600d40458008b00, 0x45800908b0045800]
private def chunkGroup5 : List Nat := [0x3ffffbffffbfff, 0x7ffff0000ffffeff, 0xfc00000000000000, 0, 0x14f6009ec013d, 0x80007b000f6007b0, 0x6b54f60020f6008, 0xf600d403d8007b00, 0x3d800907b003d800, 2]
private def chunkGroup6 : List Nat := [31, 0xff800003ffff8000, 0, 0x1ffffbffff00000, 0x1ffffbfff0000, 0x541982833050, 0x6628a0cc54198a0c, 0xc01054198b14198d, 0x419801450662a0cc, 0x5066242a0cc50660]
private def chunkGroup7 : List Nat := [31, 0xffbffff800000000, 0x7ffff7ffe0000000, 0, 0, 0x119800b300066, 0xcc0019800cc0, 0x6a4198000198001, 0x980094066000cc00, 0x6600000cc0066000]
private def chunkGroup8 : List Nat := [0x7ffff0000ffffeff, 0xfc00000000000000, 0, 0x160082c0105, 0x80000b00016000b0, 0x201016000016000, 0x1600d40058000b00, 0x5800900b0005800, 0]
private def chunkGroup9 : List Nat := [31, 0xffbffffbffffbfff, 0, 0, 0, 0x15e0003c00078, 0xf0001e000f00, 0x4b45e00021e0009, 0xe00000078000f000, 0x7800000f00078000]
private def chunkGroup10 : List Nat := [0x1ffff800007fffe, 0x1ffff80007ffe, 91268229120, 0x552200aa4015400a, 0xa000001548401544, 0x1540110055200aa, 0x5520a00aa00550, 0]
private def chunkGroup11 : List Nat := [0xfff55fffebfffdff, 0xfed6800000000000, 0x1aaaffff5fff]
def pack64 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => Nat.lor (Nat.shiftLeft a 64) b) 0
def packMore (seed : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a b => Nat.lor (Nat.shiftLeft a 64) b) seed
def terraCert0 := (pack64 [0x2108000084200, 0x21080000800008, 0x4200002000020000, 0x108400004000040, 0x200000008000])
def terraCert1 := (pack64 [0x42008401004010, 0x401000200040100, 0x4000800008000080, 0x2008001000010000, 0x80000002000000])
def terraCert2 := (pack64 [0x42100420080010, 0x8020004000042008, 0x10000100000084, 0x100020000200000, 0x1000000040000000])
def terraCert3 := (pack64 [31, 0xff80000000000000, 0, 0, 0, 0x100002000040, 0x800010000800, 0x100000100001, 0x400008000, 0x4000000800040000])
def terraCert4 := (pack64 [0x3ffff800000000, 0x7ffff7ffe0000000, 0x1ffff800007fffe, 0x1ffff80007ffe, 0x109954932a826, 0x55224caa499544ca, 0xa6a4099548499544, 0x9954951265524caa, 0x265520a4caa26550, 1, 0x1415204111881228, 0x2634424504848148, 0xa094b452120252d1, 0x48a092a252282450, 0x48a0a000017fff80, 0x44000080001ff, 0xfed7000001080001, 0xbfffdb4cffff9fff, 0xffffe43400010000, 0x9bf3ea3c8dd2d401])
def terraCert5 := (pack64 (chunkGroup0 ++ [0x2265312653566244, 0xc6528c4898884689, 0x13152ce2a59c4422, 0x8913131ae244c489, 0x89132800017fff80, 0x500000bfffc00, 0xdc880001600001, 0x80001cd2ffffbfff, 0xcffff585fffe0001, 0xc904a3d21834f770]))
def terraCert6 := (pack64 (chunkGroup1 ++ [0xa8d0aa8d4b34d151, 0xa55a5a2a346b2e45, 0x468d65d1acba2506, 0x45468b53d151a2a3, 0x454688000100002f, 0xfff500000bfffc00, 0xc633fffd600001, 0x80001ca800005fff, 0xe0000b3bfffd0000, 0xaeeb8c669d079a0c]))
def terraCert7 := (pack64 (chunkGroup6 ++ [4, 0x10a8120ac1d4a821, 0x502095042a040aa0, 0x8544a56894ad0204, 0xa085429368215042, 0xa08533fffd7fffaf, 0xfffa5ffff7fff9ff, 0xfe06080001600001, 0x8000022800005fff, 0xe0000585fffe0001, 0x29491fd7b31e0b63]))
def terraCert8 := (pack64 [0x3ffff800000000, 0x7ffff7ffeffffe00, 0x1ffffbffff7fffe, 0xfffc000000000000, 0x109de093bc127, 0x782a4ef009de04ef, 0x6a509de0949de00, 0x9de0d55277804ef0, 0x27782d84ef027780, 1, 0x46c5536c149ac28d, 0x86971851b0d2ef0a, 0x36163dc2c7b858f7, 0xa36142b828d851b, 0xa362000017fffa0, 0x55fffe0000000, 0xe6a000016bfffc, 0x32d5fffe5fff, 0xeffff5b000000001, 0x25369a7f4e2548d2])
def terraCert9 := (pack64 [31, 0xff80000000000000, 0, 0x1ffff800007fffe, 0x1ffff80007ffe, 0x10154202a840, 0x552280aa5015480a, 0xa000101548501545, 0x1540114055280aa, 0x405520a80aa40550, 4, 0x258012580065804, 0xb0024b0096004560, 0x12c42cd8011310b3, 0x6012c21ad804b009, 0x6012abfffd7fffaf, 0xfff99ffff3ffffff, 0xfc00800001080001, 0xbfffc0a200004000, 0xffff4340000ffff, 0xfc38664228bbe7f4])
def terraCert10 := (pack64 (chunkGroup3 ++ [4, 0x350834508319086a, 0x1065210d424eb321, 0xa845b648b6c916d9, 0x21a843a4086a10d4, 0x21a82bfffd7fffcf, 0xfffabfffcbfffdff, 0xfe102000016bfffc, 0x182affff0000, 0x5b000000000, 0x857b1684e90e5cc5]))
def terraCert11 := (pack64 (chunkGroup4 ++ [4, 0x78387883876038f0, 0x74f9c71e0e5f23e3, 0xc1c7c078f80f1f01, 0xe3c1c7c078f071e0, 0xe3c1abfffe7fffdf, 0xffe55fffebfffdff, 0xfec02bfffc000000, 0x1a8000000000, 0x5b5ffff0000, 0x41555a58d5e76e87]))
def terraCert12 := (pack64 [0x3ffff800000000, 0xffffe7ffeffffeff, 0xfc00000000000000, 0, 0x10ae0115c012b, 0x800057000ae00570, 0x8a50ae0000ae000, 0xae016802b8005700, 0x2b8009057002b800, 1, 0x89f5979f18e1f313, 0xeb2bbe627ce35fcc, 0x4f9847f308fe611f, 0xcc4f9847f313e627, 0xcc4fa000027fffaf, 0xfff0000000000000, 0x196abfffc000000, 0x352affff5fff, 0xeffff5b5ffff0000, 0xe110de533afe5a94])
def terraCert13 := (pack64 [0x3ffff8000, 0xffffe00, 0x3ffff7fffe7fffe, 0xfffdffffbfff0000, 0x4477808ef111, 0xde5223bc4477823b, 0xc01144779444778c, 0x477842911de223bc, 0x11de51a23bc11de0, 0, 0x65a0665a46eda0cb, 0x40c5b419685abd83, 0x2d0b5ba16b741cdd, 0x832d073760cb4196, 0x832d080000000020, 0xa5fffebfffc00, 0x16280002cbfffd, 0x80001a52ffff5fff, 0xe0000b35fffe0000, 0xf3114892b02e884a])
def terraCert14 := (pack64 (chunkGroup2 ++ [0x53065430651704a6, 0x8a32094c1567312, 0x9826ae44d5c89ab9, 0x1298249c04a6094c, 0x12982bfffc000020, 0x55fffe0000000, 0xe6cbfffed7fff9, 0xbfffd82affff0000, 0x5b000000001, 0x16614d2960d759f1]))
def terraCert15 := (pack64 (chunkGroup5 ++ [0x96369863695e352c, 0x6d37c6a58d66e3d4, 0xb1a8b875170ea2e1, 0xd4b1a8b8752c6a58, 0xd4b1abfffd00002f, 0xfff0000000000000, 0x196d7fff96bfffd, 0xbfffda8000000000, 0x5b5ffff0000, 0xd23b90fd4db06bb3]))
def terraCert16 := (pack64 [0x3ffffbffffbfff, 0, 0x1ffff800007fffe, 0x1ffff80007ffe, 0x14e1541c2a838, 0x552270aa4e15470a, 0xa4b44e154a4e154c, 0xe1540113855270aa, 0x385520a70aa38550, 2, 0x2056210562045440, 0xa8404a8815080551, 0x2a524d420129493, 0x5102a312d440a881, 0x5102abfffc000000, 0x44000080001ff, 0xfed72bfffe73ffff, 0x7fff80a200004000, 0xffff43400010000, 0x8d1e9ce6a084e520])
def terraCert17 := (pack64 [0x3fffffffff3fff, 0, 0x1ffffbffff00000, 0x1ffffbfff0000, 0x1921982433048, 0x662890cc5219890c, 0xc4c492198d121995, 0x21980144866290cc, 0x486624290cc48660, 2, 0x2ea631eaa3d2a45d, 0x485e948ba90bca91, 0x75259d64b3ac85e4, 0x9175238b645d48ba, 0x917533fffc000000, 0x500000bfffc00, 0xdcb3fffecbffff, 0x3fffc22800005fff, 0xe0000585fffe0001, 0xba2f567c2ae7088f])
def terraCert18 := (pack64 [0x3ffff8000, 0, 0x3ffff3ffff7fffe, 0x3ffff3fff7ffe, 0x442ec085d810, 0xbb4a2176842ec217, 0x6010442ed3442ed0, 0x42ec02510bb42176, 0x10bb44c217610bb0, 0, 0x32f0332f43daf065, 0xe062de0cbc0c4fc1, 0x9789d230b5be16b7, 0xc19785ae3065e0cb, 0xc197880000000000, 0x9400013fffdff, 0xfe06880002680003, 0x3fffc2ca00009fff, 0xeffff9b9ffff0000, 0x69ce984fefdc1379])
def terraCert19 := (pack64 [0x7ffff0000ffffeff, 0xfdffff800007fffe, 0x1ffff80007ffe, 0x175482ea905, 0xd5220baa417540ba, 0xa201017548417544, 0x1754d5105d520baa, 0x5d529a0baa05d50, 0, 0x9a8099a809668135, 0x53c1026a0676904, 0xd40ced41192033b5, 0x4d40adb4135026a, 0x4d400000100002f, 0xfff44000080001ff, 0xfec0abfffd080001, 0xbfffdb2200004000, 0xffff9e9ffffffff, 0x81dad2d112a5769d])
def terraCert20 := (pack64 (chunkGroup7 ++ [4, 0xf1ccff1c8f81c9e3, 0x95f1f93c727c3c27, 0x8e4f8789f0f13e1e, 0x278e4f8789e393c7, 0x278e4bfffeffff2f] ++ chunkGroup11 ++ [0xeffff00000000001, 0x5b6e71c45114cbeb]))
def terraCert21 := (pack64 [0x3ffff8000, 0, 0x1ffffbffff00000, 0x1ffffbfff0000, 0x441980833010, 0x662820cc4419820c, 0xc01044198b04198c, 0x41980141066220cc, 0x106624220cc10660, 0, 0x20a0220a42d4a041, 0x4040940828080a81, 0x5052560a4ac0404, 0x8105031360414082, 0x8105080000000000, 0x500000bfffc00, 0x6080001600001, 0x8000022800005fff, 0xe0000585fffe0000, 0xcb6fa8f2bd1f1b74])
def terraCert22 := (pack64 [0x7ffff0001ffffcff, 0xfdffffbffff7fffe, 0xfffc000000000000, 0x1be0837c206, 0xf82a0df001be00df, 0x20201be0941be00, 0x1be115506f800df0, 0x6f83680df006f80, 0, 0xcd30ccd30c79319a, 0x659ee6334cb5d6c6, 0x698e76b1ced639da, 0xc6698c64719a6334, 0xc66980000100004f, 0xfff55fffe0000000, 0xd04bfffd6bfffc, 0x32aaffff0000, 0xb65ffff0000, 0xb1d8313d2f7eb6e])
def terraCert23 := (pack64 [0xffffe00, 0x3ffff3ffffffffc, 0xfffdffff80007ffe, 0x73400e6901, 0xcd4c039a40734039, 0xa001007351807344, 0x73442601cd2039a, 0x1cd4e2039a01cd0, 0, 0x57505575051f50ae, 0xa0a76a15d456f842, 0xba8ae310d7da2b8c, 0x42ba86bed0aea15d, 0x42ba800000000020, 0x99fffe80001ff, 0xfe10a0000273fffd, 0xbfffd8ccffff4000, 0xffff9e40000ffff, 0xc6008efd25cc64db])
def terraCert24 := (pack64 [0x7ffff0000, 0, 0x3ffff7fffe00000, 0x3ffff7ffe0000, 0x883301066020, 0xcc50419888330419, 0x8020883316083318, 0x833002820cc44198, 0x20cc484419820cc0, 0, 0x4140441485a94082, 0x8081281050101502, 0xa0a4ac149580809, 0x20a0626c0828105, 0x20a100000000000, 0xa000017fff800, 0xc100002c00003, 0x4500000bfff, 0xc0000b0bfffc0001, 0x96df51e57a3e36e8])
def terraCert25 := (pack64 (chunkGroup8 ++ [0x8830888308603110, 0x6519c6220c6323c4, 0x41884071080e2101, 0xc441884071106220, 0xc44180000100002f, 0xfff0000000000000, 0xc02bfffc000000, 0x1a8000000000, 0x5b5fffeffff, 0xe37be373dfe87e98]))
def terraCert26 := (pack64 [0xffffe0001ffffdff, 0xf800000000000000, 0, 0x2c01058020b, 0x160002c00160, 0x40202c00002c000, 0x2c01a800b0001600, 0xb0012016000b000, 1, 0x1061110610c06220, 0xca338c4418c64788, 0x831080e2101c4203, 0x88831080e220c441, 0x888300000200005f, 0xffe0000000000000, 0x18057fff8000000, 0x350000000000, 0xb6bfffdffff, 0xc6f7c6e7bfd0fd30])
def terraCert27 := (pack64 [0x3ffff00000ffffc, 0x3ffff0000fffc, 0x2a80055000, 0xaa440154802a8015, 0x4000002a90802a88, 0x2a802200aa40154, 0xaa414015400aa0, 0, 0x24a0224a020ca049, 0x4044940928088a81, 0x250959a022242566, 0x81250535a0494092, 0x8125000000000000, 0x88000100003ff, 0xfc01000002100003, 0x7fff814400008000, 0x1fffe8680001ffff, 0x3cbddeba6579f00a])
def terraCert28 := (pack64 (chunkGroup10 ++ [0x1250112501065024, 0xa0224a0494044540, 0x9284acd0111212b3, 0x4092829ad024a049, 0x4092800000000000, 0x44000080001ff, 0xfe00800001080001, 0xbfffc0a200004000, 0xffff4340000ffff, 0x9e5eef5d32bcf805]))
def terraCert29 := (pack64 [536869888, 0x3ffff7fffeffffd, 0xfff8000000000000, 0xbc00178202, 0xf05405e000bc005e, 0x200bc1280bc00, 0xbc082a02f0005e0, 0x2f05b005e002f00, 0, 0x8a0088a008320114, 0x10a402280a56604, 0x500c6c818d9031b2, 0x450084801140228, 0x450000000000040, 0xabfffc0000000, 0x20400002d7fff8, 0x3055fffe0000, 0xb6000000000, 0x4f433f3fe61ed9ac])
def terraCert30 := (pack64 [0x7ffff3ffffbfff, 0x7ffff7ffe0000000, 0, 0, 0x257800af0005e, 0xbc0017800bc0, 0xb58578002178009, 0x78009405e000bc00, 0x5e00000bc005e000, 3, 0xfcb1efc717fc61f, 0x8e2ff8c3f183fc18, 0x7e307f860ff0c1fe, 0x187e307f861f8c3f, 0x187e4bfffd7fff80, 0, 0x1ad2bfffd6bfffd, 0xbfffdaaaffff5fff, 0xeffff00000000001, 0xec54a868c8ddc917])
def terraCert31 := (pack64 [0xffffe00, 0x1ffffbffff7fffe, 0xfffc000000000000, 0x5e000bc101, 0x782a02f0005e002f, 0x1005e09405e00, 0x5e04150178002f0, 0x1782d802f001780, 0, 0x450044500419008a, 0x8520114052b302, 0x28063640c6c818d9, 0x2280424008a0114, 0x228000000000020, 0x55fffe0000000, 0x102000016bfffc, 0x182affff0000, 0x5b000000000, 0x27a19f9ff30f6cd6])
def terraCert32 := (pack64 [0x7ffff000000000, 0xffffefffc0000000, 0, 0, 0x213001260004c, 0x980013000980, 0xd48130000130001, 0x30012804c0009800, 0x4c0000098004c000, 2, 0x38a1e3821038407, 0xc23f080e1007810, 0x1c200f0401e0803c, 0x101c200f0407080e, 0x101c400002ffff00, 0, 0x1ad000000000000, 0x3555fffebfff, 0xdfffe00000000001, 0xfb29f5beb62bb7f8])
def terraCert33 := (pack64 (chunkGroup9 ++ [5, 0xfe0dffe0dffe0bfc, 0x17fe017f82ffc02f, 0xf05ff80bff017fe0, 0x2ff05ff80bfc17f8, 0x2ff057fff97fffaf, 0xfff55fffebfffdff, 0xfed6abfffd6bfffd, 0xbfffc00000000000, 1, 0x4c99246e63c6dd0a]))
def terraCert34 := (pack64 [0x3ffff800000000, 0x7ffff7ffe0000000, 0, 0, 0x1098009300026, 0x4c00098004c0, 0x6a4098000098000, 0x9800940260004c00, 0x26000004c0026000, 1, 0x1c50f1c1081c203, 0x8611f84070803c08, 0xe10078200f0401e, 0x80e100782038407, 0x80e2000017fff80, 0, 0xd6800000000000, 0x1aaaffff5fff, 0xeffff00000000000, 0xfd94fadf5b15dbfc])
def terraCert35 := (pack64 [0x7ffff7ffff7ffe, 0, 0, 0, 0x29c0003800070, 0xe0001c000e00, 0x9689c00041c0011, 0xc00000070000e000, 0x7000000e00070000, 4, 0x1c0c1fc0c1fc0838, 0x103c010702078020, 0xe040f0081e0103c0, 0x20e040f008381070, 0x20e057fff8000000, 0, 0x1ad57fffad7fffb, 0x7fff800000000000, 1, 0xdd7f5b12db8fda36])
def terraCert36 := (pack64 [63, 0xff00000000000000, 0, 0, 0, 0x200004000080, 0x1000020001000, 0x200000200002, 0x800010000, 0x8000001000080000, 7, 0xe00fe000fe000fc0, 0x1fc001f803f8003f, 0x7f000fe001fc00, 0x3f007f000fc01f80, 0x3f0057fffaffff5f, 0xffeabfffd7fffbff, 0xfc00000000000000, 0, 0, 0xbbb2edc9ebfddfde])
def terraCert37 := (pack64 [0x3ffffbffffbfff, 0, 0, 0, 0x14e0001c00038, 0x70000e000700, 0x4b44e00020e0008, 0xe000000380007000, 0x3800000700038000, 2, 0xe060fe060fe041c, 0x81e00838103c010, 0x702078040f0081e0, 0x10702078041c0838, 0x10702bfffc000000, 0, 0xd6abfffd6bfffd, 0xbfffc00000000000, 0, 0xeebfad896dc7ed1b])
def terraCert38 := (pack64 [0x5695a52929ca53a, 0x4a929525294eb29c, 0xa5595255952549d2, 0x5394a929469194a5, 0x38ce339ca328c630])
def terraCert39 := (pack64 [0x5675a52739ca739, 0xce929ce729ce939c, 0xa749d2749d2749ce, 0x7394e7394a7294e5, 0x294e539c65294630])
def terraCert40 := (packMore terraCert3 [3, 0xf007f0007f0007e0, 0xfe000fc01fc001f, 0x803f8007f000fe00, 0x1f803f8007e00fc0, 0x1f802bfffd7fffaf, 0xfff55fffebfffdff, 0xfe00000000000000, 0, 0, 0x5dd976e4f5feefef])
def terraCert41 := (pack64 [3, 0xfff7ffff7ffff7ff, 0xeffffefffdffffdf, 0xffbffff7fffeffff, 0xdfffbffff7ffefff, 0xdfffabfffd7fffaf, 0xfff55fffebfffdff, 0xfed6abfffd6bfffd, 0xbfffdaaaffff5fff, 0xeffff5b5fffeffff])
def terraCert42 := (pack64 [0x56959d2519c6349, 0xcab294e5095292a4, 0xa5494a559ce73a4e, 0x5494a72846928ce3, 0x394a529ca5194230])
def terraCert43 := (pack64 [0x5675a4e52946539, 0xce929ca5194e939c, 0xa7394e549d2739ce, 0x7394e528c67294e3, 0x294e529c65294230])
def terraCert44 := (pack64 [0x5694a56539ce549, 0x4e9394e919d2739c, 0xe54a4e74a4e74a4a, 0x739ca748ca738ce5, 0x29ca539c67194630])
def terraCert45 := (pack64 [0x52949d2719ca339, 0xc6928d25194e919c, 0xa3594e5594e549ce, 0x33946928c6918ca5, 0x38ca339ca318c630])
def terraCert46 := (pack64 [0x56959d672a4a549, 0xcab2952719d292a4, 0xa559ce759ce74a4e, 0x5494a938ca928ce5, 0x394a539ca5194630])
def terraCert47 := (pack64 [0x5a95a5a739ca559, 0xce9295291956939c, 0xa55a4e55a4e54ace, 0x7394a948c6938ca5, 0x39ca339ca718c630])
def terraCert48 := (pack64 [0x5694a523294a349, 0x4e9394a70952739c, 0xe539ca54a4e73a4a, 0x739ca53846738ce3, 0x29ca529c67194230])
def terraCert49 := (pack64 [0x5a95ad25394a549, 0xd2939ca71952949c, 0xe739ce54a5273a4e, 0x939ce538c67394e3, 0x29ce529c67294230])
def terraCert50 := (pack64 [0x5696a5272aca739, 0xcad29d251a4e92ac, 0xa7594e9594e949ce, 0x5594e928ce918d25, 0x38ca739ca319c630])
def terraCert51 := (pack64 [0x52749d2529ca539, 0x4a9294e719ce729c, 0xa549ce749ce749ca, 0x5394a738ca728ce5, 0x294a539c65194630])
def terraCert52 := (pack64 [0x42108421084010, 0x8421004200042108, 0x4010800108000084, 0x2108021000210000, 0x1080000042000000])
def terraCert53 := (pack64 [0x42108420084210, 0x8021084000842008, 0x4210002100020084, 0x108420004200040, 0x1000200040008000])
def terraCert54 := (pack64 [0x42108401084010, 0x421000200040108, 0x4000800008000080, 0x2108001000010000, 0x80000002000000])
def terraCert55 := (pack64 [0x42108401084210, 0x421080200840108, 0x4200802008020080, 0x2108401004010040, 0x80200002008000])
def terraCert56 := (pack64 [0x40108021000200, 0x8400080010002100, 0x200040000400004, 0x2000400080000800, 0x4000000100000])
def terraCert57 := (pack64 [0x2008000004000, 0x1000000000000, 0x4000000000000000, 0x8000000000000, 0])
def terraCert58 := (pack64 [0x421084200, 0x4210800000, 0x10842000001000, 0x21084000002, 0x10000000400])
def terraCert59 := (pack64 [0x108000000200, 0x80000000000, 0x200000000000000, 0x400000000000, 0])
def terraCert60 := (pack64 [0x40008001000000, 0x400000000000100, 0, 0x2000000000000000, 0])
def terraCert61 := (pack64 [0x42100400080010, 0x20000000040008, 128, 0x100000000000000, 0])
def terraCert62 := (pack64 [0x420080000, 0x4000000000, 0x10000000000000, 0x20000000000, 0])
def terraCert63 := (pack64 [0x2100000080000, 0x20000000000008, 0, 0x100000000000000, 0])
def terraCert64 := (pack64 [16, 0x8421084210800000, 4433514496, 2164802, 0x800000020])
def terraCert65 := (pack64 [0x401004000, 8589934592, 0x800000000000, 68719476736, 0])
def terraCert66 := (pack64 [270600, 0x4210842108421000, 0, 0x1084210800000001])
def terraCert67 := (pack64 [16, 0x8020004000000000, 4294967296, 2097152, 0])
def terraCert68 := (pack64 [0x40100020000000, 0x8000000000002000, 4, 0, 0])
def terraCert69 := (pack64 [262408, 0x4200802008020000, 0, 0x80200000000000])
def terraCert70 := (pack64 [16, 0x401000200000000, 0x8000000, 65536, 0])
def terraCert71 := (pack64 [541184, 8388608, 0x2000000000, 67108864, 0])
def terraCert72 := (pack64 [0x42000400000010, 262144, 128, 0, 0])
def terraCert73 := (pack64 [0x8400080010000000, 4194304, 2048, 0])
def bigNat_0 : Nat := (packMore terraCert41 [0])
def bigNat_1 : Nat := (pack64 [0x540002800050, 0xaa00014000200, 0x129540002940002, 0x400025550000a000, 0x10000a4a00010000, 0])
def bigNat_2 : Nat := (pack64 [4, 0x8000080000800, 0x1000010002000020, 0x40000800010000, 0x2000400008001000, 0x2000000000000000, 0, 0, 0, 0, 0])
def bigNat_3 : Nat := terraCert28
def bigNat_4 : Nat := terraCert21
def bigNat_5 : Nat := terraCert31
def bigNat_6 : Nat := terraCert25
def bigNat_7 : Nat := terraCert34
def bigNat_8 : Nat := terraCert37
def bigNat_9 : Nat := terraCert40
def bigNat_11 : Nat := (packMore terraCert41 [0xffffffffffffffff])
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive SolB (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → SolB m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → SolB m T q u (insert (a ^^^ m) S) → SolB m T q (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → SolB m T q u (insert (op d a b) S) → SolB m T (q + 1) u S
lemma SolB.mono {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → SolB m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, u' = r + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih hq (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) (ih (by omega) hu (Set.insert_subset_insert hs))
lemma SolB.sol {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) : Sol Z0 m T (q + u) S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 _ ih => rw [Nat.add_right_comm]; exact .bi h1 h2 (al0 _ _ _) ih
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
lemma SolB.live {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T (k + t) t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k, hk, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, hk, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · exact (hs h1).resolve_left h2
      · rw [Nat.add_right_comm]; exact .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
lemma Un.imB {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : SolB n (T &&& n) q u (C n (Im n S'))) :
    SolB n (T &&& n) q (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.imB {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : SolB n (T &&& n) q u (C n (Im n S'))) :
    SolB n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
omit hn in
lemma Bi.killB {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : SolB n (T &&& n) q u (C n (Im n S'))) : SolB n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.constB (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + t + (S.filter (Cst n)).card ≤ k ∧ SolB n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    refine ⟨q, ?_, hu.imB hn hs⟩
    by_cases hc : Cst n a
    · rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.killB (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.killB (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.imB hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; clear * - h1 q1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; clear * - h2 q2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; clear * - h1 q1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; clear * - h2 q2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  deriving DecidableEq
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 643
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def uF (l o : Nat) (w : W) : Nat := Nat.land (sp false l w.s) o
def nbL (F : W → Nat) (w : W) (t : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun x _ ih => Bool.rec (motive := fun _ => List W) ih (x :: ih) (hit (F w) (F x))) t
def eA (U : W → Nat) (u : Nat) (nb : List W) (el : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) el (fun x _ jh => Nat.lor u (U x) :: jh) nb
def eL (F U : W → Nat) (v : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun w t ih => eA U (U w) (nbL F w t) ih) v
def tB (F U : W → Nat) (u : Nat) (x : W) (r : List W) (tl : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) tl (fun y _ jh => Bool.rec (motive := fun _ => List Nat) jh
    (Nat.lor u (Nat.lor (U x) (U y)) :: jh) (hit (F x) (F y))) r
def tA (F U : W → Nat) (u : Nat) (nb : List W) (tl : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) tl (fun x r ih => tB F U u x r ih) nb
def tL (F U : W → Nat) (v : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun w t ih => tA F U (U w) (nbL F w t) ih) v
def avoid (q : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land m q) 0)) L
def pen (l o : Nat) (v : List W) (a c : W) : Nat :=
  (fun q => Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) 0 1 (avoid q (eL (flag false l o) (uF l o) v))) 2
    (avoid q (tL (flag false l o) (uF l o) v))) (Nat.lor (uF l o a) (uF l o c))
def modeB (n e : Nat) (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (f0 h a c da dc s x y)
    (Bool.rec (motive := fun _ => Bool) (f1 h a c da dc s x y) (h a c da dc s x y) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)
def hP (f : Nat → List W → Bool) (l m g e n z o : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  st (Nat.sub e (pen l o v a c)) (fun e' => modeB n e' (mid f m g e' (Nat.pred n) z v) a c da dc s x y)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 (mid f m g e (Nat.pred n) z v))) xs)
    (go (pair (hP f l m g e n z (wst d l v) v)) xs) (Nat.ble n e))
    (mkX d l (wst d l v) v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 80), (80, 97), (97, 99), (99, 102), (102, 105), (105, 107), (107, 124), (124, 141), (141, 143), (143, 160), (160, 162), (162, 164), (164, 166), (166, 168), (168, 170), (170, 173), (173, 190), (190, 193), (193, 210), (210, 212), (212, 215), (215, 217), (217, 234), (234, 236), (236, 238), (238, 240), (240, 243), (243, 245), (245, 248), (248, 265), (265, 282), (282, 284), (284, 301), (301, 303), (303, 305), (305, 307), (307, 324), (324, 326), (326, 343), (343, 345), (345, 362), (362, 364), (364, 366)]
def segsY : List (ℕ × ℕ) := [(366, 381), (381, 396), (396, 411), (411, 430), (430, 445), (445, 464), (464, 483), (483, 502), (502, 517), (517, 537), (537, 552), (552, 572), (572, 587), (587, 607), (607, 627), (627, 642)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + t + b j < k →
  ¬ SolB (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.constB p1 p2 p3
  have hqb : ¬ q + t + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.killB (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.imB hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma modeB_eq (n e : ℕ) (h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a c : W) (da dc s x y : ℕ) :
    modeB n e h a c da dc s x y = modeF n e h a c da dc s x y := by
  unfold modeB modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma hP_eq (f : ℕ → List W → Bool) (l m g e n z o : ℕ) (v : List W) (a c : W) (da dc s x y : ℕ) :
    hP f l m g e n z o v a c da dc s x y =
      modeF n (e - pen l o v a c) (mid f m g (e - pen l o v a c) (Nat.pred n) z v) a c da dc s x y := by
  unfold hP; rw [st_eq, modeB_eq]; rfl
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = bif Nat.ble n e then go (pair (hP f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
      else go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> rfl
lemma pair_congr {h h' : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hh : ∀ da dc s x y, h a c da dc s x y = h' a c da dc s x y) :
    pair h (mkx d l o a) (mkx d l o c) = pair h' (mkx d l o a) (mkx d l o c) := by
  simp only [pair, mkx, hh]
lemma avoid_true {q : ℕ} : ∀ {L : List ℕ}, avoid q L = true → ∃ e ∈ L, e &&& q = 0 := by
  intro L
  induction L with
  | nil => intro h; exact Bool.noConfusion h
  | cons e L ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (avoid q L) true (Nat.beq (Nat.land e q) 0) : Bool) = true at h
    rw [bR] at h
    cases h1 : Nat.beq (Nat.land e q) 0 with
    | true => exact ⟨e, by simp, Nat.eq_of_beq_eq_true h1⟩
    | false =>
      rw [h1, cond_false] at h
      obtain ⟨e', he', h'⟩ := ih h
      exact ⟨e', by simp [he'], h'⟩
lemma nbL_cons (F : W → ℕ) (w y : W) (t : List W) : nbL F w (y :: t) =
    bif hit (F w) (F y) then y :: nbL F w t else nbL F w t := by
  show (Bool.rec (motive := fun _ => List W) (nbL F w t) (y :: nbL F w t) (hit (F w) (F y)) : List W) = _
  cases hit (F w) (F y) <;> rfl
lemma nbL_sub (F : W → ℕ) (w : W) : ∀ t : List W, (nbL F w t).Sublist t := by
  intro t
  induction t with
  | nil => exact List.Sublist.slnil
  | cons y t ih =>
    rw [nbL_cons]
    cases hit (F w) (F y)
    · exact ih.cons _
    · exact ih.cons₂ _
lemma nbL_hit {F : W → ℕ} {w x : W} : ∀ {t : List W}, x ∈ nbL F w t → hit (F w) (F x) = true := by
  intro t
  induction t with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons y t ih =>
    intro h
    rw [nbL_cons] at h
    cases h1 : hit (F w) (F y) with
    | false => rw [h1, cond_false] at h; exact ih h
    | true =>
      rw [h1, cond_true] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact ih h
lemma eA_mem {U : W → ℕ} {u : ℕ} {el : List ℕ} {e : ℕ} : ∀ {nb : List W}, e ∈ eA U u nb el → (∃ x ∈ nb, e = u ||| U x) ∨ e ∈ el := by
  intro nb
  induction nb with
  | nil => intro h; exact Or.inr h
  | cons y nb ih =>
    intro h
    change e ∈ (Nat.lor u (U y)) :: eA U u nb el at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl ⟨y, by simp, rfl⟩
    · rcases ih h with ⟨x, hx, rfl⟩ | h
      · exact Or.inl ⟨x, by simp [hx], rfl⟩
      · exact Or.inr h
lemma eL_mem {F U : W → ℕ} {e : ℕ} : ∀ {v : List W}, e ∈ eL F U v → ∃ w1 w2, [w1, w2].Sublist v ∧
    hit (F w1) (F w2) = true ∧ e = U w1 ||| U w2 := by
  intro v
  induction v with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons w t ih =>
    intro h
    change e ∈ eA U (U w) (nbL F w t) (eL F U t) at h
    rcases eA_mem h with ⟨x, hx, rfl⟩ | h
    · exact ⟨w, x, (List.singleton_sublist.2 ((nbL_sub F w t).subset hx)).cons₂ _, nbL_hit hx, rfl⟩
    · obtain ⟨w1, w2, h1, h2, h3⟩ := ih h
      exact ⟨w1, w2, h1.cons _, h2, h3⟩
lemma tB_cons (F U : W → ℕ) (u : ℕ) (x y : W) (r : List W) (tl : List ℕ) : tB F U u x (y :: r) tl =
    bif hit (F x) (F y) then (u ||| (U x ||| U y)) :: tB F U u x r tl else tB F U u x r tl := by
  show (Bool.rec (motive := fun _ => List ℕ) (tB F U u x r tl) (Nat.lor u (Nat.lor (U x) (U y)) :: tB F U u x r tl)
    (hit (F x) (F y)) : List ℕ) = _
  cases hit (F x) (F y) <;> rfl
lemma tB_mem {F U : W → ℕ} {u : ℕ} {x : W} {tl : List ℕ} {e : ℕ} : ∀ {r : List W}, e ∈ tB F U u x r tl →
    (∃ y ∈ r, hit (F x) (F y) = true ∧ e = u ||| (U x ||| U y)) ∨ e ∈ tl := by
  intro r
  induction r with
  | nil => intro h; exact Or.inr h
  | cons y r ih =>
    intro h
    rw [tB_cons] at h
    cases h1 : hit (F x) (F y) with
    | false =>
      rw [h1, cond_false] at h
      rcases ih h with ⟨y', hy', q⟩ | h
      · exact Or.inl ⟨y', by simp [hy'], q⟩
      · exact Or.inr h
    | true =>
      rw [h1, cond_true] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ⟨y, by simp, h1, rfl⟩
      · rcases ih h with ⟨y', hy', q⟩ | h
        · exact Or.inl ⟨y', by simp [hy'], q⟩
        · exact Or.inr h
lemma tA_mem {F U : W → ℕ} {u : ℕ} {tl : List ℕ} {e : ℕ} : ∀ {nb : List W}, e ∈ tA F U u nb tl →
    (∃ x y, [x, y].Sublist nb ∧ hit (F x) (F y) = true ∧ e = u ||| (U x ||| U y)) ∨ e ∈ tl := by
  intro nb
  induction nb with
  | nil => intro h; exact Or.inr h
  | cons x r ih =>
    intro h
    change e ∈ tB F U u x r (tA F U u r tl) at h
    rcases tB_mem h with ⟨y, hy, q1, q2⟩ | h
    · exact Or.inl ⟨x, y, (List.singleton_sublist.2 hy).cons₂ _, q1, q2⟩
    · rcases ih h with ⟨x', y', q0, q1, q2⟩ | h
      · exact Or.inl ⟨x', y', q0.cons _, q1, q2⟩
      · exact Or.inr h
lemma tL_mem {F U : W → ℕ} {e : ℕ} : ∀ {v : List W}, e ∈ tL F U v → ∃ w1 w2 w3, [w1, w2, w3].Sublist v ∧
    hit (F w1) (F w2) = true ∧ hit (F w1) (F w3) = true ∧ hit (F w2) (F w3) = true ∧ e = U w1 ||| (U w2 ||| U w3) := by
  intro v
  induction v with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons w t ih =>
    intro h
    change e ∈ tA F U (U w) (nbL F w t) (tL F U t) at h
    rcases tA_mem h with ⟨x, y, q0, q1, q2⟩ | h
    · have hx : x ∈ nbL F w t := q0.subset (by simp)
      have hy : y ∈ nbL F w t := q0.subset (by simp)
      exact ⟨w, x, y, (q0.trans (nbL_sub F w t)).cons₂ _, nbL_hit hx, nbL_hit hy, q1, q2⟩
    · obtain ⟨w1, w2, w3, h1, h2⟩ := ih h
      exact ⟨w1, w2, w3, h1.cons _, h2⟩
lemma pen_eq (l o : ℕ) (v : List W) (a c : W) : pen l o v a c =
    bif avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v) then 2
      else bif avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v) then 1 else 0 := by
  show (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 0 1 (avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v))) 2
    (avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v)) : ℕ) = _
  cases avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v) <;>
    cases avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v) <;> rfl
lemma uF_avoid {l o e q : ℕ} {w b : W} (h0 : e &&& q = 0) (h1 : ∀ i, (uF l o w).testBit i = true → e.testBit i = true)
    (h2 : ∀ i, (uF l o b).testBit i = true → q.testBit i = true) (hne : uF l o w ≠ 0) : w.s ≠ b.s := by
  intro hs
  have hu : uF l o w = uF l o b := by unfold uF; rw [hs]
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
  have h3 := congrArg (fun x => x.testBit i) h0
  simp only [Nat.testBit_and, Nat.zero_testBit] at h3
  rw [h1 i hi, h2 i (hu ▸ hi)] at h3
  exact absurd h3 (by decide)
lemma eN_of {k t n y : ℕ} {Q : Prop} (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ Q)) : n ≤ k - t - y → k - t - y = k - t := by
  rcases hy with rfl | ⟨rfl, h1, _⟩ <;> intro h <;> omega
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; clear * - hp hpa; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; clear * - hq hqa; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  have hcl' : Cl P T k t b S' := fun j hj q hq hsol =>
    hcl j hj q (by omega) (hb.imB (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b, hb15, hcl', ?_⟩
  have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
    cases ka
    · simp [pk]
    · exact fl_pk wa
  rw [ea, hz, pk_sub]
  · refine pk_congr fun j hj => ?_
    have q2 := hle' j hj; have q5 := hcnt j
    cases ka <;> simp at q5 ⊢ <;> omega
  · intro j hj
    have q1 := hle j hj; have q6 := fl_le a j
    cases ka <;> simp <;> omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : CofactorCertificate.Core.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma hit_u {o : ℕ} {a b : W} (h : hit (flag false l o a) (flag false l o b) = true) : uF l o a ≠ 0 ∧ uF l o b ≠ 0 := by
  obtain ⟨⟨s, hs1, x1, x2⟩, _⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) o).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  obtain ⟨i1, _, _, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, _, _, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e' : Nat.land (sp false l a.s) o = 0 := e
    rw [e'] at a3; simp at a3
  · have e' : Nat.land (sp false l b.s) o = 0 := e
    rw [e'] at b3; simp at b3
lemma pen_card {t k k' z : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') :
    S'.card + t + pen l (wst (pos' t) l v) v a c ≤ k + 1 := by
  have hmin := hb.min hl hm.2
  obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hl hmin.2 (by
    rcases Nat.eq_zero_or_pos t with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [pos', h]))
  suffices hx : pen l (wst (pos' t) l v) v a c ≤ x by omega
  have key : ∀ {w1 w2 : W}, w1 ∈ v → w2 ∈ v → w1.s ≠ w2.s → w1.s ≠ a.s → w1.s ≠ c.s → w2.s ≠ a.s → w2.s ≠ c.s →
      hit (flag false l (wst (pos' t) l v) w1) (flag false l (wst (pos' t) l v) w2) = true →
      f w1.s ≠ f w2.s ∧ f w1.s ≤ x ∧ f w2.s ≤ x := by
    intro w1 w2 h1 h2 h12 h1a h1c h2a h2c hh
    have hH := hit_ht X hs h1 h2 hh
    have m1 := hs.rep.mem.2 ⟨w1, h1, rfl⟩
    have m2 := hs.rep.mem.2 ⟨w2, h2, rfl⟩
    obtain ⟨hab, U, rfl, rfl, hal⟩ := hb
    have hH' := ht_bi hab (Or.inr rfl) hl m1 m2 (fun e => absurd e h1a) (fun e => absurd e h1c) (fun e => absurd e h2a)
      (fun e => absurd e h2c) hH
    rw [if_neg (not_or.2 ⟨h1a, h1c⟩), if_neg (not_or.2 ⟨h2a, h2c⟩)] at hH'
    have n1 : w1.s ∈ insert (op d' a.s c.s) U := Finset.mem_insert_of_mem (by simpa [h1a, h1c] using m1)
    have n2 : w2.s ∈ insert (op d' a.s c.s) U := Finset.mem_insert_of_mem (by simpa [h2a, h2c] using m2)
    exact ⟨q3 _ n1 _ n2 h12 hH', q2 _ n1, q2 _ n2⟩
  have av : ∀ {e : ℕ} {w w' : W}, e &&& (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) = 0 →
      (∀ i, (uF l (wst (pos' t) l v) w).testBit i = true → e.testBit i = true) →
      (hit (flag false l (wst (pos' t) l v) w) (flag false l (wst (pos' t) l v) w') = true ∨
        hit (flag false l (wst (pos' t) l v) w') (flag false l (wst (pos' t) l v) w) = true) → w.s ≠ a.s ∧ w.s ≠ c.s := by
    intro e w w' h0 h1 hh
    have hne : uF l (wst (pos' t) l v) w ≠ 0 := hh.elim (fun h => (hit_u X h).1) (fun h => (hit_u X h).2)
    exact ⟨uF_avoid h0 h1 (fun i hi => by simp [hi]) hne, uF_avoid h0 h1 (fun i hi => by simp [hi]) hne⟩
  rw [pen_eq]
  cases ht : avoid (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) (tL (flag false l (wst (pos' t) l v)) (uF l (wst (pos' t) l v)) v) with
  | true =>
    rw [cond_true]
    obtain ⟨e, he, h0⟩ := avoid_true ht
    obtain ⟨w1, w2, w3, hsub, h12, h13, h23, rfl⟩ := tL_mem he
    have hnd := hs.rep.1.sublist (hsub.map W.s)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    obtain ⟨a1, c1⟩ := av h0 (fun i hi => by simp [hi]) (Or.inl h12)
    obtain ⟨a2, c2⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h12)
    obtain ⟨a3, c3⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h13)
    have m1 : w1 ∈ v := hsub.subset (by simp)
    have m2 : w2 ∈ v := hsub.subset (by simp)
    have m3 : w3 ∈ v := hsub.subset (by simp)
    have k12 := key m1 m2 hnd.1.1 a1 c1 a2 c2 h12
    have k13 := key m1 m3 hnd.1.2 a1 c1 a3 c3 h13
    have k23 := key m2 m3 hnd.2 a2 c2 a3 c3 h23
    omega
  | false =>
    rw [cond_false]
    cases he : avoid (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) (eL (flag false l (wst (pos' t) l v)) (uF l (wst (pos' t) l v)) v) with
    | false => exact Nat.zero_le _
    | true =>
      rw [cond_true]
      obtain ⟨e, he', h0⟩ := avoid_true he
      obtain ⟨w1, w2, hsub, h12, rfl⟩ := eL_mem he'
      have hnd := hs.rep.1.sublist (hsub.map W.s)
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true] at hnd
      obtain ⟨a1, c1⟩ := av h0 (fun i hi => by simp [hi]) (Or.inl h12)
      obtain ⟨a2, c2⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h12)
      have k12 := key (hsub.subset (by simp)) (hsub.subset (by simp)) hnd a1 c1 a2 c2 h12
      omega
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (CofactorCertificate.Core.X → CofactorCertificate.Core.X → Bool) → List CofactorCertificate.Core.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (he : n ≤ e → e = k + 1 - t) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have main : (∃ e1, S'.card ≤ e1 ∧ pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) ∨
      (∃ e1, S'.card ≤ e1 ∧ pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false) := by
    cases hne : Nat.ble n e with
    | false =>
      rw [hne, cond_false] at hp
      rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
      · exact Or.inl ⟨e, hSe, h⟩
      · exact Or.inr ⟨e, hSe, h⟩
    | true =>
      rw [hne, cond_true] at hp
      have e0 := he (Nat.le_of_ble_eq_true hne)
      subst hd
      rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
      · refine Or.inl ⟨e - pen l (wst (pos' t) l v) v a c, ?_, ?_⟩
        · have := pen_card X hs hm hk hb hl; omega
        · rw [← pair_congr (hP_eq f l m g e n z (wst (pos' t) l v) v a c)]; exact h
      · refine Or.inr ⟨e - pen l (wst (pos' t) l v) v c a, ?_, ?_⟩
        · have := pen_card X hs hm hk hb.symm hl; omega
        · rw [← pair_congr (hP_eq f l m g e n z (wst (pos' t) l v) v c a)]; exact h
  rcases main with ⟨e1, h1, h⟩ | ⟨e1, h1, h⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn h1 hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn h1 hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) (eN_of hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg CofactorCertificate.Core.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) (eN_of hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) (eN_of hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; clear * - z; tauto
      · ext z; simp only [Finset.mem_insert]; clear * - z; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (CofactorCertificate.Core.X → CofactorCertificate.Core.X → Bool) → List CofactorCertificate.Core.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) (eN_of hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg CofactorCertificate.Core.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_11
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : CofactorCertificate.Core.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg CofactorCertificate.Core.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E : List (ℕ × ℕ)) (Z L t : ℕ) : Prop := ∀ q, q + t < L → ¬ SolB (mz Z) (tz Z) q t (C (mz Z) (WZ E Z))
lemma Imp.toB {E : List (ℕ × ℕ)} {Z L : ℕ} (h : Imp E Z L) (t : ℕ) : ImpB E Z L t := fun q hq hs => h (q + t) hq hs.sol
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, ImpB E e.1 e.2 t)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q, q + t < e.2 → ¬ SolB (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.constB h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + t + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q, q + t < e.2 → ¬ SolB (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact (hI e he).toB t q hq (hs.mono le_rfl le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.constB h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + t + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def rt3 : List (ℕ × ℕ) := [(7, 5), (11, 5), (19, 5), (35, 5), (67, 4), (13, 5), (21, 5), (37, 5), (69, 4), (25, 5), (41, 5), (73, 4), (49, 5), (81, 4), (97, 4), (14, 5), (22, 7), (38, 5), (70, 5), (26, 5), (42, 5), (74, 3), (50, 5), (82, 5), (98, 4), (28, 5), (44, 5), (76, 4), (52, 5), (84, 5), (100, 3), (56, 3), (88, 2), (104, 3), (112, 2)]
def rt2 : List (ℕ × ℕ) := [(3, 7), (5, 7), (9, 7), (17, 7), (33, 7), (65, 7), (6, 8), (10, 6), (18, 8), (34, 7), (66, 6), (12, 7), (20, 8), (36, 6), (68, 6), (24, 6), (40, 6), (72, 5), (48, 6), (80, 6), (96, 5)]
def rt1 : List (ℕ × ℕ) := [(1, 11), (2, 10), (4, 10), (8, 8), (16, 9), (32, 8), (64, 9)]
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3 : rt3.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
lemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := okAll (T := []) r3 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2 : rt2.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
lemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := okAll r2 i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1 : rt1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := okAll r1 (apI i2 i3)
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_p : pOk 0 rt = true := by decide +kernel
private theorem inputsBefore {d : Bool} {a b : ℕ} {S S' : Finset ℕ}
    (gate : Bi Z0 d a b S S') (fresh : op d a b ∉ S) :
    S = insert a (insert b (S'.erase (op d a b))) := by
  obtain ⟨_, U, rfl, rfl, _⟩ := gate
  have hu : op d a b ∉ U := fun h => fresh (by simp [h])
  simp [hu]

theorem swapRawGates {d f : Bool} {a b c e : ℕ} {S S₁ S₂ : Finset ℕ}
    (first : Bi Z0 d a b S S₁) (second : Bi Z0 f c e S₁ S₂)
    (fresh₁ : op d a b ∉ S) (fresh₂ : op f c e ∉ S₁)
    (ac : op d a b ≠ c) (ae : op d a b ≠ e)
    (ca : op f c e ≠ a) (cb : op f c e ≠ b) :
    ∃ U, Bi Z0 f c e S U ∧ Bi Z0 d a b U S₂ := by
  classical
  have out₁ : op d a b ∈ S₁ := by obtain ⟨_, U, _, rfl, _⟩ := first; simp
  have out₂ : op f c e ∈ S₂ := by obtain ⟨_, U, _, rfl, _⟩ := second; simp
  have different : op f c e ≠ op d a b := fun h => fresh₂ (by simpa [h] using out₁)
  have retained : op d a b ∈ S₂ := by
    obtain ⟨_, U, hs, rfl, _⟩ := second
    rw [hs] at out₁
    simp only [Finset.mem_insert] at out₁ ⊢
    exact Or.inr ((out₁.resolve_left ac).resolve_left ae)
  let U := insert a (insert b (S₂.erase (op d a b)))
  have hy : op f c e ∈ U := by simp [U, different, out₂]
  refine ⟨U, ⟨second.1, U.erase (op f c e), ?_, (Finset.insert_erase hy).symm, al0 _ _ _⟩,
    ⟨first.1, S₂.erase (op d a b), rfl, (Finset.insert_erase retained).symm, al0 _ _ _⟩⟩
  rw [inputsBefore first fresh₁, inputsBefore second fresh₂]
  ext x
  simp only [U, Finset.mem_insert, Finset.mem_erase]
  grind

def rawPairKey (a b : ℕ) := a + b

def RawFirst (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) (rank : ℕ) : Prop :=
  ∃ n d a b S₁, k = n + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧
    Bi Z0 d a b S S₁ ∧ Live Z0 m T n t S₁ ∧ rawPairKey a b = rank

private theorem nextMinimal {R : ℕ → ℕ} {m T n : ℕ} {S S₁ : Finset ℕ} {d a b}
    (gate : Bi Z0 d a b S S₁)
    (minimal : ∀ j < n + 1, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    ∀ j < n, ¬ Sol Z0 m T j (C m ({w | R w ≠ 0} ∪ (S₁ : Set ℕ))) := by
  intro j hj sol
  refine minimal (j + 1) (by omega) (.bi (d := d) (a := a) (b := b)
    (Or.inl (Or.inr gate.sub.1)) (Or.inl (Or.inr gate.sub.2.1)) (al0 _ _ _) (sol.mono le_rfl ?_))
  rintro w ((hw | hw) | hw)
  · exact Or.inr (Or.inl (Or.inl hw))
  · rcases Finset.mem_insert.1 (gate.sub.2.2 hw) with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr hw))
  · exact Or.inr (Or.inr hw)

private theorem rawOutputFresh {R : ℕ → ℕ} {m T k t a b : ℕ} {d} {S S₁ : Finset ℕ}
    (gate : Bi Z0 d a b S S₁) (tail : Live Z0 m T k t S₁)
    (minimal : ∀ n < k + 1, ¬ Sol Z0 m T n (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    op d a b ∉ S ∧ R (op d a b) = 0 := by
  have unavailable : op d a b ∉ C m ({w | R w ≠ 0} ∪ (S : Set ℕ)) := by
    intro available
    apply minimal k (by omega)
    refine tail.sol.mono le_rfl ?_
    intro w hw
    rcases Finset.mem_insert.1 (gate.sub.2.2 hw) with rfl | h
    · exact available
    · exact Or.inl (Or.inr h)
  refine ⟨fun h => unavailable (Or.inl (Or.inr h)), ?_⟩
  by_contra h
  exact unavailable (Or.inl (Or.inl h))

theorem liftRawFirst {R : ℕ → ℕ} {m T k t r a b : ℕ} {d} {S S₁ : Finset ℕ}
    (ha : R a ≠ 0) (hb : R b ≠ 0) (gate : Bi Z0 d a b S S₁)
    (minimal : ∀ n < k + 1, ¬ Sol Z0 m T n (C m ({w | R w ≠ 0} ∪ (S : Set ℕ))))
    (next : RawFirst R m T k t S₁ r) : RawFirst R m T (k + 1) t S r := by
  obtain ⟨j, f, c, e, S₂, rfl, hc, he, step, tail, rank⟩ := next
  have fresh₁ := rawOutputFresh gate (step.live tail) minimal
  have fresh₂ := rawOutputFresh step tail (nextMinimal gate minimal)
  obtain ⟨U, left, right⟩ := swapRawGates gate step fresh₁.1 fresh₂.1
    (fun h => hc (h ▸ fresh₁.2)) (fun h => he (h ▸ fresh₁.2))
    (fun h => ha (h ▸ fresh₂.2)) (fun h => hb (h ▸ fresh₂.2))
  exact ⟨j + 1, f, c, e, U, rfl, hc, he, left, right.live tail, rank⟩

theorem leastRawFront {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ}
    (allowed : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    (live : Live Z0 m T k t S)
    (minimal : ∀ n < k, ¬ Sol Z0 m T n (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ n d a b S₁, k = n + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧
      Bi Z0 d a b S S₁ ∧ Live Z0 m T n t S₁ ∧
      ∀ r, RawFirst R m T n t S₁ r → rawPairKey a b ≤ r := by
  classical
  rcases front allowed live minimal with done | ⟨n, d, a, b, S₁, hk, ha, hb, step, tail⟩
  · exact Or.inl done
  have existsRank : ∃ r, RawFirst R m T k t S r :=
    ⟨rawPairKey a b, n, d, a, b, S₁, hk, ha, hb, step, tail, rfl⟩
  clear hk ha hb step tail
  obtain ⟨j, f, c, e, S₂, hk, hc, he, chosen, rest, key⟩ := Nat.find_spec existsRank
  refine Or.inr ⟨j, f, c, e, S₂, hk, hc, he, chosen, rest, fun r later => ?_⟩
  rw [key]
  apply Nat.find_min' existsRank
  subst k
  exact liftRawFirst hc he chosen minimal later

def RankedChoice (R : Nat → Nat) (m T k t : Nat) (S : Finset Nat) (permit : Nat → Nat → Prop) : Prop :=
  Live R m T k t S ∨ ∃ n d a b U, k = n + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧
    Bi Z0 d a b S U ∧ Live Z0 m T n t U ∧
    (∀ r, RawFirst R m T n t U r → rawPairKey a b ≤ r) ∧ permit a b

lemma rankedChoiceOfLive {m T k t : ℕ} {S : Finset ℕ}
    (allowed : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b)
    (live : Live Z0 m T k t S)
    (minimal : ∀ n < k, ¬ Sol Z0 m T n (C m ({w | R w ≠ 0} ∪ (S : Set ℕ)))) :
    RankedChoice R m T k t S (fun _ _ => True) := by
  rcases leastRawFront allowed live minimal with h | ⟨n,d,a,b,U,hk,ha,hb,g,tail,lower⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,d,a,b,U,hk,ha,hb,g,tail,lower,trivial⟩

noncomputable def rankedPairs (floor : ℕ) (h : X → X → Bool) (xs : List X) :=
  pairs (fun a b => Nat.ble floor (rawPairKey a.s b.s) && h a b) (fs xs)
noncomputable def rankedLook (floor l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (rankedPairs floor)))) true (Nat.ble v.length 1)) fuel
section
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma orderedStep_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {floor K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (rank : ℕ), floor ≤ rank → ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f rank k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → (∀ r, RawFirst R m T k' t S r → rank ≤ r) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (lower : ∀ r, RawFirst R m T k' t S r → floor ≤ r)
    {permit : Nat → Nat → Prop} (select : RankedChoice R m T k' t S permit)
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → floor ≤ rawPairKey a.s c.s → permit a.s c.s → ∃ go : (CofactorCertificate.Core.X → CofactorCertificate.Core.X → Bool) → List CofactorCertificate.Core.X → Bool,
      node (f (rawPairKey a.s c.s) (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases select with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1, hnext, hperm⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    have hfloor := lower _ ⟨k0,d,wa.s,wb.s,S1,rfl,ha,hb',hb,hl1,rfl⟩
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb') hfloor hperm
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) (eN_of hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ hfloor _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_ hnext
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem rankedLook_sound (floor : ℕ) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    rankedLook floor l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → (∀ r, RawFirst R m T k' t S r → floor ≤ r) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [rankedLook] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW lower
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (rankedLook floor l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v (rankedPairs floor)))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine orderedStep_sound X hR hR2 (f := fun _ => rankedLook floor l m g K fuel)
        (fun rank bound k t z v S hf hst hcode j hle hli hmi hlow => ih _ _ _ _ _ hf hst hcode j hle hli hmi (fun r hr => bound.trans (hlow r hr)))
        hs hcod hlen hk hl hmW lower (rankedChoiceOfLive hR2 hl hmW) hyk hy2 fun a ha c hc hne har hcr hbound _ => ⟨rankedPairs floor, hy1, fun h hp => ?_⟩
      have result := pairs_any (h := fun a b => Nat.ble floor (rawPairKey a.s b.s) && h a b) hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg CofactorCertificate.Core.X.s e))
      have le : Nat.ble floor (rawPairKey a.s c.s) = true := Nat.ble_eq_true_of_le hbound
      have rev : Nat.ble floor (rawPairKey c.s a.s) = true := by simpa only [rawPairKey, Nat.add_comm c.s a.s] using le
      simpa only [mkx, le, rev, Bool.true_and] using result
end

noncomputable def matchingPairs (H key : ℕ) (h : X → X → Bool) (xs : List X) :=
  pairs (fun a b => (Nat.beq key (rawPairKey a.s b.s) && hb H (a.s+b.s)) && h a b) (fs xs)
noncomputable def rankedTop (l m g K H key k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq key 0)) true
      (node (rankedLook key l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (matchingPairs H key)))) true (Nat.ble v.length 1)
section
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rankedTop_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {H K k t z : ℕ} {v : List W} {S : Finset ℕ} {keys : List ℕ}
    (zero : 0 ∈ keys) (cover : ∀ a ∈ v, ∀ b ∈ v, rawPairKey a.s b.s ∈ keys)
    (h : ∀ key ∈ keys, rankedTop l m g K H key k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) (sel : RankedChoice R m T k' t S (fun a b => hb H (a+b) = true)) : False := by
  have un : ∀ key ∈ keys, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq key 0)) true
      (node (rankedLook key l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (matchingPairs H key))) = false := by
    intro key hp
    have h := h key hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq key 0)) true
      (node (rankedLook key l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (matchingPairs H key)))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, Bool.cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine orderedStep_sound X hR hR2 (floor := 0) (K := K) (f := fun key => rankedLook key l m g K K)
    (fun key _ => rankedLook_sound X key hR hR2 K) hs hcod (un 0 zero).1 hk hl hmW (fun _ _ => Nat.zero_le _) sel hyk ?_ ?_
  · have result := (or_false' X (un2 0 zero)).2
    simpa only [Nat.beq_refl, bR, Bool.cond_true] using result
  · intro a ha c hc hne har hcr _ permitted
    let key := rawPairKey a.s c.s
    refine ⟨matchingPairs H key, (or_false' X (un2 key (cover a ha c hc))).1, fun h hp => ?_⟩
    have result := pairs_any (h := fun a b => (Nat.beq key (rawPairKey a.s b.s) && hb H (a.s+b.s)) && h a b) hp
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg CofactorCertificate.Core.X.s e))
    have eq : Nat.beq key (rawPairKey a.s c.s) = true := Nat.beq_refl _
    have rev : Nat.beq key (rawPairKey c.s a.s) = true := by simpa only [rawPairKey, Nat.add_comm c.s a.s] using eq
    have pr : hb H (c.s+a.s) = true := by simpa only [Nat.add_comm c.s a.s] using permitted
    simpa only [mkx, eq, rev, permitted, pr, Bool.true_and] using result
end

noncomputable def rankedStart (l m g B K t p H key : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => rankedTop l m g K H key K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rankedCheck (E Q : List (ℕ × ℕ)) (Z K t H key : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => rankedStart l m g B K t p H key r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
def startingRanks (v : List W) : List Nat :=
  0 :: (v.flatMap fun a => v.map fun b => rawPairKey a.s b.s).eraseDups

lemma startingRank_mem {v : List W} {a b : W} (ha : a ∈ v) (hb : b ∈ v) : rawPairKey a.s b.s ∈ startingRanks v := by
  simp only [startingRanks, List.mem_cons, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨a,ha,b,hb,rfl⟩
theorem imp_of_ranked_live {E Q : List (ℕ × ℕ)} {Z L k t H : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, ImpB E e.1 e.2 t)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (sel : RankedChoice (RZ E Z) (mz Z) (tz Z) k t S (fun a b => hb H (a+b) = true))
    (hchk : ∀ key ∈ startingRanks (avl (PZ Q) (mz Z) (rawL E)), rankedCheck E Q Z (L - 1) t H key = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q, q + t < e.2 → ¬ SolB (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, ite_eq_left this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + t + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ key ∈ startingRanks (avl (PZ Q) (mz Z) (rawL E)), rankedTop (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) H key (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro key hpM
    have h2 := hchk key hpM
    simp only [rankedCheck, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [rankedStart, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => rankedTop (lz Z) (mz Z) _ (L - 1) H key (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine rankedTop_sound X (RZ_R E Z) (RZ_R2 E Z) (List.mem_cons_self) (fun a ha b hb => startingRank_mem (hsub.subset ha) (hsub.subset hb)) all hst hcod (by omega) hl ?_ sel
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

def exchangeBits (p : Nat × Nat) (x : Nat) : Nat :=
  if x.testBit p.1 = x.testBit p.2 then x else x ^^^ (2^p.1 ||| 2^p.2)

lemma exchangeBit (a b x i : Nat) :
    (exchangeBits (a,b) x).testBit i = x.testBit (if i = a then b else if i = b then a else i) := by
  by_cases e : x.testBit a = x.testBit b
  · simp only [exchangeBits, if_pos e]
    split_ifs <;> simp_all
  · simp only [exchangeBits, if_neg e, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases ia : i = a
    · subst i
      cases h₁ : x.testBit a <;> cases h₂ : x.testBit b <;> simp_all
    · by_cases ib : i = b
      · subst i
        cases h₁ : x.testBit a <;> cases h₂ : x.testBit b <;> simp_all
      · simp [ia,ib,Ne.symm ia,Ne.symm ib]

lemma exchange_inj (a b : Nat) : Function.Injective (exchangeBits (a,b)) := by
  intro x y h
  apply Nat.eq_of_testBit_eq
  intro j
  have bits := fun i => congrArg (fun w : Nat => w.testBit i) h
  by_cases ja : j = a
  · subst j
    have z := bits b
    simp only [exchangeBit] at z
    split_ifs at z <;> simp_all
  · by_cases jb : j = b
    · subst j
      have z := bits a
      simp only [exchangeBit, if_pos rfl] at z
      exact z
    · simpa only [exchangeBit, if_neg ja, if_neg jb] using bits j

def permuteBits (ps : List (Nat × Nat)) (x : Nat) := ps.foldr exchangeBits x

lemma permute_inj (ps : List (Nat × Nat)) : Function.Injective (permuteBits ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p ps ih => exact (exchange_inj p.1 p.2).comp ih

lemma permute_xor (ps : List (Nat × Nat)) (x y : Nat) :
    permuteBits ps (x ^^^ y) = permuteBits ps x ^^^ permuteBits ps y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change exchangeBits p (permuteBits ps (x ^^^ y)) = _
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases p
    simp only [permuteBits,List.foldr_cons,Nat.testBit_xor,exchangeBit]

lemma permute_op (ps : List (Nat × Nat)) (d : Bool) (x y : Nat) :
    permuteBits ps (op d x y) = op d (permuteBits ps x) (permuteBits ps y) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change exchangeBits p (permuteBits ps (op d x y)) = _
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases p
    cases d <;> simp only [op,cond_true,cond_false,permuteBits,List.foldr_cons,Nat.testBit_and,Nat.testBit_or,exchangeBit]

lemma permute_live {m T k t : Nat} {S : Finset Nat} (ps : List (Nat × Nat))
    (hm : permuteBits ps m = m) (ht : permuteBits ps T = T) (h : Live Z0 m T k t S) :
    Live Z0 m T k t (S.image (permuteBits ps)) := by
  induction h with
  | stop => simpa [ht] using (Live.stop (R:=Z0) (m:=m) (T:=T))
  | @un k t a U h ih =>
    rw [Finset.image_insert] at ih ⊢
    rw [permute_xor, hm] at ih
    exact .un ih
  | @bi k t d a b U hn _ h ih =>
    rw [Finset.image_insert, permute_op] at ih
    rw [Finset.image_insert, Finset.image_insert]
    exact .bi (fun h => hn (permute_inj ps h)) (al0 _ _ _) ih

lemma permute_first {d : Bool} {a b : Nat} {S V : Finset Nat} (ps : List (Nat × Nat))
    (h : Bi Z0 d a b S V) :
    Bi Z0 d (permuteBits ps a) (permuteBits ps b) (S.image (permuteBits ps)) (V.image (permuteBits ps)) := by
  obtain ⟨hne,U,rfl,rfl,_⟩ := h
  refine ⟨fun e => hne (permute_inj ps e),U.image (permuteBits ps),?_,?_,al0 _ _ _⟩
  · simp
  · simp [permute_op]

private def swaps : List (Nat × Nat) := [(709, 711), (753, 755), (819, 821), (894, 896), (1040, 1074), (1042, 1076), (1045, 1079), (1048, 1082), (726, 728), (770, 772), (789, 791), (839, 841), (863, 865), (911, 913), (930, 932), (953, 955), (972, 974), (991, 993), (1041, 1075), (1043, 1077), (1044, 1078), (1046, 1080), (1047, 1081), (1049, 1083), (1050, 1084), (1051, 1085), (1052, 1086), (1053, 1087), (710, 712), (727, 729), (741, 743), (754, 756), (771, 773), (785, 792), (790, 804), (820, 822), (834, 842), (840, 854), (864, 866), (895, 897), (912, 914), (926, 933), (931, 945), (954, 956), (973, 975), (992, 994), (1055, 1089), (1056, 1090), (1057, 1091), (1058, 1092), (1059, 1093), (1060, 1094), (1061, 1095), (1062, 1096), (1063, 1097), (1064, 1098), (1065, 1099), (1066, 1100), (1067, 1101), (1068, 1102), (1069, 1103), (1070, 1104), (1071, 1105), (1072, 1106), (715, 719), (759, 763), (825, 829), (900, 904), (1146, 1216), (1148, 1218), (1151, 1221), (1154, 1224), (732, 736), (776, 780), (795, 799), (845, 849), (869, 873), (917, 921), (936, 940), (959, 963), (978, 982), (997, 1001), (1147, 1217), (1149, 1219), (1150, 1220), (1152, 1222), (1153, 1223), (1155, 1225), (1156, 1226), (1157, 1227), (1158, 1228), (1159, 1229), (64, 174), (65, 175), (66, 176), (67, 177), (68, 178), (69, 179), (70, 180), (71, 181), (72, 182), (73, 183), (74, 184), (75, 185), (76, 186), (77, 187), (78, 188), (79, 189), (367, 372), (382, 387), (397, 402), (412, 419), (431, 436), (446, 453), (465, 472), (484, 491), (503, 508), (518, 526), (538, 543), (553, 561), (573, 578), (588, 593), (608, 613), (628, 633), (82, 195), (84, 197), (86, 199), (88, 201), (383, 388), (413, 421), (447, 454), (485, 492), (81, 194), (83, 196), (85, 198), (87, 200), (89, 202), (90, 203), (91, 204), (92, 205), (93, 206), (94, 207), (95, 208), (96, 209), (368, 373), (398, 403), (432, 437), (466, 473), (504, 509), (519, 527), (539, 544), (554, 562), (574, 579), (589, 595), (609, 614), (629, 634), (98, 211), (414, 455), (716, 720), (744, 764), (760, 830), (826, 835), (901, 905), (1161, 1231), (1163, 1233), (1165, 1236), (1169, 1237), (1173, 1243), (733, 737), (747, 781), (777, 800), (796, 850), (814, 857), (846, 874), (870, 878), (880, 884), (918, 922), (937, 941), (960, 964), (968, 983), (979, 1002), (998, 1006), (1162, 1232), (1164, 1234), (1166, 1235), (1167, 1238), (1168, 1239), (1170, 1240), (1171, 1241), (1172, 1242), (1174, 1244), (1175, 1245), (1176, 1246), (1177, 1247), (1178, 1248), (1179, 1249), (100, 191), (101, 192), (448, 420), (520, 594), (103, 213), (104, 214), (467, 474), (521, 596), (106, 216), (486, 493), (126, 145), (128, 147), (130, 149), (132, 151), (385, 386), (416, 418), (450, 451), (488, 489), (125, 144), (127, 146), (129, 148), (131, 150), (133, 152), (134, 153), (135, 154), (136, 155), (137, 156), (138, 157), (139, 158), (140, 159), (370, 371), (400, 401), (434, 435), (469, 470), (506, 507), (523, 524), (541, 542), (556, 557), (576, 577), (591, 592), (611, 612), (631, 632), (142, 161), (417, 452), (718, 721), (762, 765), (810, 831), (828, 882), (903, 906), (1196, 1251), (1198, 1253), (1201, 1256), (1204, 1259), (1208, 1263), (735, 738), (779, 782), (798, 801), (812, 851), (815, 875), (848, 885), (872, 887), (889, 890), (920, 923), (939, 942), (962, 965), (981, 984), (987, 1003), (1000, 1008), (1197, 1252), (1199, 1254), (1200, 1255), (1202, 1257), (1203, 1258), (1205, 1260), (1206, 1261), (1207, 1262), (1209, 1264), (1210, 1265), (1211, 1266), (1212, 1267), (1213, 1268), (1214, 1269), (167, 239), (558, 616), (169, 244), (559, 618), (12, 35), (171, 241), (172, 242), (525, 599), (560, 617), (25, 50), (33, 16), (36, 43), (235, 237), (598, 529), (49, 40), (27, 61), (63, 32), (267, 286), (269, 288), (271, 290), (273, 292), (391, 392), (424, 426), (458, 459), (496, 497), (266, 285), (268, 287), (270, 289), (272, 291), (274, 293), (275, 294), (276, 295), (277, 296), (278, 297), (279, 298), (280, 299), (281, 300), (376, 377), (406, 407), (440, 441), (477, 478), (512, 513), (531, 532), (547, 548), (566, 567), (582, 583), (601, 602), (621, 622), (637, 638), (283, 302), (425, 460), (309, 347), (311, 349), (313, 351), (315, 353), (393, 395), (427, 429), (461, 463), (499, 501), (308, 346), (310, 348), (312, 350), (314, 352), (316, 354), (317, 355), (318, 356), (319, 357), (320, 358), (321, 359), (322, 360), (323, 361), (378, 380), (408, 410), (442, 444), (480, 482), (514, 516), (533, 536), (549, 551), (568, 571), (584, 586), (603, 605), (623, 625), (639, 641), (21, 0), (37, 1), (54, 42), (325, 363), (534, 606), (31, 17), (19, 29), (5, 44), (20, 34), (344, 365), (570, 626), (46, 15), (9, 55), (38, 58), (7, 8), (41, 59), (56, 39), (28, 18), (26, 10), (51, 13), (62, 30), (45, 14)]
private def rename := permuteBits swaps
private def orbitMask (Z : ℕ) : ℕ := if Z = 0 then (pack64 [16384, 68719484928, 0x8c0000302100, 0x42000000080000]) else (pack64 [262148, 0x4440004000000000, 71565376, 0x400000000000011])
private def inputs (Z : ℕ) := rawP.map (fun w => w &&& mz Z)
private lemma inputSet {Z w : Nat} : w ∈ inputs Z ↔ w ∈ WZ [] Z := by
  simp only [inputs, List.mem_map, WZ, Set.mem_setOf_eq, rawL, List.map_nil, List.append_nil]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem renameFacts {Z : ℕ} (region : Z = 0 ∨ Z = 1) :
    rename 0 = 0 ∧ rename (mz Z) = mz Z ∧ rename (tz Z) = tz Z := by
  rcases region with rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inputsClosed {Z : ℕ} (region : Z = 0 ∨ Z = 1) :
    (inputs Z).all (fun w => (inputs Z).contains (rename w)) = true := by
  rcases region with rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbitHits {Z : ℕ} (region : Z = 0 ∨ Z = 1) :
    (inputs Z).all (fun a => (inputs Z).all fun b => a == b ||
      hb (orbitMask Z) (a+b) || (rename a + rename b < a+b)) = true := by
  rcases region with rfl | rfl <;> decide +kernel

private lemma rename_mem {Z w : Nat} (region : Z = 0 ∨ Z = 1) (hw : w ∈ WZ [] Z) : rename w ∈ WZ [] Z := by
  apply inputSet.mp
  simpa using List.all_eq_true.mp (inputsClosed region) w (inputSet.mpr hw)

private lemma selectedPair {Z a b : Nat} (region : Z = 0 ∨ Z = 1)
    (ha : a ∈ WZ [] Z) (hb' : b ∈ WZ [] Z) (hne : a ≠ b) :
    hb (orbitMask Z) (a+b) = true ∨ rename a + rename b < a+b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (orbitHits region) a (inputSet.mpr ha)) b (inputSet.mpr hb')
  simpa [hne] using h

private lemma orbitLeast {Z k t : Nat} (region : Z = 0 ∨ Z = 1) {S : Finset Nat} (hS : (S : Set Nat) ⊆ C (mz Z) (WZ [] Z))
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ U : Finset Nat, (U : Set Nat) ⊆ C (mz Z) (WZ [] Z) ∧ Live Z0 (mz Z) (tz Z) k t U ∧
      RankedChoice (RZ [] Z) (mz Z) (tz Z) k t U (fun a b => hb (orbitMask Z) (a+b) = true) := by
  classical
  have raw {w : Nat} : RZ [] Z w ≠ 0 ↔ w ∈ WZ [] Z := by
    change w ∈ {x | RZ [] Z x ≠ 0} ↔ _
    rw [RZ_set]
  have minimal {U : Finset Nat} (hU : (U : Set Nat) ⊆ C (mz Z) (WZ [] Z)) :
      ∀ q < k, ¬Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x | RZ [] Z x ≠ 0} ∪ (U : Set Nat))) := by
    intro q hq hs
    apply hmin q hq (hs.mono le_rfl ?_)
    rintro x ((hx|hx)|hx)
    · exact Or.inl (raw.mp hx)
    · exact hU hx
    · exact Or.inr hx
  rcases front (RZ_R2 [] Z) hl (minimal hS) with done | ⟨j,d,a,b,V,hk,ha,hb',g,rest⟩
  · exact ⟨S,hS,hl,Or.inl done⟩
  let P (r : Nat) := ∃ U : Finset Nat, (U : Set Nat) ⊆ C (mz Z) (WZ [] Z) ∧ RawFirst (RZ [] Z) (mz Z) (tz Z) k t U r
  have ex : ∃ r, P r := ⟨rawPairKey a b, S,hS,j,d,a,b,V,hk,ha,hb',g,rest,rfl⟩
  clear hk ha hb' g rest j d a b V
  obtain ⟨U,hU,j,d,a,b,V,rfl,ha,hb',gate,tail,eq⟩ := Nat.find_spec ex
  have next {A B : Finset Nat} {x y : Nat} (hA : (A : Set Nat) ⊆ C (mz Z) (WZ [] Z))
      (hx : RZ [] Z x ≠ 0) (hy : RZ [] Z y ≠ 0) (g : Bi Z0 d x y A B) :
      ∀ r, RawFirst (RZ [] Z) (mz Z) (tz Z) j t B r → Nat.find ex ≤ r := by
    intro r later
    exact Nat.find_min' ex ⟨A,hA,liftRawFirst hx hy g (minimal hA) later⟩
  rcases selectedPair region (raw.mp ha) (raw.mp hb') gate.1 with ok | smaller
  · exact ⟨U,hU,gate.live tail,Or.inr ⟨j,d,a,b,V,rfl,ha,hb',gate,tail,eq ▸ next hU ha hb' gate,ok⟩⟩
  · obtain ⟨r0,rm,rt⟩ := renameFacts region
    have imageOK : (U.image rename : Set Nat) ⊆ C (mz Z) (WZ [] Z) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rcases hU hy with hy | hy
      · exact Or.inl (rename_mem region hy)
      · rcases hy with h0 | hM
        · exact Or.inr (Or.inl (by simpa [h0] using r0))
        · exact Or.inr (Or.inr (by simpa [Set.mem_singleton_iff.mp hM] using rm))
    have hx := raw.mpr (rename_mem region (raw.mp ha))
    have hy := raw.mpr (rename_mem region (raw.mp hb'))
    have gr := permute_first swaps gate
    have tr := permute_live swaps rm rt tail
    have imageRank : P (rawPairKey (rename a) (rename b)) :=
      ⟨U.image rename,imageOK,j,d,rename a,rename b,V.image rename,rfl,hx,hy,gr,tr,rfl⟩
    have minimum := Nat.find_min' ex imageRank
    have lower : rawPairKey (rename a) (rename b) < Nat.find ex := by
      simpa only [rawPairKey, ← eq] using smaller
    exact (Nat.not_lt_of_ge minimum lower).elim

private lemma orderedRootByOrbit {Q : List (Nat × Nat)} {Z L k t : Nat} {S : Finset Nat}
    (region : Z = 0 ∨ Z = 1)
    (hp : pOk Z Q = true) (hL : L ≤ 15) (bounds : ∀ e ∈ Q, ImpB [] e.1 e.2 t)
    (hk : k < L) (hS : (S : Set Nat) ⊆ C (mz Z) (WZ [] Z))
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)))
    (run : ∀ r ∈ startingRanks (avl (PZ Q) (mz Z) (rawL [])), rankedCheck [] Q Z (L-1) t (orbitMask Z) r = false) : False := by
  obtain ⟨U,hU,live,chosen⟩ := orbitLeast region hS hl hmin
  exact imp_of_ranked_live (Or.inl rfl) hp hL bounds hk hU live hmin chosen run

structure Snapshot where
  blue : Bool
  fuel : Nat
  gates : Nat
  negs : Nat
  budget : Nat
  wires : List W
  deriving DecidableEq

noncomputable def evalSnap (l m g K rank : Nat) (s : Snapshot) : Bool :=
  if s.blue then rankedLook rank l m g K s.fuel s.gates s.negs s.budget s.wires
  else look l m g s.fuel s.gates s.negs s.budget s.wires

private lemma evalSnap_rank_irrelevant (l m g K left right : ℕ) (state : Snapshot)
    (unranked : state.blue = false) : evalSnap l m g K left state = evalSnap l m g K right state := by
  simp only [evalSnap, unranked, Bool.false_eq_true, if_false]

noncomputable def saved (l m g K rank : Nat) (cache : List Snapshot) (blue : Bool)
    (fuel k t z : Nat) (v : List W) : Bool :=
  let s := Snapshot.mk blue fuel k t z v
  if s ∈ cache then false else evalSnap l m g K rank s

lemma saved_ok (l m g K rank : Nat) (cache : List Snapshot)
    (h : ∀ s ∈ cache, evalSnap l m g K rank s = false) :
    saved l m g K rank cache = fun blue fuel k t z v => evalSnap l m g K rank ⟨blue,fuel,k,t,z,v⟩ := by
  funext blue fuel k t z v
  unfold saved
  dsimp only
  split
  · exact (h _ (by assumption)).symm
  · rfl

noncomputable def checkChildren (l m g K rank : Nat) (cache : List Snapshot) (s : Snapshot) : Bool :=
  let recurse := saved l m g K rank cache
  match s.fuel with
  | 0 => true
  | j+1 =>
    let k := s.gates
    let t := s.negs
    let z := s.budget
    let v := s.wires
    Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      if s.blue then
        Bool.rec (motive := fun _ => Bool) (mv (recurse false K) l m g k t z v y) true
          (node (recurse true j (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (rankedPairs rank))
      else mv (recurse false j) l m g k t z v y)) true (Nat.ble v.length 1)

lemma children_ok (l m g K rank : Nat) (cache : List Snapshot) (s : Snapshot)
    (h : ∀ e ∈ cache, evalSnap l m g K rank e = false) :
    evalSnap l m g K rank s = checkChildren l m g K rank cache s := by
  unfold checkChildren
  rw [saved_ok _ _ _ _ _ _ h]
  rcases s with ⟨b,j,k,t,z,v⟩
  cases b <;> cases j <;> rfl

noncomputable def checkFront (Q : List (ℕ × ℕ)) (Z K t H rank : Nat) (cache : List Snapshot) : Bool :=
  let l := lz Z
  let m := mz Z
  let P := PZ Q
  let g := pL (Q.map fun _ => 16)
  let B := pL (Q.map fun e => 16 + (K - e.2))
  let p := pwr [] Z
  let recurse := saved l m g K rank cache
  let top (z : Nat) (v : List W) := Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ K) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (recurse false K) l m g K t z v y) (Nat.beq rank 0)) true
      (node (recurse true K (Nat.sub K 1) t) (pos t) l m g (Nat.sub (Nat.sub K t) y) v.length z v (matchingPairs H rank)))) true (Nat.ble v.length 1)
  anySub (pos t) l (avl P m (rawL [])) 0 (fun v =>
    Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (child top g (fun h => h v) (Nat.sub B (sumc v))) (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v))

lemma front_eq (Q : List (ℕ × ℕ)) (Z K t H rank : Nat) (cache : List Snapshot)
    (h : ∀ s ∈ cache, evalSnap (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K rank s = false) :
    rankedCheck [] Q Z K t H rank = checkFront Q Z K t H rank cache := by
  simp only [rankedCheck, frc_eq, st_eq, checkFront, rankedStart, rankedTop]
  rw [saved_ok _ _ _ _ _ _ h]
  rfl
private def ordR0 := 0
private def ordR1 := terraCert27
private def ordR2 := terraCert23
private def ordR3 := terraCert29
private def ordR4 := terraCert19
private def ordR5 := terraCert22
private def ordR6 := terraCert26
private def ordR7 := terraCert18
private def ordR8 := terraCert13
private def ordR9 := terraCert6
private def ordR10 := terraCert24
private def ordR11 := terraCert4
private def ordR12 := terraCert8
private def ordR13 := terraCert12
private def ordR14 := terraCert5
private def ordR15 := terraCert16
private def ordR16 := terraCert14
private def ordR17 := terraCert15
private def ordR18 := terraCert17
private def ordR19 := terraCert32
private def ordR20 := terraCert30
private def ordR21 := terraCert35
private def ordR22 := terraCert9
private def ordR23 := terraCert10
private def ordR24 := terraCert11
private def ordR25 := terraCert7
private def ordR26 := terraCert20
private def ordR27 := terraCert33
private def ordR28 := terraCert36
private def ordRs : List ℕ := [ordR0, ordR1, ordR2, ordR3, ordR4, ordR5, ordR6, ordR7, ordR8, ordR9, ordR10, ordR11, ordR12, ordR13, ordR14, ordR15, ordR16, ordR17, ordR18, ordR19, ordR20, ordR21, ordR22, ordR23, ordR24, ordR25, ordR26, ordR27, ordR28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR0Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR1Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR2Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR3Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR4Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR5Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR6Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR7Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR8Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR9Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR10Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR11Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR12Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR13Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR14Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR15Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR16Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR17Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR18Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR19Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR20Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR21Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR22Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR23Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR24Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR25Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR26Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR27Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordR28Checked : rankedCheck [] rt 0 12 0 (orbitMask 0) ordR28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordRsCover : (startingRanks (avl (PZ rt) (mz 0) (rawL []))).all (fun key => ordRs.contains key) = true := by decide +kernel
private theorem ordChecked : ∀ key ∈ startingRanks (avl (PZ rt) (mz 0) (rawL [])),
    rankedCheck [] rt 0 12 0 (orbitMask 0) key = false := by
  intro key member
  have known : key ∈ ordRs := by simpa using List.all_eq_true.mp ordRsCover key member
  simp only [ordRs, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordR0Checked
  · exact ordR1Checked
  · exact ordR2Checked
  · exact ordR3Checked
  · exact ordR4Checked
  · exact ordR5Checked
  · exact ordR6Checked
  · exact ordR7Checked
  · exact ordR8Checked
  · exact ordR9Checked
  · exact ordR10Checked
  · exact ordR11Checked
  · exact ordR12Checked
  · exact ordR13Checked
  · exact ordR14Checked
  · exact ordR15Checked
  · exact ordR16Checked
  · exact ordR17Checked
  · exact ordR18Checked
  · exact ordR19Checked
  · exact ordR20Checked
  · exact ordR21Checked
  · exact ordR22Checked
  · exact ordR23Checked
  · exact ordR24Checked
  · exact ordR25Checked
  · exact ordR26Checked
  · exact ordR27Checked
  · exact ordR28Checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordinaryOneNot : chk [] rt 0 12 1 FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordinaryRest : okT [] rt 0 13 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = true := by decide +kernel
lemma ordinaryLowerFromChecks
    (monotone : ∀ key ∈ startingRanks (avl (PZ rt) (mz 0) (rawL [])),
      rankedCheck [] rt 0 12 0 (orbitMask 0) key = false)
    (oneNot : chk [] rt 0 12 1 FF 1 = false)
    (moreNot : okT [] rt 0 13 [2,3,4,5,6,7,8,9,10,11,12] = true) : Imp [] 0 13 := by
  intro q short solution
  classical
  let possible : ∃ q, Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := ⟨q, solution⟩
  have shortest : Nat.find possible < 13 := lt_of_le_of_lt (Nat.find_min' possible solution) short
  obtain ⟨k, hk, t, S, subset, live⟩ := (Nat.find_spec possible).live
  have minimal : ∀ n < k, ¬ Sol Z0 (mz 0) (tz 0) n (C (mz 0) (WZ [] 0)) := by
    intro n smaller hs
    exact Nat.find_min possible (by omega) hs
  by_cases zero : t = 0
  · subst t
    exact orderedRootByOrbit (L := 13) (Or.inl rfl) root_p (by norm_num) (fun e he => (ir e he).toB 0)
      (by omega) subset live minimal monotone
  have tSmall : t < 13 := by
    have contained : C (mz 0) (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0) := by
      rintro x (xS | constant)
      · exact subset xS
      · exact Or.inr constant
    have structural : Min Z0 (mz 0) (tz 0) k t S :=
      ⟨live, fun n smaller hs => minimal n smaller (hs.mono le_rfl contained)⟩
    have bound := structural.size.2
    omega
  have decision : chk [] rt 0 12 t FF 1 = false := by
    by_cases single : t = 1
    · simpa only [single] using oneNot
    have member : t ∈ ([2,3,4,5,6,7,8,9,10,11,12] : List ℕ) := by
      interval_cases t <;> simp_all
    have checked := List.all_eq_true.mp moreNot t member
    simpa only [Bool.not_eq_true'] using checked
  exact imp_of_live (L := 13) (Or.inl rfl) root_p (by norm_num) (fun e he => (ir e he).toB t)
    (by omega) subset live minimal (Or.inr (one decision))

lemma iroot : Imp [] 0 13 := ordinaryLowerFromChecks ordChecked ordinaryOneNot ordinaryRest
lemma one1 {Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk [] Q Z K t FF 1 = false) :
    ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
theorem impB_one_parts {Q : List (ℕ × ℕ)} {Z L : ℕ} (hp : pOk Z Q = true) (hL : L + 1 ≤ 15) (hA : Imp [] Z L)
    (hI : ∀ e ∈ Q, ImpB [] e.1 e.2 1) (hc : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z L 1 p.1 p.2 = false) : ImpB [] Z (L + 1) 1 := by
  intro q hq hs
  obtain ⟨k, hk, t, ht, S, hS, hl⟩ := hs.live
  by_cases hkt : k + t < L
  · exact hA (k + t) hkt (hl.sol.mono le_rfl hS)
  · obtain rfl : t = 1 := by omega
    obtain rfl : L = k + 1 := by omega
    exact imp_of_live (L := k + 1 + 1) (Or.inl rfl) hp hL hI (by omega) hS hl hA (Or.inr hc)

theorem impB_one {Q : List (ℕ × ℕ)} {Z L : ℕ} (hp : pOk Z Q = true) (hL : L + 1 ≤ 15) (hA : Imp [] Z L)
    (hI : ∀ e ∈ Q, ImpB [] e.1 e.2 1) (hc : chk [] Q Z L 1 FF 1 = false) : ImpB [] Z (L + 1) 1 :=
  impB_one_parts hp hL hA hI (one1 hc)
def up (B T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  T.map fun e => (e.1, bif B.any (fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2) then e.2 + 1 else e.2)
lemma up_imp {B T : List (ℕ × ℕ)} (hB : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1) (hT : ∀ e ∈ T, Imp [] e.1 e.2) :
    ∀ e ∈ up B T, ImpB [] e.1 e.2 1 := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  change ImpB [] x.1 (bif B.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2 x.2) then x.2 + 1 else x.2) 1
  cases hc : B.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2 x.2) with
  | false => exact (hT x hx).toB 1
  | true =>
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hc
    rw [Bool.and_eq_true] at hxy
    obtain rfl : y = x := Prod.ext (Nat.eq_of_beq_eq_true hxy.1) (Nat.eq_of_beq_eq_true hxy.2)
    exact hB y hy
noncomputable def okB (B A T : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  A.any (fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2) && pOk e.1 (up B (pr T e.1)) && Nat.ble (e.2 + 1) 15 &&
    !chk [] (up B (pr T e.1)) e.1 e.2 1 FF 1
lemma okAllB {B A T U : List (ℕ × ℕ)} (h : U.all (okB B A T) = true) (hB : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1)
    (hA : ∀ e ∈ A, Imp [] e.1 e.2) (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, ImpB [] e.1 (e.2 + 1) 1 := by
  intro e he
  have h := List.all_eq_true.1 h e he
  simp only [okB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨x, hx, hx1, hx2⟩, hp⟩, hL⟩, hc⟩ := h
  obtain rfl : x = e := Prod.ext (Nat.eq_of_beq_eq_true hx1) (Nat.eq_of_beq_eq_true hx2)
  exact impB_one hp (Nat.le_of_ble_eq_true hL) (hA x hx) (up_imp hB fun y hy => hT y (List.mem_of_mem_filter hy)) hc
lemma apB {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, ImpB [] e.1 (e.2 + 1) 1) (hb : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1) :
    ∀ e ∈ A ++ B, ImpB [] e.1 (e.2 + 1) 1 := fun e he => (List.mem_append.1 he).elim (ha e) (hb e)
def rb3 : List (ℕ × ℕ) := [(7, 5), (11, 5), (19, 5), (35, 5), (67, 4), (13, 5), (21, 5), (37, 5), (69, 4), (25, 5), (41, 5), (73, 4), (49, 5), (81, 4), (97, 4), (14, 5), (22, 7), (38, 5), (70, 5), (26, 5), (42, 5), (74, 3), (50, 5), (82, 5), (98, 4), (28, 5), (44, 5), (76, 4), (52, 5), (84, 5), (100, 3), (56, 3), (88, 2), (104, 3), (112, 2)]
def rb2 : List (ℕ × ℕ) := [(3, 7), (5, 7), (9, 7), (17, 7), (33, 7), (65, 7), (6, 8), (10, 6), (18, 8), (34, 7), (66, 6), (12, 7), (20, 8), (36, 6), (68, 6), (24, 6), (40, 6), (72, 5), (48, 6), (80, 6), (96, 5)]
def remainingOneNotEntries : List (ℕ × ℕ) := [(2, 10), (4, 10), (8, 8), (16, 9), (32, 8), (64, 9)]
def rb1 : List (ℕ × ℕ) := (1, 11) :: remainingOneNotEntries
def rtp : List (ℕ × ℕ) := up (rb1 ++ rb2 ++ rb3) rt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3 : rb3.all (okB [] rt3 []) = true := by decide +kernel
lemma j3 : ∀ e ∈ rb3, ImpB [] e.1 (e.2 + 1) 1 := okAllB b3 (by simp) i3 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2 : rb2.all (okB rb3 rt2 rt3) = true := by decide +kernel
lemma j2 : ∀ e ∈ rb2, ImpB [] e.1 (e.2 + 1) 1 := okAllB b2 j3 i2 i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem oneNotOtherRestrictions : remainingOneNotEntries.all (okB (rb2 ++ rb3) rt1 (rt2 ++ rt3)) = true := by decide +kernel
def firstVertexPrior : List (ℕ × ℕ) := up (rb2 ++ rb3) (pr (rt2 ++ rt3) 1)
private def firstR1 := (pack64 [532391936, 0x7eeec00001, 0xf6d0000000000000, 0x9400128202, 0x501004a000940000, 0x2009402009400, 0x8080250004a0, 0x18004a000000, 0, 0x8a0088a008320114, 0x10a402280a56404, 0x500000018d900000, 0x450000001140000, 0x450000000000040, 0x23fd540000000, 0x20400000c7faa8, 0x3011feaa0000, 0x30000000000, 0x43422105820609a4])
private def firstR2 := (pack64 [0x7eeda0001fbba8fb, 0x6800003f77600000, 0xfb68000000000000, 0x1aa08354206, 0xa8080d5001aa0000, 0x20201aa0101aa00, 0x110406a800d50, 0x1400d5000000, 0, 0xcd20ccd20c79219a, 0x459ea43348b5d486, 0x69000001ced40000, 0x6690000019a4000, 0x66900000100004f, 0xf5511feaa0000000, 0xd04bfd5463fd54, 0x3208ff550000, 0x301feaa0000, 0x82c210a58e430b6a])
private def firstR3 := (pack64 [0xfddb40001fbba9f6, 0xd000000000000000, 0, 0x2c01058020b, 0x160002c00000, 0x40202c00002c000, 0x1a000b0001600, 0x100160000000, 1, 0x1041110410c04220, 0x8a33084410c64508, 0x8200000210180000, 0x882000002208000, 0x88200000200005f, 0xeaa0000000000000, 0x18057faa8000000, 0x340000000000, 0x303fd540000, 0xc24200459a800d30])
private def firstR4 := (pack64 [0x3f7cd0000, 0xfddd400, 0x7eeec00000, 0xfb6800003eda0000, 0x4452808a5111, 0x4a10229404528000, 0x11445284045280, 0x408114a02294, 0x100229400000, 0, 0x65a0665a46e9a0cb, 0x40c5b419685abc83, 0x2d0000016b740000, 0x32d000000cb4000, 0x32d080000000020, 0x21feaa3fd5400, 0x16280000c3fd54, 0x1a10ff551fea, 0xa0000301feaa0000, 0x62c211254e060842])
private def firstR5 := (pack64 [0x3f7cd0000, 0x7eeda0000fddd4fb, 0x6800003f77600000, 0x3eda0000, 0x456888ad1115, 0xa2082b4405688000, 0x211456883056880, 0xd0415a202b44, 0xc02b4400000, 0, 0xa8c0aa8c4b30c151, 0x855a182a306b2d05, 0x46000001acb80000, 0x546000001518000, 0x54608000100002f, 0xf551000003fd5400, 0xc633fd54600000, 0x1c0800001fea, 0xa0000303fd540000, 0xa24200c55a430a08])
private def firstR6 := (pack64 [0x7ef9a0000, 0, 0x7eeec00000, 0x7db40000, 0x881101022020, 0x4410408808110000, 0x20881106081100, 0x8204404088, 0x80408800000, 0, 0x4140441485a14082, 0x8081281050101502, 0xa00000149580000, 0x20a000000828000, 0x20a100000000000, 0x2000007faa800, 0xc100000c00000, 0x41000003fd5, 0x40000303fd540000, 0x824201451a0606e0])
private def firstR7 := (pack64 [0x3f76d000000000, 0x7eeda7db4fddd400, 0x3f77600000, 0xfb68000000000000, 0x109ca09394127, 0x28084e5009ca0000, 0x6a109ca0109ca00, 0xd04272804e50, 0xc04e5000000, 1, 0x46855268149a828d, 0x696d051a0d2ea0a, 0x34000002c7a80000, 0xa340000028d0000, 0xa342000017faaa0, 0x11feaa0000000, 0xe620000063fd54, 0x3211feaa1fea, 0xa000018000000000, 0x832121050a0408ca])
private def firstR8 := (pack64 [0x3f76d000000000, 0xfddb47db4fddd4fb, 0x6800000000000000, 0, 0x10ae0115c012b, 0x800057000ae00000, 0x8a10ae0000ae000, 0x16002b8005700, 0x80570000000, 1, 0x89a5969a18e1a313, 0x4b2b346268e35a8c, 0x4d00000308ec0000, 0xc4d000003134000, 0xc4d2000027faaaf, 0xf550000000000000, 0x1962bfd54000000, 0x3408ff551fea, 0xa0000181feaa0000, 0xc2a110a516410a90])
private def firstR9 := (pack64 [0x3f76d3f7cd0000, 0x7eeda7db40000000, 0x3f77600000, 0x3eda0000, 0x14d8889b11036, 0x22086c440d888000, 0x6b04d88830d8880, 0x904362206c44, 0x406c4400000, 1, 0x2225302253522244, 0x4652444888884289, 0x11000002a58c0000, 0x911000002444000, 0x9112800017faa80, 0x1000003fd5400, 0xdc080000600000, 0x1c10ff553fd5, 0x40000181feaa0000, 0xa2a11124d6040768])
private def firstR10 := (pack64 [0x3f76d3f7cd3eda, 0xfddd400, 0x3f77600000, 0xfb68000000000000, 0x14e4a01c94139, 0x280872500e4a0000, 0x4b14e4a030e4a00, 0x404392807250, 0xc0725000000, 2, 0x51065310651104a2, 0x8a1209441563212, 0x88000004d4c80000, 0x1288000004a20000, 0x12882bfd54000020, 0x11feaa0000000, 0xe64bfd54c7faa8, 0x1808ff550000, 0x18000000000, 0x824211030e4609ec])
private def firstR11 := (pack64 [0x3f76d3f7cd3eda, 0x7eeda0000fddd4fb, 0x6800000000000000, 0, 0x14f6009ec013d, 0x80007b000f600000, 0x6b14f60020f6000, 0xd003d8007b00, 0x807b0000000, 2, 0x9426974269582528, 0x4d3584a50966a294, 0xa1000005160c0000, 0x14a1000005284000, 0x14a12bfd5500002f, 0xf550000000000000, 0x19657faa863fd54, 0x1a0000000000, 0x181feaa0000, 0xc1c200a31a830bb2])
private def firstR12 := (pack64 [0x3f76d7ef9a3eda, 0, 0x3f77600000, 0x3eda0000, 0x1920882411048, 0x2208904412088000, 0x4c0920885120880, 0x4482209044, 0x40904400000, 2, 0x2ca630caa3c8a459, 0x485c948b290b8a91, 0x65000004b2ac0000, 0x1165000004594000, 0x116533fd54000000, 0x1000003fd5400, 0xdc33fd54c3fd54, 0x20800001fea, 0xa0000181feaa0000, 0xa1c20122da46088a])
private def firstR13 := (pack64 [0x7eeda000000000, 0xfddb4fb680000000, 0, 0, 0x213001260004c, 0x980013000000, 0xd40130000130000, 0x12004c0009800, 0x980000000, 2, 0x30a1c3021030406, 0xc236080c1007010, 0x1800000401c00000, 0x1018000004060000, 0x1018400002ff5500, 0, 0x1ac000000000000, 0x3411feaa3fd5, 0x4000000000000000, 0xc3002104920207f0])
private def firstR14 := (pack64 [0x7eeda3f7cd3eda, 0x7eeda7db40000000, 0, 0, 0x257800af0005e, 0xbc0017800000, 0xb50578002178000, 0x9005e000bc00, 0xbc0000000, 3, 0xd8b1cd87179861b, 0xe2db0c36183b818, 0x6c0000060ee00000, 0x186c0000061b0000, 0x186c4bfd557faa80, 0, 0x1ac2bfd5463fd54, 0x1a08ff551fea, 0xa000000000000000, 0xc221110296440912])
private def firstR15 := (pack64 [0x7eeda7ef9a7db4, 0, 0, 0, 0x29c0003800070, 0xe0001c000000, 0x9609c00041c0000, 0x70000e000, 0xe00000000, 4, 0x180c1d80c1f00830, 0x1038010602070020, 0xc00000081c000000, 0x20c0000008300000, 0x20c057faa8000000, 0, 0x1ac57faa8c7faa8, 0, 0, 0xc14201009a860a34])
private def firstR16 := (pack64 [31, 0x6d00000000000000, 0xfddd400, 0x3f77600000, 0xfb68000000000000, 0x104a02094141, 0x28088250104a0000, 0x1104a01104a00, 0x404412808250, 0xc0825000000, 4, 0x250824508219084a, 0x10452109424ab221, 0x28000008a6c80000, 0x21280000084a0000, 0x21282bfd557faacf, 0xf5523fd543fd5400, 0x1020000063fd54, 0x1808ff550000, 0x18000000000, 0x6322212386450cbc])
private def firstR17 := (pack64 [31, 0x6d00000000000000, 0x7eeda0000fddd4fb, 0x6800000000000000, 0, 0x11600a2c0145, 0x80008b0011600000, 0x201116000116000, 0xd00458008b00, 0x808b0000000, 4, 0x68286882866028d0, 0x54d9851a0a5b22a3, 0x41000008e80c0000, 0x2341000008d04000, 0x23412bfd567faadf, 0xeaa11feaa3fd5400, 0xc02bfd54000000, 0x1a0000000000, 0x181feaa0000, 0xa2a210c392820e82])
private def firstR18 := (pack64 [31, 0x6d000003f7cd0000, 0, 0x3f77600000, 0x3eda0000, 0x540882811050, 0x2208a04414088000, 0x10540883140880, 0x450220a044, 0x40a04400000, 4, 0xa8020ac0d0a801, 0x500095002a000aa0, 0x500000884ac0000, 0x2005000008014000, 0x200533fd557faaaf, 0xf5521feaa7faa800, 0x6080000600000, 0x20800001fea, 0xa0000181feaa0000, 0x82a2114352450b5a])
private def firstR19 := (pack64 [31, 0x6d3f76d000000000, 0x7eeda7db40000000, 0, 0, 0x119800b300066, 0xcc0019800000, 0x6a0198000198000, 0x90066000cc00, 0xcc0000000, 4, 0xe18cee188e8189c3, 0x15d1b13862783827, 0xc000009e0e00000, 0x270c000009c30000, 0x270c4bfd56ff552f, 0xf5511feaa3fd5400, 0xd6000000000000, 0x1a08ff551fea, 0xa000000000000000, 0xa30121230e430be2])
private def firstR20 := (pack64 [31, 0x6d3f76d3f7cd3eda, 0, 0, 0, 0x15e0003c00078, 0xf0001e000000, 0x4b05e00021e0000, 0x78000f000, 0xf00000000, 5, 0xec0deec0def80bd8, 0x17dc017b02fb802f, 0x6000000bee000000, 0x2f6000000bd80000, 0x2f6057faa97faaaf, 0xf5511feaa3fd5400, 0xd62bfd5463fd54, 0, 0, 0xa222112112850d04])
private def firstR21 := (pack64 [62, 0xda00000000000000, 0, 0, 0, 0x200004000080, 0x1000020000000, 0x200000200000, 0x800010000, 68719476736, 7, 0xc00fc000fc000f80, 0x1f8001f003f0003e, 0xfc0000000, 0x3e0000000f800000, 0x3e0057faaaff555f, 0xeaa23fd547faa800, 0, 0, 0, 0x830221418a840fd4])
private def firstRs : List ℕ := [ordR0, firstR1, firstR2, firstR3, firstR4, firstR5, firstR6, firstR7, firstR8, firstR9, firstR10, firstR11, firstR12, firstR13, firstR14, firstR15, firstR16, firstR17, firstR18, firstR19, firstR20, firstR21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR0Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) ordR0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR1Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR2Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR3Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR4Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR5Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR6Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR7Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR8Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR9Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR10Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR11Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR12Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR13Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR14Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR15Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR16Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR17Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR18Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR19Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR20Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstR21Checked : rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) firstR21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstRsCover : (startingRanks (avl (PZ firstVertexPrior) (mz 1) (rawL []))).all (fun key => firstRs.contains key) = true := by decide +kernel
private theorem firstChecked : ∀ key ∈ startingRanks (avl (PZ firstVertexPrior) (mz 1) (rawL [])),
    rankedCheck [] firstVertexPrior 1 11 1 (orbitMask 1) key = false := by
  intro key member
  have known : key ∈ firstRs := by simpa using List.all_eq_true.mp firstRsCover key member
  simp only [firstRs, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact firstR0Checked
  · exact firstR1Checked
  · exact firstR2Checked
  · exact firstR3Checked
  · exact firstR4Checked
  · exact firstR5Checked
  · exact firstR6Checked
  · exact firstR7Checked
  · exact firstR8Checked
  · exact firstR9Checked
  · exact firstR10Checked
  · exact firstR11Checked
  · exact firstR12Checked
  · exact firstR13Checked
  · exact firstR14Checked
  · exact firstR15Checked
  · exact firstR16Checked
  · exact firstR17Checked
  · exact firstR18Checked
  · exact firstR19Checked
  · exact firstR20Checked
  · exact firstR21Checked
private theorem impB_ordered {Q : List (ℕ × ℕ)} {Z L : ℕ} (region : Z = 0 ∨ Z = 1)
    (hp : pOk Z Q = true) (hL : L + 1 ≤ 15) (hA : Imp [] Z L) (hI : ∀ e ∈ Q, ImpB [] e.1 e.2 1)
    (check : ∀ key ∈ startingRanks (avl (PZ Q) (mz Z) (rawL [])),
      rankedCheck [] Q Z L 1 (orbitMask Z) key = false) : ImpB [] Z (L + 1) 1 := by
  intro q hq hs
  obtain ⟨k, hk, t, ht, S, hS, hl⟩ := hs.live
  by_cases hkt : k + t < L
  · exact hA (k + t) hkt (hl.sol.mono le_rfl hS)
  · obtain rfl : t = 1 := by omega
    obtain rfl : L = k + 1 := by omega
    exact orderedRootByOrbit (L := k + 1 + 1) region hp hL hI (by omega) hS hl hA check

theorem firstVertexOneNotBound : ImpB [] 1 12 1 := by
  apply impB_ordered (Q := firstVertexPrior) (L := 11) (Or.inr rfl)
  · decide +kernel
  · decide
  · exact i1 (1, 11) (by decide)
  · exact up_imp (apB j2 j3) fun e he => (apI i2 i3) e (List.mem_of_mem_filter he)
  · exact firstChecked

lemma j1 : ∀ e ∈ rb1, ImpB [] e.1 (e.2 + 1) 1 := by
  intro entry member
  change entry ∈ ((1, 11) :: remainingOneNotEntries) at member
  rcases List.mem_cons.1 member with rfl | remaining
  · exact firstVertexOneNotBound
  · exact okAllB oneNotOtherRestrictions (apB j2 j3) i1 (apI i2 i3) entry remaining
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootp_p : pOk 0 rtp = true := by decide +kernel
private def retR0W0 : W := ⟨terraCert40, terraCert2, 0, terraCert2, 3⟩
private def retR0W1 : W := ⟨terraCert37, terraCert1, 0, terraCert1, 3⟩
private def retR0W2 : W := ⟨((pack64 [0x3ffff800003fff, 0, 0, 0, 0x10a0001400028, 0x50000a000500, 0x4a40a00000a0000, 0xa000000280005000, 0x2800000500028000, 2, 0xe060de0202a041c, 0x81e00838103c010, 0x702058040b0081e0, 0x10702068041c0838, 0x107023fffc000000, 0, 0xd0a3fffc0bfffc, 0x3fffc00000000000, 0, 0x2490050940c0e40b])), terraCert1, 0, terraCert1, 0⟩
private def retR0W3 : W := ⟨terraCert34, terraCert56, 0, terraCert56, 3⟩
private def retR0W4 : W := ⟨terraCert21, terraCert64, 0, terraCert64, 3⟩
private def retR0W5 : W := ⟨terraCert25, terraCert0, 0, terraCert0, 3⟩
private def retR0W6 : W := ⟨terraCert31, terraCert58, 0, terraCert58, 3⟩
private def retR0W7 : W := ⟨terraCert28, terraCert66, 0, terraCert66, 3⟩
private def retR0State0 : Snapshot := ⟨false, 13, 11, 0, ((pack64 [0x5697a5292aca939, 0xcab29ce519ceb2ac, 0xa959529494e739d2, 0x559529294e718ce3, 0x38ce7394a329c610])), [retR0W0, retR0W1, retR0W2, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W8 : W := ⟨((pack64 [0x7ffff000000000ff, 0xfc00000000000000, 0, 0x12008240004, 0x8000090001200090, 0x200012000012000, 0x1200940048000900, 0x480000090004800, 0, 0x8830888308603110, 0x6518c6220c2100c4, 0x4188403108062100, 0xc441884071106220, 0xc44180000100000f, 0xfff0000000000000, 0xc00bfffc000000, 0x28000000000, 0x5fffeffff, 0xc05a60600ce01208])), terraCert0, 0, terraCert0, 0⟩
private def retR0State1 : Snapshot := ⟨false, 13, 11, 0, ((pack64 [0x5e95a56739ca55a, 0x529294e71956b49c, 0xa549ce55a5253ad2, 0x9394a738c69394a3, 0x39ce329ca728c230])), [retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W8, retR0W6, retR0W7]⟩
private def retR0W9 : W := ⟨((pack64 [0x3ffffbfff, 0, 0, 0, 0x460000c00018, 0x300006000300, 0x10460002060008, 0x6000000180003000, 0x1800000300018000, 2, 0xe0200e0607e041c, 0x80e00838103c010, 0x702078040f0081e0, 0x10702078041c0838, 0x10700bfffc000000, 0, 0x2bfffd6bfffd, 0xbfffc00000000000, 0, 0x22b050024c22403])), terraCert1, 0, terraCert1, 0⟩
private def retR0State2 : Snapshot := ⟨false, 13, 11, 0, terraCert50, [retR0W0, retR0W1, retR0W3, retR0W9, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W10 : W := ⟨((pack64 [0xffffeff, 0xfc00000000000000, 0, 0x60000c0101, 0x8000030000600030, 0x1006000006000, 0x600400018000300, 0x180090030001800, 0, 0x8830808308603110, 0x610806220c6303c4, 0x41884071080e2101, 0xc441884071106220, 0xc44180000000002f, 0xfff0000000000000, 0x2bfffc000000, 0, 0x5b5fffeffff, 0x26b012084e82400])), terraCert0, 0, terraCert0, 0⟩
private def retR0State3 : Snapshot := ⟨false, 13, 11, 0, terraCert47, [retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W10, retR0W6, retR0W7]⟩
private def retR0W11 : W := ⟨((pack64 ([31, 0xffbffff800000000, 0x7ffff7ffeffffeff, 0xfdffffbffff7fffe, 0xfffdffffbfff7ffe, 0xfffd19ffeb3ffd67, 0xffaacfff59ffecff, 0xf6a519ffe959ffe5, 0x9ffed5567ffacfff, 0x67ffadacfff67ff8, 1, 0xf1f5ff1f1f81f3e3, 0xe7f1fe7c7cfc3fcf, 0x8f9f87f3f0fe7e1f, 0xcf8f9f87f3e3e7c7, 0xcf8fa000017fffaf] ++ chunkGroup11 ++ [0xeffff5b5fffeffff, 0xfdd4faffdb3ddbfc]))), 0, terraCert1, terraCert1, 0⟩
private def retR0State4 : Snapshot := ⟨false, 13, 11, 0, terraCert50, [retR0W11, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W12 : W := ⟨((pack64 [31, 0xffbffffbffffbfff, 0x7ffff7ffe0000000, 0x1ffffbffff7fffe, 0xfffdffffbfff7ffe, 0xfffd5f9febf3fc7e, 0x7faafcff5f9fefcf, 0xf6b45f9feb5f9fed, 0xf9fe9557e7fafcff, 0x7e7fa4afcff7e7f8, 3, 0x77c77f7c779fc6ef, 0x8ef7f8ddf19cfc1b, 0xbe37bf86f7f0defe, 0x1bbe37bf86ef8ddf, 0x1bbe2bfffd7fff80, 0x55fffebfffdff, 0xfed68000016bfffd, 0xbfffdaaaffff5fff, 0xeffff00000000000, 0xfd94fedf7b17dbff])), 0, terraCert0, terraCert0, 0⟩
private def retR0State5 : Snapshot := ⟨false, 13, 11, 0, terraCert47, [retR0W12, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W13 : W := ⟨((pack64 [31, 0xff80000000000000, 0x7ffff7ffeffffeff, 0xfdffffbffff7fffe, 0xfffdffffbfff7ffe, 0xfffc11ffea3ffd47, 0xffaa8fff51ffe8ff, 0xf20111ffe951ffe5, 0x1ffed5547ffa8fff, 0x47ffada8fff47ff8, 1, 0xf1f1f01f1f01f3e3, 0xe7e1fe7c7cfc3fcf, 0x8f9f87f3f0fe7e1f, 0xcf8f9f87f3e3e7c7, 0xcf8f8000017fffaf, 0xfff55fffebfffdff, 0xfe00000000000000, 0x1aaaffff5fff, 0xeffff5b5fffeffff, 0x11405276923812e4])), 0, terraCert1, terraCert1, 0⟩
private def retR0W14 : W := ⟨((packMore terraCert3 [1, 0xf001f0001f0003e0, 0x7e0007c00fc000f, 0x801f8003f0007e00, 0xf801f8003e007c0, 0xf800000017fffaf, 0xfff55fffebfffdff, 0xfe00000000000000, 0, 0, 0x11405264903802e4])), terraCert2, 0, terraCert2, 0⟩
private def retR0State6 : Snapshot := ⟨false, 13, 11, 0, ((pack64 [0x5275a4e529ca929, 0x4a92a4a52a4a729c, 0xa93952939529494a, 0x539525294e519525, 0x18ce739c2329c630])), [retR0W13, retR0W0, retR0W14, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W15 : W := ⟨((pack64 [31, 0xffbffffbffffbfff, 0x7ffe0000000, 0x1ffffbffff7fffe, 0xfffdffffbfff7ffe, 0xfffd5e9fe3d3fc7a, 0x7faaf4ff5e9fef4f, 0xf4b45e9feb5e9fed, 0xe9fe0157a7faf4ff, 0x7a7fa4af4ff7a7f8, 3, 0x77c7777c779fc6ef, 0x8ae638ddf19cdc1b, 0xbe37bf86f7f0defe, 0x1bbe37bf86ef8ddf, 0x1bbe2bfffc7fff80, 0x55fffebfffdff, 0xfe168000016bfffd, 0xbfffc02affff5fff, 0xeffff00000000000, 0x1c841c8c20178167])), 0, terraCert0, terraCert0, 0⟩
private def retR0W16 : W := ⟨((packMore terraCert3 [3, 0x70077000770006e0, 0xae000dc019c001b, 0x80378006f000de00, 0x1b80378006e00dc0, 0x1b802bfffc7fff80, 0x55fffebfffdff, 0xfe00000000000000, 0, 0, 0x1c80148420168167])), terraCert2, 0, terraCert2, 0⟩
private def retR0State7 : Snapshot := ⟨false, 13, 11, 0, ((pack64 [0x5674a525494a539, 0x527294a9294e7494, 0xa53a5253a52549ca, 0x9294a549465394a5, 0x19ce339c2728c630])), [retR0W15, retR0W0, retR0W16, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR0W17 : W := ⟨((pack64 (chunkGroup8 ++ [0x8030800308003100, 0x6501c6200c6023c4, 0x1880071000e2001, 0xc401880071006200, 0xc40180000100002f, 0xfff0000000000000, 0, 0x1a8000000000, 0x5b5fffeffff, 0x140427292281280]))), terraCert0, 0, terraCert0, 0⟩
private def retR0State8 : Snapshot := ⟨false, 13, 11, 0, ((pack64 [0x56759d2929c653a, 0x4a919525294eb29c, 0x65595255952549d2, 0x538ca929469194a5, 0x38ce339ca328c630])), [retR0W13, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W17, retR0W6, retR0W7]⟩
private def retR0Children : List Snapshot := [retR0State0, retR0State1, retR0State2, retR0State3, retR0State4, retR0State5, retR0State6, retR0State7, retR0State8]
private def retR5 := terraCert22
private def retR5W18 : W := ⟨((pack64 [0x3ffffbffffbfff, 0x7ffff7ffe0000000, 0, 0, 0x14f8009f0003e, 0x7c000f8007c0, 0x6b44f80020f8008, 0xf8009403e0007c00, 0x3e000007c003e000, 3, 0xfc70ffc70ffc61f, 0x8e1ff8c3f183fc18, 0x7e307f860ff0c1fe, 0x187e307f861f8c3f, 0x187e2bfffd7fff80, 0, 0xd6abfffd6bfffd, 0xbfffdaaaffff5fff, 0xeffff00000000000, 0xffbfffdf7fd7ffff])), terraCert60, 0, terraCert60, 0⟩
private def retR5W19 : W := ⟨((pack64 [0x7ffff0000ffffeff, 0xfdffffbffff7fffe, 0xfffc000000000000, 0x17e082fc105, 0xf82a0bf0017e00bf, 0x201017e09417e00, 0x17e0d5505f800bf0, 0x5f82d80bf005f80, 0, 0xcd30ccd30c79319a, 0x659de6334c73b3c6, 0x698e7671cece39d9, 0xc6698c64719a6334, 0xc66980000100002f, 0xfff55fffe0000000, 0xd02bfffd6bfffc, 0x1aaaffff0000, 0x5b5fffeffff, 0xe7fbffffffef7ede])), terraCert71, 0, terraCert71, 0⟩
private def childSnapshot (rank : Nat) (wires : List W) : Snapshot :=
  ⟨true, 12, 11, 1, rank, wires⟩
private def retR5State0 := childSnapshot terraCert42 [retR0W0, retR5W18, retR0W1, retR0W3, retR0W4, retR5W19, retR0W5, retR0W6, retR0W7]
private def retR5W20 : W := ⟨((pack64 (chunkGroup9 ++ [3, 0xfe07ffe07ffe07fc, 0xffe00ff81ffc01f, 0xf03ff807ff00ffe0, 0x1ff03ff807fc0ff8, 0x1ff02bfffd7fffaf, 0xfff55fffebfffdff, 0xfed6abfffd6bfffd, 0xbfffc00000000000, 0, 0xffffffedfdffefff]))), terraCert72, 0, terraCert72, 0⟩
private def retR5State1 := childSnapshot terraCert43 [retR5W20, retR0W0, retR0W1, retR0W3, retR0W4, retR5W19, retR0W5, retR0W6, retR0W7]
private def retR5W21 : W := ⟨((pack64 (chunkGroup3 ++ [3, 0xf507f4507f1907ea, 0xfe520fd41feb31f, 0xa83fb647f6c8fed9, 0x1fa83fa407ea0fd4, 0x1fa82bfffd7fffaf, 0xfff55fffebfffdff, 0xfe102000016bfffc, 0x182affff0000, 0x5b000000000, 0x7ff9fffff7ffefff]))), terraCert62, 0, terraCert62, 0⟩
private def retR5State2 := childSnapshot terraCert49 [retR5W21, retR0W0, retR0W1, retR0W3, retR0W4, retR5W19, retR0W5, retR0W7]
private def retR5W22 : W := ⟨((pack64 (chunkGroup4 ++ [3, 0xf837f8837f6037f0, 0x6ff9c6fe0dff23df, 0xc1bfc077f80eff01, 0xdfc1bfc077f06fe0, 0xdfc1abfffd7fffaf, 0xfff55fffebfffdff, 0xfec02bfffc000000, 0x1a8000000000, 0x5b5fffeffff, 0xfffbf7f7fffeffff]))), terraCert63, 0, terraCert63, 0⟩
private def retR5State3 := childSnapshot terraCert49 [retR5W22, retR0W0, retR0W1, retR0W3, retR0W4, retR5W19, retR0W6, retR0W7]
private def retR5W23 : W := ⟨((pack64 (chunkGroup7 ++ [3, 0xf1c7ff1c7f81c7e3, 0x8ff1f8fc71fc3c1f, 0x8e3f8787f0f0fe1e, 0x1f8e3f8787e38fc7, 0x1f8e2bfffd7fffaf] ++ chunkGroup11 ++ [0xeffff00000000000, 0xfdddfeffffffffff]))), terraCert68, 0, terraCert68, 0⟩
private def retR5State4 := childSnapshot terraCert48 [retR5W23, retR0W0, retR0W1, retR0W3, retR0W4, retR5W19, retR0W5, retR0W6, retR0W7]
private def retR5State5 : Snapshot := ⟨true, 13, 12, 1, ((pack64 [0x5eb6ad6739ca55a, 0x52b39ce71956b4a4, 0xe749ce55a5273ad2, 0x949ce738c69394e3, 0x39ce529ca7294230])), [retR0W0, retR0W1, retR0W3, retR0W4, retR5W19, retR0W5, retR0W6, retR0W7]⟩
private def retR5State5Children : List Snapshot := [retR5State0, retR5State1, retR5State2, retR5State3, retR5State4]
private def retR5Children : List Snapshot := [retR5State5]
private def retR9 := terraCert6
private def retR9W24 : W := ⟨((pack64 (chunkGroup6 ++ [3, 0xf0a7f20a7fd4a7e1, 0x4fe094fc29fc0a9f, 0x853fa567f4acfe04, 0x9f853f9367e14fc2, 0x9f852bfffd7fffaf, 0xfff55fffebfffdff, 0xfe06080001600001, 0x8000022800005fff, 0xe0000585fffe0000, 0xdffffef6fdffffff]))), terraCert67, 0, terraCert67, 0⟩
private def retR9W25 : W := ⟨((pack64 (chunkGroup1 ++ [0xa8b0aa8b4af4b151, 0x6559d62a2c6b2bc5, 0x458d6571acae2505, 0xc5458b53715162a2, 0xc54588000100002f, 0xfff500000bfffc00, 0xc62bfffd600001, 0x80001aa800005fff, 0xe00005b5fffeffff, 0xeb7febf3ffff7ffc]))), ((pack64 [0x21080000800000, 131072, 64, 0])), 0, ((pack64 [0x21080000800000, 131072, 64, 0])), 0⟩
private def retR9State0 := childSnapshot ((pack64 [0x5a95ad6749ce739, 0x4e7294a71952949c, 0xe74a52739ce53a4e, 0x939ce7494a528ca3, 0x29ce539467294610])) [retR9W24, retR0W0, retR0W1, retR0W3, retR9W25, retR0W5, retR0W6, retR0W7]
private def retR9State1 : Snapshot := ⟨true, 13, 12, 1, ((pack64 [0x5eb6ada94a4e749, 0xce9294e71956b4a4, 0xe75a52749ce53ad2, 0x949ce9494a728ca3, 0x39ce5394a7294610])), [retR0W0, retR0W1, retR0W3, retR9W25, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR9State1Children : List Snapshot := [retR9State0]
private def retR9Children : List Snapshot := [retR9State1]
private def retR13 := terraCert12
private def retR13W26 : W := ⟨((pack64 [0x3ffff800000000, 0x7ffff7ffeffffeff, 0xfc00000000000000, 0, 0x109e0093c0127, 0x80004f0009e004f0, 0x6a509e00009e000, 0x9e00d40278004f00, 0x27800904f0027800, 1, 0x89f58f9f18e1f313, 0xe719fe627ce33fcc, 0x4f9847f308fe611f, 0xcc4f9847f313e627, 0xcc4fa000017fffaf, 0xfff0000000000000, 0xd6abfffc000000, 0x1aaaffff5fff, 0xeffff5b5fffeffff, 0xfffffbffdffdfffc])), terraCert59, 0, terraCert59, 0⟩
private def retR13State0 := childSnapshot terraCert51 [retR5W20, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13State1 := childSnapshot terraCert46 [retR0W0, retR5W18, retR0W1, retR13W26, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13State2 := childSnapshot terraCert44 [retR5W22, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W6, retR0W7]
private def retR13State3 := childSnapshot terraCert44 [retR5W23, retR0W0, retR0W1, retR13W26, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W27 : W := ⟨((pack64 [0x800088000600010, 0x18000200030000, 0x4000400008000100, 0x40004000100020, 0x40000000000000, 0, 0xc02bfffc000000, 0, 0, 0xe23ba1014dc06c18])), terraCert55, 0, terraCert55, 0⟩
private def retR13State4 := childSnapshot terraCert45 [retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W6, retR0W7, retR13W27]
private def retR13State5 := childSnapshot ((pack64 [0x56739d65394a349, 0x4e728ce919527394, 0xa34a4e54a4e54a4a, 0x72946748c6738ca5, 0x29ca339c6718c630])) [retR5W22, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13State6 := childSnapshot ((pack64 [0x529495651a4a349, 0x46b28d2709d271a4, 0xa359ca759ca74a4a, 0x349469384a9284e5, 0x3946539ca5094630])) [retR0W0, retR5W18, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W28 : W := ⟨((pack64 [0x3ffffbffffbfff, 0, 0x1ffffbffff00000, 0x1ffffbfff0000, 0x14e1981c33038, 0x662870cc4e19870c, 0xc4b44e198b0e198c, 0xe1980143866270cc, 0x386624270cc38660, 2, 0x2ea62fea62fea45d, 0x485e948ba90bca91, 0x75257d64afac85e4, 0x9175237b645d48ba, 0x91752bfffc000000, 0x500000bfffc00, 0xd6abfffd6bfffd, 0xbfffc22800005fff, 0xe0000585fffe0000, 0xefffadfbfddfff7f])), terraCert70, 0, terraCert70, 0⟩
private def retR13State7 := childSnapshot ((pack64 [0x56959d672a4a539, 0x46918ce5095292a4, 0xa559ce7494a53a4e, 0x5494a938ca7184a3, 0x394a5394a5194610])) [retR0W0, retR13W28, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W29 : W := ⟨((pack64 (chunkGroup5 ++ [0x8e368fe368fe351c, 0x6d1fc6a38d63e3d4, 0x71a878750f0ea1e1, 0xd471a878751c6a38, 0xd471abfffd00002f, 0xfff0000000000000, 0xd6abfffd6bfffd, 0xbfffda8000000000, 0x5b5fffeffff, 0xefffeffbffefff9b]))), terraCert57, 0, terraCert57, 0⟩
private def retR13State8 := childSnapshot ((pack64 [0x5674956729c6349, 0xca918d271952929c, 0x6359ce559ce54a4e, 0x538c6938c6928ca5, 0x394a339ca518c630])) [retR0W0, retR13W29, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W30 : W := ⟨((pack64 [2, 0x6000060000400, 0x800008001000010, 0x20000400008000, 0x1000200004000800, 0x10002bfffc000000, 0, 0, 0, 0, 0x4c99248065c6ed0b])), terraCert52, 0, terraCert52, 0⟩
private def retR13State9 := childSnapshot ((pack64 [0x527395231946538, 0xc67194a519ce5194, 0x65394e7394e749c6, 0x328ca528ca518ce5, 0x18ca539c23194630])) [retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W30]
private def retR13State10 := childSnapshot ((pack64 [0x527395271946139, 0xc671852518ce9194, 0x61594e3594e349ce, 0x328c2928c2918c65, 0x38ca139ca3184630])) [retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR13State11 := childSnapshot ((pack64 [0x52939d6329ce348, 0xca938ce909d2529c, 0xe34a4a74a4a74a46, 0x539c67484a7384e5, 0x29c6539c67094630])) [retR5W23, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13State12 := childSnapshot terraCert48 [retR5W21, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13State13 := childSnapshot ((pack64 [0x5694a56539ce538, 0xca728ca70952739c, 0xe54a4e739ca53a4a, 0x739ca748ca5284a3, 0x29ca539467194610])) [retR9W24, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W31 : W := ⟨((pack64 (chunkGroup2 ++ [0x4f064ff064ff049e, 0x89f2093c153f312, 0x78267e44cfc899f9, 0x1278247c049e093c, 0x12782bfffc000020, 0x55fffe0000000, 0xd6abfffd6bfffd, 0xbfffd82affff0000, 0x5b000000000, 0xefbfbf9fffcfeddf]))), terraCert65, 0, terraCert65, 0⟩
private def retR13State14 := childSnapshot terraCert42 [retR0W0, retR13W31, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W32 : W := ⟨((pack64 [0x3ffffbffffbfff, 0x7ffff7ffeffffeff, 0xfc00000000000000, 0, 0x14fe009fc013f, 0x80007f000fe007f0, 0x6b54fe0020fe008, 0xfe00d403f8007f00, 0x3f800907f003f800, 3, 0x8ff78fff78fff71f, 0xef1ffee3fde3ffdc, 0x7fb87ff70ffee1ff, 0xdc7fb87ff71fee3f, 0xdc7fabfffd7fffaf, 0xfff0000000000000, 0xd6abfffd6bfffd, 0xbfffdaaaffff5fff, 0xeffff5b5fffeffff, 0xffffffffffffffff])), ((pack64 [0x8000000000, 0, 0, 0, 0])), 0, ((pack64 [0x8000000000, 0, 0, 0, 0])), 0⟩
private def retR13State15 : Snapshot := ⟨false, 13, 11, 1, ((pack64 [0x569495672a4a349, 0xcab28d2719d292a4, 0xa359ce759ce74a4e, 0x54946938ca928ce5, 0x394a539ca5194630])), [retR0W0, retR13W32, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR13State16 : Snapshot := ⟨false, 13, 11, 1, terraCert46, [retR0W0, retR13W32, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR13W33 : W := ⟨((pack64 (chunkGroup0 ++ [0x21e52f1e52d5e243, 0xc651fc4878883e89, 0xf1527e2a4fc441e, 0x890f1317e243c487, 0x890f2800017fff80, 0x500000bfffc00, 0xd6880001600001, 0x80001aaaffff5fff, 0xeffff585fffe0000, 0xfffffaffff1fdbfc]))), terraCert73, 0, terraCert73, 0⟩
private def retR13State17 := childSnapshot ((pack64 [0x5ab5a5a73a4e549, 0x4a928ce7095693a4, 0xe55a4e749ca53ace, 0x749ca948ca7284a3, 0x39ca5394a7194610])) [retR0W0, retR0W1, retR13W33, retR13W26, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR13W34 : W := ⟨((pack64 [31, 0xffbffff800000000, 0x7ffff7ffeffffeff, 0xfc00000000000000, 0, 0x119e00b3c0167, 0x8000cf0019e00cf0, 0x6a519e00019e001, 0x9e00d4067800cf00, 0x6780090cf0067800, 3, 0xf9f7ff9f7fe1f7f3, 0xeff9fefe7dff3fdf, 0xcfbfc7f7f8feff1f, 0xdfcfbfc7f7f3efe7, 0xdfcfabfffd7fffaf, 0xfff55fffebfffdff, 0xfed6abfffc000000, 0x1aaaffff5fff, 0xeffff5b5fffeffff, 0xffffffffffffffff])), ((pack64 [0x100000000000, 0, 0, 0, 0])), 0, ((pack64 [0x100000000000, 0, 0, 0, 0])), 0⟩
private def retR13State18 : Snapshot := ⟨false, 13, 11, 1, ((pack64 [0x56939d6539ce349, 0x4e938ce919d2739c, 0xe34a4e74a4e74a4a, 0x739c6748ca738ce5, 0x29ca539c67194630])), [retR13W34, retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR13State19 : Snapshot := ⟨true, 13, 12, 1, ((pack64 [0x5ab5a5a73a4e559, 0xceb3952919d693a4, 0xe55a4e75a4e74ace, 0x749ca948ca938ce5, 0x39ca539ca7194630])), [retR0W0, retR0W1, retR13W26, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR13State19Children : List Snapshot := [retR13State0, retR13State1, retR13State2, retR13State3, retR13State4, retR13State5, retR13State6, retR13State7, retR13State8, retR13State9, retR13State10, retR13State11, retR13State12, retR13State13, retR13State14, retR13State15, retR13State16, retR13State17, retR13State18]
private def retR13Children : List Snapshot := [retR13State19]
private def retR17 := terraCert15
private def retR17State0 := childSnapshot terraCert38 [retR0W0, retR13W29, retR0W3, retR0W4, retR0W6, retR0W7, retR13W27]
private def retR17State1 := childSnapshot terraCert51 [retR5W23, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State2 := childSnapshot terraCert39 [retR5W22, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W6, retR0W7]
private def retR17State3 := childSnapshot terraCert39 [retR5W20, retR0W0, retR13W29, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State4 := childSnapshot ((pack64 [0x527595271a46539, 0xc6b1952519ce91a4, 0x65594e7594e749ce, 0x348ca928ca918ce5, 0x38ca539ca3194630])) [retR0W0, retR5W18, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State5 := childSnapshot ((pack64 [0x52559ce729c6729, 0xca919ce529ca929c, 0x674952749527494e, 0x538ce7294a7194e5, 0x28ce539c63294630])) [retR5W20, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State6 := childSnapshot ((pack64 [0x56549d273946539, 0xce7194e7294e9394, 0x6549d2549d2549ce, 0x728ca739467294a5, 0x294e339c6528c630])) [retR5W22, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State7 := childSnapshot ((pack64 [0x5675a52739ca729, 0x4a7194a5194e939c, 0xa749d27394e539ce, 0x7394e7394a518ca3, 0x294e539465294610])) [retR9W24, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State9 := childSnapshot ((pack64 [0x525494e9194232a, 0x46708d2328cab194, 0x2358d2358d234952, 0x3284691942909465, 0x384e139ca1284630])) [retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17State10 := childSnapshot terraCert43 [retR5W21, retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR17State11 : Snapshot := ⟨true, 13, 12, 1, ((pack64 [0x5a96a5693a4a74a, 0x4eb29d2729d2b3a4, 0xa759d2759d274a52, 0x7494e9394a9294e5, 0x394e539ca5294630])), [retR0W0, retR13W29, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR17State11Children : List Snapshot := [retR17State0, retR17State1, retR17State2, retR17State3, retR17State4, retR17State5, retR17State6, retR17State7, retR13State16, retR17State9, retR17State10]
private def retR17State12 := childSnapshot ((pack64 [0x4e739ce5194a329, 0x46728ce5194a7194, 0xa3494e5494e5494a, 0x32946728c6718ca5, 0x28ca339c6318c630])) [retR5W23, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17State13 := childSnapshot terraCert45 [retR0W0, retR5W18, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17State14 := childSnapshot ((pack64 [0x4e7494e709c6329, 0xc2918d23194a909c, 0x6358ce558ce5494e, 0x138c6918c6908ca5, 0x384a339ca118c630])) [retR0W0, retR5W18, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17State15 := childSnapshot ((pack64 [0x52539ce728c6329, 0xca518ce528ca928c, 0x634952349523494e, 0x518c672942719465, 0x28ce139c63284630])) [retR5W22, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17W35 : W := ⟨((packMore terraCert3 [3, 0xf807f8807f6007f0, 0xff800fe01ff001f, 0xc03fc007f800ff00, 0x1fc03fc007f00fe0, 0x1fc02bfffd7fffaf, 0xfff55fffebfffdff, 0xfec02bfffc000000, 0, 0, 0xfffbf7e5fdfeefff])), terraCert61, 0, terraCert61, 0⟩
private def retR17State16 : Snapshot := ⟨false, 13, 11, 1, ((pack64 [0x5274a4e7294a529, 0xca7294e5294a9294, 0xa54952549525494e, 0x5294a729467194a5, 0x28ce339c6328c630])), [retR17W35, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR17W36 : W := ⟨((pack64 (chunkGroup10 ++ [0x1a5019a501665034, 0xa03a4a0694074540, 0xd284ecd0191213b3, 0x40d282dad034a069, 0x40d2800000000000, 0x44000080001ff, 0xfec0abfffd080001, 0xbfffc0a200004000, 0xffff4340000ffff, 0xfe7fef5d7ffcfc1d]))), terraCert69, 0, terraCert69, 0⟩
private def retR17State17 : Snapshot := ⟨false, 13, 11, 1, terraCert38, [retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR17W36]⟩
private def retR17State18 := childSnapshot ((pack64 [0x4e549ca71946519, 0xc67194e329469194, 0x6548d2548d2548ce, 0x328ca719467094a5, 0x284e339c6128c630])) [retR5W20, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]
private def retR17State19 : Snapshot := ⟨false, 13, 11, 1, terraCert38, [retR17W35, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR17State20 : Snapshot := ⟨true, 13, 12, 1, terraCert38, [retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR13W27]⟩
private def retR17State20Children : List Snapshot := [retR17State0, retR17State12, retR17State13, retR17State14, retR17State15, retR17State16, retR17State9, retR17State17, retR17State18, retR17State19]
private def retR17Children : List Snapshot := [retR17State11, retR17State20]
private def retR24 := terraCert11
private def retR24W37 : W := ⟨((pack64 [0x8000800008000100, 0x500002000600004, 0x8000100002000, 0x400080001000200, 0x40000000100002f, 0xfff0000000000000, 0, 0, 0, 0x41596260d5e86e88])), terraCert53, 0, terraCert53, 0⟩
private def retR24State0 := childSnapshot ((pack64 [0x5695a52549ca539, 0x529294a9294e749c, 0xa53a5253a52549ca, 0x9394a549465394a5, 0x19ce339c2728c630])) [retR5W22, retR0W1, retR0W3, retR0W4, retR0W6, retR0W7, retR24W37]
private def retR24State1 := childSnapshot terraCert39 [retR5W20, retR5W22, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR24State2 := childSnapshot ((pack64 [0x5254a4e5394a729, 0x4e729ca729ca7394, 0xa739d2739d27494a, 0x7294e5394a5294e5, 0x194e539c25294630])) [retR5W20, retR5W22, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]
private def retR24W38 : W := ⟨((pack64 [2, 0x806088060600410, 0x818008201030010, 0x4020400408008100, 0x1040204004100820, 0x10402bfffc000000, 0, 0xc02bfffc000000, 0, 0, 0xeebba5816dc6ed1b])), terraCert54, 0, terraCert54, 0⟩
private def retR24State3 : Snapshot := ⟨false, 13, 11, 1, ((pack64 [0x52539ce728c6729, 0xca519ce529ca928c, 0x674952749527494e, 0x518ce7294a7194e5, 0x28ce539c63294630])), [retR5W22, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7, retR24W38]⟩
private def retR24State4 : Snapshot := ⟨true, 13, 12, 1, ((pack64 [0x5a95ad6749ce749, 0xd2939ce929d2949c, 0xe74a5274a5274a4e, 0x939ce7494a7394e5, 0x29ce539c67294630])), [retR5W22, retR0W0, retR0W1, retR0W3, retR0W4, retR0W5, retR0W6, retR0W7]⟩
private def retR24State4Children : List Snapshot := [retR24State0, retR24State1, retR24State2, retR24State3]
private def retR24Children : List Snapshot := [retR24State4]
private def retRs : List ℕ := [ordR0, ordR1, ordR2, ordR3, ordR4, retR5, ordR6, ordR7, ordR8, retR9, ordR10, ordR11, ordR12, retR13, ordR14, ordR15, ordR16, retR17, ordR18, ordR19, ordR20, ordR21, ordR22, ordR23, retR24, ordR25, ordR26, ordR27, ordR28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State2Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State3Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State4Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State5Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State6Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State7Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0State8Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 ordR0 retR0State8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR0Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR0 = false := by
  rw [front_eq _ _ _ _ _ _ retR0Children (by
    intro state member
    simp only [retR0Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact retR0State0Checked
    · exact retR0State1Checked
    · exact retR0State2Checked
    · exact retR0State3Checked
    · exact retR0State4Checked
    · exact retR0State5Checked
    · exact retR0State6Checked
    · exact retR0State7Checked
    · exact retR0State8Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR1Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR2Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR3Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR4Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State2Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State3Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State4Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5State5Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR5 retR5State5 = false := by
  rw [children_ok _ _ _ _ _ retR5State5Children _ (by
    intro state member
    simp only [retR5State5Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact retR5State0Checked
    · exact retR5State1Checked
    · exact retR5State2Checked
    · exact retR5State3Checked
    · exact retR5State4Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR5Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) retR5 = false := by
  rw [front_eq _ _ _ _ _ _ retR5Children (by
    intro state member
    simp only [retR5Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    · exact retR5State5Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR6Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR7Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR8Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR9State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR9 retR9State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR9State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR9 retR9State1 = false := by
  rw [children_ok _ _ _ _ _ retR9State1Children _ (by
    intro state member
    simp only [retR9State1Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    · exact retR9State0Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR9Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) retR9 = false := by
  rw [front_eq _ _ _ _ _ _ retR9Children (by
    intro state member
    simp only [retR9Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    · exact retR9State1Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR10Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR11Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR12Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State2Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State3Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State4Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State5Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State6Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State7Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State8Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State9Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State10Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State11Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State12Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State13Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State14Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State15Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State16Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State17Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State18Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13State19Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR13 retR13State19 = false := by
  rw [children_ok _ _ _ _ _ retR13State19Children _ (by
    intro state member
    simp only [retR13State19Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact retR13State0Checked
    · exact retR13State1Checked
    · exact retR13State2Checked
    · exact retR13State3Checked
    · exact retR13State4Checked
    · exact retR13State5Checked
    · exact retR13State6Checked
    · exact retR13State7Checked
    · exact retR13State8Checked
    · exact retR13State9Checked
    · exact retR13State10Checked
    · exact retR13State11Checked
    · exact retR13State12Checked
    · exact retR13State13Checked
    · exact retR13State14Checked
    · exact retR13State15Checked
    · exact retR13State16Checked
    · exact retR13State17Checked
    · exact retR13State18Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR13Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) retR13 = false := by
  rw [front_eq _ _ _ _ _ _ retR13Children (by
    intro state member
    simp only [retR13Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    · exact retR13State19Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR14Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR15Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR16Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State2Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State3Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State4Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State5Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State6Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State7Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State9Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State10Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State11Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State11 = false := by
  rw [children_ok _ _ _ _ _ retR17State11Children _ (by
    intro state member
    simp only [retR17State11Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact retR17State0Checked
    · exact retR17State1Checked
    · exact retR17State2Checked
    · exact retR17State3Checked
    · exact retR17State4Checked
    · exact retR17State5Checked
    · exact retR17State6Checked
    · exact retR17State7Checked
    · exact (evalSnap_rank_irrelevant (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13
        retR17 retR13 retR13State16 rfl).trans
        retR13State16Checked
    · exact retR17State9Checked
    · exact retR17State10Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State12Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State13Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State14Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State15Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State16Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State17Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State18Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State19Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17State20Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR17 retR17State20 = false := by
  rw [children_ok _ _ _ _ _ retR17State20Children _ (by
    intro state member
    simp only [retR17State20Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact retR17State0Checked
    · exact retR17State12Checked
    · exact retR17State13Checked
    · exact retR17State14Checked
    · exact retR17State15Checked
    · exact retR17State16Checked
    · exact retR17State9Checked
    · exact retR17State17Checked
    · exact retR17State18Checked
    · exact retR17State19Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR17Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) retR17 = false := by
  rw [front_eq _ _ _ _ _ _ retR17Children (by
    intro state member
    simp only [retR17Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact retR17State11Checked
    · exact retR17State20Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR18Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR19Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR20Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR21Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR22Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR23Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24State0Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR24 retR24State0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24State1Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR24 retR24State1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24State2Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR24 retR24State2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24State3Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR24 retR24State3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24State4Checked : evalSnap (lz 0) (mz 0) (pL (rtp.map fun _ => 16)) 13 retR24 retR24State4 = false := by
  rw [children_ok _ _ _ _ _ retR24State4Children _ (by
    intro state member
    simp only [retR24State4Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact retR24State0Checked
    · exact retR24State1Checked
    · exact retR24State2Checked
    · exact retR24State3Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR24Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) retR24 = false := by
  rw [front_eq _ _ _ _ _ _ retR24Children (by
    intro state member
    simp only [retR24Children, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    · exact retR24State4Checked)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR25Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR26Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR27Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retR28Checked : rankedCheck [] rtp 0 13 1 (orbitMask 0) ordR28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem retRsCover : (startingRanks (avl (PZ rtp) (mz 0) (rawL []))).all (fun key => retRs.contains key) = true := by decide +kernel
private theorem retChecked : ∀ key ∈ startingRanks (avl (PZ rtp) (mz 0) (rawL [])),
    rankedCheck [] rtp 0 13 1 (orbitMask 0) key = false := by
  intro key member
  have known : key ∈ retRs := by simpa using List.all_eq_true.mp retRsCover key member
  simp only [retRs, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact retR0Checked
  · exact retR1Checked
  · exact retR2Checked
  · exact retR3Checked
  · exact retR4Checked
  · exact retR5Checked
  · exact retR6Checked
  · exact retR7Checked
  · exact retR8Checked
  · exact retR9Checked
  · exact retR10Checked
  · exact retR11Checked
  · exact retR12Checked
  · exact retR13Checked
  · exact retR14Checked
  · exact retR15Checked
  · exact retR16Checked
  · exact retR17Checked
  · exact retR18Checked
  · exact retR19Checked
  · exact retR20Checked
  · exact retR21Checked
  · exact retR22Checked
  · exact retR23Checked
  · exact retR24Checked
  · exact retR25Checked
  · exact retR26Checked
  · exact retR27Checked
  · exact retR28Checked
lemma iroot_one {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 13 1 S) : False :=
  orderedRootByOrbit (L := 14) (Or.inl rfl) rootp_p (by norm_num) (up_imp (apB (apB j1 j2) j3) ir) (by omega)
    hS hl (fun q hq => iroot q hq) retChecked

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 7 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)
def EF : ℕ := ((((((((((((((rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0)) ||| (rawP.getD 0 0 &&& rawP.getD 4 0)) ||| (rawP.getD 1 0 &&& rawP.getD 4 0)) ||| (rawP.getD 2 0 &&& rawP.getD 4 0)) ||| (rawP.getD 0 0 &&& rawP.getD 5 0)) ||| (rawP.getD 2 0 &&& rawP.getD 5 0)) ||| (rawP.getD 3 0 &&& rawP.getD 5 0)) ||| (rawP.getD 0 0 &&& rawP.getD 6 0)) ||| (rawP.getD 1 0 &&& rawP.getD 6 0)) ||| (rawP.getD 2 0 &&& rawP.getD 6 0)) ||| (rawP.getD 3 0 &&& rawP.getD 6 0)) ||| (rawP.getD 4 0 &&& rawP.getD 6 0)) ||| (rawP.getD 5 0 &&& rawP.getD 6 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 7 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 7 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 7 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 7 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 7 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

lemma ex_live0 {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ k ≤ gs.length, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k 0 S0 := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact ⟨0, le_rfl, {w.getD i 0}, by simpa using getD_mem hw h0 i, .stop⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have rd := fun i => getD_mem hw h0 i
    obtain ⟨k, hk, S1, hS1, hl⟩ := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl)
      (Or.inr h0) (Or.inr hm) (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hT
    have hlen : k ≤ (g :: gs).length := by simp; omega
    have stay : gv m w g ∈ S → ∃ k ≤ (g :: gs).length, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k 0 S0 :=
      fun h => ⟨k, hlen, S1, fun x hx => (hS1 hx).elim (fun e => e ▸ h) id, hl⟩
    by_cases hz : gv m w g ∈ S1
    swap
    · exact ⟨k, hlen, S1, fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx)), hl⟩
    have hbi : ∀ (d : Bool) (i j : ℕ), gv m w g = op d (w.getD i 0) (w.getD j 0) →
        ∃ k ≤ (g :: gs).length, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k 0 S0 := by
      intro d i j he
      by_cases hab : w.getD i 0 = w.getD j 0
      · exact stay (by rw [he, hab, op_self]; exact rd j)
      rw [he] at hz hS1
      refine ⟨k + 1, by simp; omega, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op d (w.getD i 0) (w.getD j 0)))), ?_,
        Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
    obtain ⟨hop, -⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only at hop
    rcases hop with rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact hbi false i j rfl
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact hbi true i j rfl

lemma ex_sol_one {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    gs.Pairwise (fun a b => a.op = GateOp.not → b.op ≠ GateOp.not) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length 1 S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hP hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl
    have hnot' : g.op ≠ GateOp.not → ∃ g' ∈ gs, g'.op = GateOp.not := fun hg' => by
      obtain ⟨g', hm', ho⟩ := hnot
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact absurd ho hg'
      · exact ⟨g', hm', ho⟩
    have hbi : ∀ (d : Bool) (i j : ℕ), g.op ≠ GateOp.not → gv m w g = op d (w.getD i 0) (w.getD j 0) →
        Sol Z0 m T ((g :: gs).length - 1) S ∨ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T (g :: gs).length 1 S0 := by
      intro d i j hgn he
      have hn := hnot' hgn
      rcases ih (w ++ [gv m w g]) (insert (gv m w g) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hP.of_cons hn hT with hs | ⟨S1, hS1, hl1⟩
      · rw [he] at hs
        exact Or.inl ((Sol.bi (d := d) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hn ⊢) subset_rfl)
      rw [he] at hS1
      by_cases hz : op d (w.getD i 0) (w.getD j 0) ∈ S1
      · by_cases hab : w.getD i 0 = w.getD j 0
        · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
          exact Or.inl (hl1.sol.mono (by cases gs <;> simp at hn ⊢) hsub)
        · refine Or.inr ⟨insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op d (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
          intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
      · exact Or.inl (hl1.sol.mono (by cases gs <;> simp at hn ⊢) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    obtain ⟨hop, -⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ => exact hbi false i j (by simp) rfl
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ => exact hbi true i j (by simp) rfl
    · have hfree : ∀ b ∈ gs, (b.op = GateOp.and ∨ b.op = GateOp.or) ∧ b.inputs.length ≤ 2 := fun b hb => by
        obtain ⟨ho, hl⟩ := hgs b hb
        have hn : b.op ≠ GateOp.not := List.rel_of_pairwise_cons hP hb rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
        exact ⟨ho.elim Or.inl fun h => h.elim Or.inr fun h => absurd h hn, hl⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        obtain ⟨k, hk, S1, hS1, hl1⟩ := ex_live0 m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hfree hT
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) 1 (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [Finset.insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact Or.inr ⟨_, hsub, hlu⟩
          · exact Or.inl (hlu.sol.mono (by simp; omega) hsub)
        · exact Or.inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_one (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩)
    (hP : gates.Pairwise (fun a b => a.op = GateOp.not → b.op ≠ GateOp.not)) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length 1 S0 := by
  let row : ℕ → Fin 7 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_one (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hP hnot ⟨o, hout⟩

def gateIsNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

theorem notPairwise {gates : List Gate} :
    gates.countP gateIsNot ≤ 1 →
    gates.Pairwise (fun a b => a.op = GateOp.not → b.op ≠ GateOp.not) := by
  induction gates with
  | nil => simp
  | cons g rest ih =>
    intro count
    have tailCount : rest.countP gateIsNot ≤ 1 := by
      have expanded := count
      rw [List.countP_cons] at expanded
      omega
    refine List.pairwise_cons.mpr ⟨?_, ih tailCount⟩
    intro a ha gIsNot aIsNot
    have tailPositive : 0 < rest.countP gateIsNot :=
      List.countP_pos_iff.mpr ⟨a, ha, by simp [gateIsNot, aIsNot]⟩
    have marked : gateIsNot g := by simp [gateIsNot, gIsNot]
    rw [List.countP_cons_of_pos marked] at count
    omega

theorem sevenFloor (base : Imp [] 0 13) (D : Circuit) (legal : FanInTwo D)
    (computes : ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = f x) :
    13 ≤ D.gates.length := by
  by_contra! short
  exact base D.gates.length short (bridge D legal computes)

theorem sevenWithNotFloor (base : Imp [] 0 13)
    (one : ∀ {S : Finset ℕ}, (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0) →
      Live Z0 (mz 0) (tz 0) 13 1 S → False)
    (D : Circuit) (legal : FanInTwo D)
    (computes : ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = f x)
    (count : D.gates.countP gateIsNot = 1) :
    14 ≤ D.gates.length := by
  obtain ⟨gates, output⟩ := D
  change gates.countP gateIsNot = 1 at count
  change 14 ≤ gates.length
  have atLeast : 13 ≤ gates.length := sevenFloor base ⟨gates, output⟩ legal computes
  by_contra! short
  have size : gates.length = 13 := by omega
  have unique := notPairwise (gates := gates) (by omega : gates.countP gateIsNot ≤ 1)
  have pos : 0 < gates.countP gateIsNot := by omega
  obtain ⟨g, hg, hnot⟩ := List.countP_pos_iff.mp pos
  have present : ∃ g ∈ gates, g.op = GateOp.not := by
    refine ⟨g, hg, ?_⟩
    cases g with
    | mk op inputs => cases op <;> simp_all [gateIsNot]
  rcases bridge_one gates output legal unique present computes with smaller | ⟨S, subset, live⟩
  · exact base (gates.length - 1) (by omega) smaller
  · rw [size] at live
    exact one subset live

end Core

end CofactorCertificate

namespace PNP59677TwinPivot

abbrev Row := Fin 8 → Bool

def graph (x : Row) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 3 && x 4) ||
  (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) ||
  (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) ||
  (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) ||
  (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def otherTwin (i : Fin 8) : Fin 8 := if i = 0 then 3 else 0

def OutsideTwins (x y : Row) : Prop := ∀ j, j ≠ 0 → j ≠ 3 → x j = y j

private theorem pivot_rows : ∀ (i : Fin 8), (i = 0 ∨ i = 3) → ∀ (x : Row), graph x = false →
    ∃ b : Bool, let y := Function.update x (otherTwin i) b
      graph (Function.update y i false) = false ∧ graph (Function.update y i true) = true := by
  decide +kernel

private theorem unchanged_outside (i : Fin 8) (which : i = 0 ∨ i = 3) (x : Row) (b a : Bool) :
    OutsideTwins x (Function.update (Function.update x (otherTwin i) b) i a) := by
  intro j j0 j3
  rcases which with rfl | rfl <;> simp [otherTwin, j0, j3]

theorem early_reader_partner_implies_graph (i : Fin 8) (which : i = 0 ∨ i = 3)
    (u : Row → Bool) (body : Row → Bool → Bool)
    (partnerIndep : ∀ x y, OutsideTwins x y → u x = u y)
    (readerOnly : ∀ x b, body (Function.update x i false) b = body (Function.update x i true) b)
    (computes : ∀ x, body x (x i || u x) = graph x) :
    ∀ x, u x = true → graph x = true := by
  intro x accept
  cases neg : graph x with
  | true => rfl
  | false =>
    obtain ⟨b,hl,hh⟩ := pivot_rows i which x neg
    let y := Function.update x (otherTwin i) b
    have leftHit : u (Function.update y i false) = true :=
      (partnerIndep x _ (unchanged_outside i which x b false)).symm.trans accept
    have rightHit : u (Function.update y i true) = true :=
      (partnerIndep x _ (unchanged_outside i which x b true)).symm.trans accept
    have low := computes (Function.update y i false)
    have high := computes (Function.update y i true)
    change graph (Function.update y i false) = false at hl
    change graph (Function.update y i true) = true at hh
    rw [hl] at low
    rw [hh] at high
    simp only [leftHit, rightHit, Bool.or_true] at low high
    exact (Bool.false_ne_true (low.symm.trans ((readerOnly y true).trans high))).elim

theorem shared_OR_cannot_be_the_only_reader (body : Row → Bool → Bool)
    (outsideOnly : ∀ x y b, OutsideTwins x y → body x b = body y b) :
    ¬ ∀ x, body x (x 0 || x 3) = graph x := by
  intro h
  let one : Row := fun i => decide (i = 0)
  let two : Row := fun i => decide (i = 0 ∨ i = 3)
  have agreement : OutsideTwins one two := by
    intro j j0 j3
    simp [one,two,j0,j3]
  have low : graph one = false := by decide +kernel
  have high : graph two = true := by decide +kernel
  have a : (one 0 || one 3) = true := by decide +kernel
  have b : (two 0 || two 3) = true := by decide +kernel
  exact Bool.false_ne_true (((h one).trans low).symm.trans ((by rw [a,b]; exact outsideOnly one two true agreement :
    body one (one 0 || one 3) = body two (two 0 || two 3)).trans ((h two).trans high)))

end PNP59677TwinPivot

namespace PNP59677Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

end Restrict

namespace MarkedRestriction

open CircuitProof Restrict

private def emission (n : Nat) (acc : List Stat × List Gate) (g : Gate) : Option Gate :=
  (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1

def erasedBinary (n : Nat) (acc : List Stat × List Gate) (g : Gate) : Bool :=
  !isNotGate g.op && (emission n acc g).isNone

def erasedCount (n : Nat) : List Gate → List Stat × List Gate → Nat
  | [], _ => 0
  | g :: gs, acc => (erasedBinary n acc g).toNat + erasedCount n gs (elimStep n acc g)

private theorem step_binary_count (n : Nat) (acc : List Stat × List Gate) (g : Gate) :
    nonNotCount (elimStep n acc g).2 + (erasedBinary n acc g).toNat =
      nonNotCount acc.2 + (!isNotGate g.op).toNat := by
  change nonNotCount (acc.2 ++ (emission n acc g).toList) + (erasedBinary n acc g).toNat = _
  cases h : emission n acc g with
  | none => simp [erasedBinary,h]
  | some new =>
    have same : new.op = g.op := simplify_same_op g.op _ _ new (by
      change new ∈ emission n acc g
      simp [h])
    cases nonNot : isNotGate g.op <;> simp [erasedBinary,h,nonNotCount,same,nonNot,List.countP_append]

theorem elim_binary_count (n : Nat) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 + erasedCount n gs acc =
      nonNotCount acc.2 + nonNotCount gs := by
  induction gs generalizing acc with
  | nil => simp [elim,erasedCount,nonNotCount]
  | cons g gs ih =>
    have step := step_binary_count n acc g
    have tail := ih (elimStep n acc g)
    have count : nonNotCount (g :: gs) = nonNotCount gs + (!isNotGate g.op).toNat := by
      cases h : isNotGate g.op <;> simp [nonNotCount, List.countP_cons, h] <;> omega
    change nonNotCount (elim n gs (elimStep n acc g)).2 +
      ((erasedBinary n acc g).toNat + erasedCount n gs (elimStep n acc g)) = _
    rw [count]
    omega

private theorem count_append (n : Nat) (A B : List Gate) (acc : List Stat × List Gate) :
    erasedCount n (A ++ B) acc = erasedCount n A acc + erasedCount n B (elim n A acc) := by
  induction A generalizing acc with
  | nil => simp [erasedCount,elim]
  | cons g A ih =>
    change (erasedBinary n acc g).toNat + erasedCount n (A ++ B) (elimStep n acc g) =
      ((erasedBinary n acc g).toNat + erasedCount n A (elimStep n acc g)) +
        erasedCount n B (elim n A (elimStep n acc g))
    rw [ih,Nat.add_assoc]

private theorem elim_split (n : Nat) (A B : List Gate) (acc : List Stat × List Gate) :
    elim n (A ++ B) acc = elim n B (elim n A acc) := by
  simp [elim,List.foldl_append]

private theorem count_head (n : Nat) (g : Gate) (B : List Gate) (acc : List Stat × List Gate)
    (erased : erasedBinary n acc g = true) :
    erasedCount n (g :: B) acc = 1 + erasedCount n B (elimStep n acc g) := by
  simp [erasedCount,erased]

theorem restrict_counted {n m : Nat} (C : Circuit) (fan : FanInTwo C) (s₀ : Fin n → Stat)
    (valid : ∀ i, Stat.Valid m (s₀ i)) (f : (Fin m → Bool) → Bool)
    (eval : ∀ y : Fin m → Bool, C.eval (List.ofFn fun i => Stat.val (List.ofFn y) (s₀ i)) = f y)
    (varies : ∃ y z, f y ≠ f z) :
    ∃ D : Circuit, FanInTwo D ∧ opCount isNotGate D.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount D.gates + erasedCount m C.gates (List.ofFn s₀, []) = nonNotCount C.gates ∧
      ∀ y : Fin m → Bool, D.eval (List.ofFn y) = f y := by
  obtain ⟨clean, semantics⟩ := restrict_sem C.gates fan s₀ valid
  let result := elim m C.gates (List.ofFn s₀,[])
  have equivalent (y : Fin m → Bool) :
      Stat.val (wiresFrom result.2 (List.ofFn y)) (result.1.getD C.output (Sum.inl false)) = f y :=
    (semantics y C.output).trans (eval y)
  cases ht : result.1.getD C.output (Sum.inl false) with
  | inl fixed =>
    obtain ⟨y,z,different⟩ := varies
    have hy : fixed = f y := by simpa only [ht,Stat.val] using equivalent y
    have hz : fixed = f z := by simpa only [ht,Stat.val] using equivalent z
    exact (different (hy.symm.trans hz)).elim
  | inr out =>
    refine ⟨⟨result.2,out⟩, clean_fan m _ _ clean, ?_, ?_, ?_⟩
    · simpa [result,opCount] using elim_opCount_le isNotGate m C.gates (List.ofFn s₀,[])
    · simpa [result,nonNotCount] using elim_binary_count m C.gates (List.ofFn s₀,[])
    · intro y
      change (wiresFrom result.2 (List.ofFn y)).getD out false = f y
      simpa only [ht,Stat.val] using equivalent y

end MarkedRestriction

namespace MarkedRestriction

open CircuitProof Restrict

private theorem binary_emission_inputs (op : GateOp) (hop : op = .and ∨ op = .or)
    (m : Nat) (ins : List Stat) (someGate : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at someGate ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at someGate ⊢

theorem erased_reading_constant (n : Nat) (acc : List Stat × List Gate) (g : Gate)
    (binary : g.op = .and ∨ g.op = .or) (pin : Nat) (reads : pin ∈ g.inputs) (c : Bool)
    (constant : acc.1.getD pin (Sum.inl false) = Sum.inl c) : erasedBinary n acc g = true := by
  have drop : emission n acc g = none := by
    by_contra retain
    obtain ⟨a,b,h⟩ := binary_emission_inputs g.op binary (n+acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) retain
    have inList : Sum.inl c ∈ g.inputs.map (fun i => acc.1.getD i (Sum.inl false)) :=
      List.mem_map.mpr ⟨pin,reads,constant⟩
    rw [h] at inList
    simp at inList
  rcases binary with and | or <;> simp [erasedBinary,drop,and,or,isNotGate]

theorem zero_after_and (n : Nat) (acc : List Stat × List Gate) (a b : Nat)
    (zero : acc.1.getD a (Sum.inl false) = Sum.inl false ∨
      acc.1.getD b (Sum.inl false) = Sum.inl false) :
    (elimStep n acc ⟨.and,[a,b]⟩).1.getD acc.1.length (Sum.inl false) = Sum.inl false := by
  change (acc.1 ++ [(simpAnd (n+acc.2.length)
    [acc.1.getD a (Sum.inl false),acc.1.getD b (Sum.inl false)]).2]).getD
      acc.1.length (Sum.inl false) = _
  rw [getD_snoc_eq]
  rcases zero with za | zb
  · rw [za]; cases acc.1.getD b (Sum.inl false) <;> simp [simpAnd]
  · rw [zb]; cases acc.1.getD a (Sum.inl false) <;> simp [simpAnd]

theorem inverted_constant (n : Nat) (acc : List Stat × List Gate) (a : Nat) (rest : List Nat)
    (c : Bool) (fixed : acc.1.getD a (Sum.inl false) = Sum.inl c) :
    (elimStep n acc ⟨.not,a :: rest⟩).1.getD acc.1.length (Sum.inl false) = Sum.inl (!c) := by
  change (acc.1 ++ [(simpNot (n+acc.2.length) ((acc.1.getD a (Sum.inl false)) ::
    rest.map (fun i => acc.1.getD i (Sum.inl false)))).2]).getD acc.1.length (Sum.inl false) = _
  rw [getD_snoc_eq,fixed]
  rfl

theorem previous_status (n : Nat) (acc : List Stat × List Gate) (gs : List Gate) (p : Nat)
    (old : p < acc.1.length) :
    (elim n gs acc).1.getD p (Sum.inl false) = acc.1.getD p (Sum.inl false) := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    change (elim n gs (elimStep n acc g)).1.getD p (Sum.inl false) = _
    rw [ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact List.getD_append _ _ _ _ old

end MarkedRestriction

namespace TwinPinBound

open CircuitProof MarkedRestriction PNP59677TwinPivot

def baseGraph (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) ||
  (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) ||
  (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)

private def stats (i : Fin 8) : Fin 8 → Stat :=
  if i = 0 then ![.inl false,.inr 1,.inr 2,.inr 0,.inr 3,.inr 4,.inr 5,.inr 6]
  else ![.inr 0,.inr 1,.inr 2,.inl false,.inr 3,.inr 4,.inr 5,.inr 6]

private theorem exactPins : ∀ (i : Fin 8), i = 0 ∨ i = 3 → ∀ y : Fin 7 → Bool,
    graph (fun j => Stat.val (List.ofFn y) (stats i j)) = baseGraph y := by
  decide +kernel

private theorem statValid (i : Fin 8) : ∀ j : Fin 8, Stat.Valid 7 (stats i j) := by
  intro j
  by_cases hi : i = 0 <;> fin_cases j <;> norm_num [stats,hi,Stat.Valid]

private theorem pinValue (i : Fin 8) (which : i = 0 ∨ i = 3) :
    (List.ofFn (stats i)).getD i.val (Sum.inl false) = Sum.inl false := by
  rcases which with rfl | rfl <;> decide +kernel

private theorem split_count (gs : List Gate) : gs.length = opCount isNotGate gs + nonNotCount gs :=
  List.length_eq_countP_add_countP (fun g : Gate => isNotGate g.op) (l:=gs)

def CofactorFloor : Prop := ∀ D : Circuit, FanInTwo D →
  (∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = baseGraph x) →
  opCount isNotGate D.gates ≤ 1 → 13 ≤ nonNotCount D.gates

theorem binary_floor_of_total_floors
    (base : ∀ D : Circuit, FanInTwo D →
      (∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = baseGraph x) → 13 ≤ D.gates.length)
    (one : ∀ D : Circuit, FanInTwo D →
      (∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = baseGraph x) →
      opCount isNotGate D.gates = 1 → 14 ≤ D.gates.length) : CofactorFloor := by
  intro D fan computes budget
  have count := split_count D.gates
  by_cases h : opCount isNotGate D.gates = 0
  · have lower := base D fan computes
    omega
  · have hg : opCount isNotGate D.gates = 1 := by omega
    have lower := one D fan computes hg
    omega

end TwinPinBound

end PNP59677Restriction

namespace PNP59677TwinPivot

private def edgeList : List ℕ := [0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]
private def edgePredicate (x : Fin 8 → Bool) : Prop :=
  ∃ i < edgeList.length / 2,
    (List.ofFn x).getD (edgeList.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edgeList.getD (2 * i + 1) 0) false = true

private instance (x : Fin 8 → Bool) : Decidable (edgePredicate x) := by
  unfold edgePredicate
  infer_instance

theorem graph_is_leased_predicate : ∀ x : Row, graph x = decide (edgePredicate x) := by
  decide +kernel

end PNP59677TwinPivot

namespace PNP59677Restriction.TwinTrace

open PEqualNP.CircuitLowerBounds CircuitProof PNP59677TwinPivot

def agrees (keep : Nat → Prop) (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, keep i → a.getD i false = b.getD i false

private theorem agrees_snoc (keep : Nat → Prop) (a b : List Bool) (rel : agrees keep a b)
    (v : Bool) : agrees keep (a ++ [v]) (b ++ [v]) := by
  refine ⟨by simp [rel.1],?_⟩
  intro i hkeep
  by_cases h : i = a.length
  · rw [h,getD_snoc_eq,rel.1,getD_snoc_eq]
  · have h' : i ≠ b.length := fun e => h (e.trans rel.1.symm)
    rw [getD_snoc_ne _ _ _ _ h,getD_snoc_ne _ _ _ _ h']
    exact rel.2 i hkeep

theorem agree_after (keep : Nat → Prop) (gs : List Gate) (a b : List Bool)
    (rel : agrees keep a b) (closed : ∀ g ∈ gs, ∀ i ∈ g.inputs, keep i) :
    agrees keep (wiresFrom gs a) (wiresFrom gs b) := by
  induction gs generalizing a b with
  | nil => exact rel
  | cons g tail ih =>
    have vals : (g.inputs.map fun i => a.getD i false) = (g.inputs.map fun i => b.getD i false) :=
      List.map_congr_left (fun i hi => rel.2 i (closed g (by simp) i hi))
    change agrees keep
      (wiresFrom tail (a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]))
      (wiresFrom tail (b ++ [g.op.eval (g.inputs.map fun i => b.getD i false)]))
    rw [vals]
    exact ih _ _ (agrees_snoc keep a b rel _) (fun h hh => closed h (by simp [hh]))

theorem inputAgree (keep : Nat → Prop) (x y : Row)
    (rel : ∀ i : Fin 8, keep i.val → x i = y i) :
    agrees keep (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp,?_⟩
  intro i h
  by_cases hi : i < 8
  · let k : Fin 8 := ⟨i,hi⟩
    have a : (List.ofFn x).getD i false = x k := getD_ofFn 8 x false k
    have b : (List.ofFn y).getD i false = y k := getD_ofFn 8 y false k
    exact a.trans ((rel k h).trans b.symm)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

private theorem get_raw (gs : List Gate) (x : Row) (i : Fin 8) :
    (wiresFrom gs (List.ofFn x)).getD i.val false = x i := by
  obtain ⟨t, eq, _⟩ := wiresFrom_prefix gs (List.ofFn x)
  rw [eq,List.getD_append _ _ _ _ (by simpa using i.isLt)]
  exact getD_ofFn 8 x false i

theorem earliest_reader_dominates (raw : Fin 8) (twin : raw = 0 ∨ raw = 3)
    (pre tail : List Gate) (p o : Nat)
    (oldPrefix : ∀ g ∈ pre, ∀ i ∈ g.inputs, i ≠ 0 ∧ i ≠ 3)
    (oldTail : ∀ g ∈ tail, raw.val ∉ g.inputs)
    (distinctPorts : p ≠ 0 ∧ p ≠ 3) (output : o ≠ raw.val)
    (exactGraph : ∀ x : Row,
      (Circuit.mk (pre ++ ⟨.or,[raw.val,p]⟩ :: tail) o).eval (List.ofFn x) = graph x) :
    ∀ x : Row, (wiresFrom pre (List.ofFn x)).getD p false = true → graph x = true := by
  let u (x : Row) := (wiresFrom pre (List.ofFn x)).getD p false
  let body (x : Row) (b : Bool) := (wiresFrom tail (wiresFrom pre (List.ofFn x) ++ [b])).getD o false
  have independent (x y : Row) (same : OutsideTwins x y) : u x = u y :=
    (agree_after (fun i => i ≠ 0 ∧ i ≠ 3) pre _ _
      (inputAgree _ x y (fun i h => same i (fun e => h.1 (congrArg Fin.val e))
        (fun e => h.2 (congrArg Fin.val e)))) oldPrefix).2 p distinctPorts
  have alone (x : Row) (b : Bool) :
      body (Function.update x raw false) b = body (Function.update x raw true) b := by
    let keep (i : Nat) := i ≠ raw.val
    have same := inputAgree keep (Function.update x raw false) (Function.update x raw true)
      (fun i h => by
        have ne : i ≠ raw := fun e => h (congrArg Fin.val e)
        simp [ne])
    have prefixReads (g : Gate) (hg : g ∈ pre) (i : Nat) (hi : i ∈ g.inputs) : keep i := by
      obtain ⟨h0,h3⟩ := oldPrefix g hg i hi
      rcases twin with h|h <;> simp [keep,h,h0,h3]
    have afterHead := agree_after keep pre _ _ same prefixReads
    have afterGate := agrees_snoc keep _ _ afterHead b
    exact (agree_after keep tail _ _ afterGate (fun g hg i hi e => oldTail g hg (e ▸ hi))).2 o output
  have realized (x : Row) : body x (x raw || u x) = graph x := by
    rw [← exactGraph x]
    change _ = (wiresFrom (pre ++ ⟨.or,[raw.val,p]⟩ :: tail) (List.ofFn x)).getD o false
    rw [wiresFrom_append]
    let w := wiresFrom pre (List.ofFn x)
    change (wiresFrom tail (w ++ [x raw || u x])).getD o false =
      (wiresFrom tail (w ++ [GateOp.or.eval [w.getD raw.val false,w.getD p false]])).getD o false
    rw [get_raw pre x raw]
    simp [GateOp.eval,u,w]
  exact early_reader_partner_implies_graph raw twin u body independent alone realized

theorem common_reader_impossible (pre tail : List Gate) (o : Nat)
    (unread : ∀ g ∈ pre ++ tail, ∀ i ∈ g.inputs, i ≠ 0 ∧ i ≠ 3) (out : o ≠ 0 ∧ o ≠ 3)
    (exactGraph : ∀ x : Row,
      (Circuit.mk (pre ++ ⟨.or,[0,3]⟩ :: tail) o).eval (List.ofFn x) = graph x) : False := by
  let body (x : Row) (b : Bool) := (wiresFrom tail (wiresFrom pre (List.ofFn x) ++ [b])).getD o false
  apply shared_OR_cannot_be_the_only_reader body
  · intro x y b same
    let keep (i : Nat) := i ≠ 0 ∧ i ≠ 3
    have rel := inputAgree keep x y (fun j hj => same j (fun e => hj.1 (congrArg Fin.val e))
      (fun e => hj.2 (congrArg Fin.val e)))
    have after := agree_after keep pre _ _ rel (fun g hg => unread g (by simp [hg]))
    have finish := agree_after keep tail _ _ (agrees_snoc keep _ _ after b) (fun g hg => unread g (by simp [hg]))
    exact finish.2 o out
  · intro x
    rw [← exactGraph x]
    change _ = (wiresFrom (pre ++ ⟨.or,[0,3]⟩ :: tail) (List.ofFn x)).getD o false
    rw [wiresFrom_append]
    let w := wiresFrom pre (List.ofFn x)
    change (wiresFrom tail (w ++ [x 0 || x 3])).getD o false =
      (wiresFrom tail (w ++ [GateOp.or.eval [w.getD 0 false,w.getD 3 false]])).getD o false
    have a : w.getD 0 false = x 0 := get_raw pre x 0
    have b : w.getD 3 false = x 3 := get_raw pre x 3
    rw [a,b]; simp [GateOp.eval]

theorem swap_reader (pre tail : List Gate) (a b o : Nat) (x : Row) :
    (Circuit.mk (pre ++ ⟨.or,[a,b]⟩ :: tail) o).eval (List.ofFn x) =
      (Circuit.mk (pre ++ ⟨.or,[b,a]⟩ :: tail) o).eval (List.ofFn x) := by
  change (wiresFrom (pre ++ ⟨.or,[a,b]⟩ :: tail) (List.ofFn x)).getD o false =
    (wiresFrom (pre ++ ⟨.or,[b,a]⟩ :: tail) (List.ofFn x)).getD o false
  rw [wiresFrom_append,wiresFrom_append]
  let w := wiresFrom pre (List.ofFn x)
  change (wiresFrom tail (w ++ [GateOp.or.eval [w.getD a false,w.getD b false]])).getD o false =
    (wiresFrom tail (w ++ [GateOp.or.eval [w.getD b false,w.getD a false]])).getD o false
  simp [GateOp.eval,Bool.or_comm]

end PNP59677Restriction.TwinTrace

namespace PNP59677Restriction.MinimumTools

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitProof Restrict MarkedRestriction PNP59677TwinPivot

def Good (C : Circuit) : Prop :=
  FanInTwo C ∧ opCount isNotGate C.gates ≤ 1 ∧ ∀ x : Row, C.eval (List.ofFn x) = graph x

def Minimum (C : Circuit) : Prop := Good C ∧ ∀ D, Good D → C.size ≤ D.size

theorem exists_minimum (C : Circuit) (good : Good C) : ∃ D, Minimum D ∧ D.size ≤ C.size := by
  classical
  let feasible (k : Nat) := ∃ D, Good D ∧ D.size = k
  have existsSize : ∃ k, feasible k := ⟨C.size,C,good,rfl⟩
  obtain ⟨D,dGood,dSize⟩ := Nat.find_spec existsSize
  refine ⟨D,⟨dGood,fun T ht => ?_⟩,?_⟩
  · rw [dSize]; exact Nat.find_min' existsSize ⟨T,ht,rfl⟩
  · rw [dSize]; exact Nat.find_min' existsSize ⟨C,good,rfl⟩

private theorem sum_counts (gs : List Gate) : gs.length = opCount isNotGate gs + nonNotCount gs :=
  List.length_eq_countP_add_countP (fun g : Gate => isNotGate g.op) (l:=gs)

private def rawStats (i : Fin 8) : Stat := .inr i.val

private theorem input_identity (y : Row) :
    List.ofFn (fun i => Stat.val (List.ofFn y) (rawStats i)) = List.ofFn y := by
  congr 1
  funext i
  exact getD_ofFn 8 y false i

private theorem graph_nonconst : ∃ x y : Row, graph x ≠ graph y :=
  ⟨fun _ => false, fun _ => true, by decide +kernel⟩

theorem normalize_minimum (C : Circuit) (low : Minimum C) :
    ∃ D, Minimum D ∧ D.size = C.size ∧ CleanL 8 D.gates := by
  obtain ⟨clean,sem⟩ := restrict_sem C.gates low.1.1 rawStats (fun i => i.isLt)
  let acc := elim 8 C.gates (List.ofFn rawStats,[])
  have value (y : Row) : Stat.val (wiresFrom acc.2 (List.ofFn y))
      (acc.1.getD C.output (.inl false)) = graph y := by
    rw [show Stat.val (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (.inl false)) =
      (wiresFrom C.gates (List.ofFn fun i => Stat.val (List.ofFn y) (rawStats i))).getD C.output false from sem y C.output]
    rw [input_identity]
    exact low.1.2.2 y
  cases hout : acc.1.getD C.output (.inl false) with
  | inl b =>
    obtain ⟨x,y,ne⟩ := graph_nonconst
    have a : b = graph x := by simpa only [hout,Stat.val] using value x
    have c : b = graph y := by simpa only [hout,Stat.val] using value y
    exact (ne (a.symm.trans c)).elim
  | inr j =>
    let D : Circuit := ⟨acc.2,j⟩
    have nD : opCount isNotGate D.gates ≤ opCount isNotGate C.gates := by
      simpa only [List.countP_nil,Nat.zero_add,opCount] using
        elim_opCount_le isNotGate 8 C.gates (List.ofFn rawStats,[])
    have bD : nonNotCount D.gates ≤ nonNotCount C.gates := by
      simpa only [List.countP_nil,Nat.zero_add,nonNotCount] using
        elim_nonNotCount 8 C.gates (List.ofFn rawStats,[])
    have before := sum_counts C.gates
    have after := sum_counts D.gates
    have le : D.size ≤ C.size := by change D.gates.length ≤ C.gates.length; omega
    have dGood : Good D := ⟨clean_fan 8 D.gates j clean, nD.trans low.1.2.1, fun y => by
      have e := value y
      rw [hout] at e
      exact e⟩
    refine ⟨D,⟨dGood, fun T ht => le.trans (low.2 T ht)⟩, Nat.le_antisymm le (low.2 D dGood),clean⟩

private theorem trivial_binary_dropped (n : Nat) (acc : List Stat × List Gate) (g : Gate)
    (binary : g.op = .and ∨ g.op = .or) (small : g.inputs.length ≤ 1) :
    erasedBinary n acc g = true := by
  have gshape : ∃ ins, (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) = ins ∧ ins.length ≤ 1 :=
    ⟨_,rfl,by simpa using small⟩
  obtain ⟨ins,hs,hlen⟩ := gshape
  change (!isNotGate g.op && (simplify g.op (n+acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.isNone) = true
  rw [hs]
  rcases binary with e | e <;> rw [e] <;>
    rcases ins with _ | ⟨v, _ | ⟨w,tail⟩⟩ <;> (try cases v) <;>
      simp_all [isNotGate,simplify,simpAnd,simpOr]

private theorem erased_later (n : Nat) (pre tail : List Gate) (g : Gate)
    (initial : List Stat × List Gate) (mark : erasedBinary n (elim n pre initial) g = true) :
    1 ≤ erasedCount n (pre ++ g :: tail) initial := by
  rw [MarkedRestriction.count_append]
  change 1 ≤ erasedCount n pre initial + ((erasedBinary n (elim n pre initial) g).toNat +
    erasedCount n tail (elimStep n (elim n pre initial) g))
  rw [mark]
  simp only [Bool.toNat_true]
  omega

theorem patch_trivial_impossible (pre tail : List Gate) (g g' : Gate) (o : Nat)
    (low : Minimum ⟨pre ++ g :: tail,o⟩)
    (binary : g'.op = .and ∨ g'.op = .or) (small : g'.inputs.length ≤ 1)
    (equivalent : ∀ x : Row, (Circuit.mk (pre ++ g' :: tail) o).eval (List.ofFn x) = graph x) : False := by
  let D : Circuit := ⟨pre ++ g' :: tail,o⟩
  have opBound : opCount isNotGate D.gates ≤ opCount isNotGate (pre ++ g :: tail) := by
    have plain : isNotGate g'.op = false := by rcases binary with h|h <;> simp [h,isNotGate]
    simp [D,opCount_append,opCount_cons,plain]
  have good : Good D := by
    refine ⟨?_,opBound.trans low.1.2.1,equivalent⟩
    intro h hh
    simp only [D,List.mem_append,List.mem_cons] at hh
    rcases hh with hp | rfl | ht
    · exact low.1.1 h (List.mem_append.mpr (Or.inl hp))
    · exact ⟨binary.imp_right Or.inl,small.trans (by decide)⟩
    · exact low.1.1 h (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ht)))
  have idEval (y : Row) : D.eval (List.ofFn (fun i => Stat.val (List.ofFn y) (rawStats i))) = graph y := by
    rw [input_identity]; exact equivalent y
  obtain ⟨E,fit,nots,budget,sem⟩ := restrict_counted D good.1 rawStats (fun i => i.isLt)
    graph idEval graph_nonconst
  have marked : 1 ≤ erasedCount 8 D.gates (List.ofFn rawStats,[]) :=
    erased_later 8 pre tail g' _ (trivial_binary_dropped 8 _ g' binary small)
  have large := low.2 E ⟨fit,nots.trans good.2.1,sem⟩
  have sizes : (Circuit.mk (pre ++ g :: tail) o).size = D.gates.length := by simp [D,Circuit.size]
  rw [sizes] at large
  change D.gates.length ≤ E.gates.length at large
  have before := sum_counts D.gates
  have after := sum_counts E.gates
  omega

end PNP59677Restriction.MinimumTools

namespace PNP59677Restriction.TwinTrace

open PEqualNP.CircuitLowerBounds CircuitProof MinimumTools PNP59677TwinPivot

private def ahead (pre : List Gate) (g : Gate) (x : Row) : Bool :=
  let w := wiresFrom pre (List.ofFn x)
  g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem unfold_gate (pre tail : List Gate) (g : Gate) (o : Nat) (x : Row) :
    (Circuit.mk (pre ++ g :: tail) o).eval (List.ofFn x) =
      (wiresFrom tail (wiresFrom pre (List.ofFn x) ++ [ahead pre g x])).getD o false := by
  change (wiresFrom (pre ++ g :: tail) (List.ofFn x)).getD o false = _
  rw [wiresFrom_append]
  rfl

theorem patch_same_value (pre tail : List Gate) (g g' : Gate) (o : Nat) (x : Row)
    (eq : ahead pre g x = ahead pre g' x) :
    (Circuit.mk (pre ++ g' :: tail) o).eval (List.ofFn x) =
      (Circuit.mk (pre ++ g :: tail) o).eval (List.ofFn x) := by
  rw [unfold_gate,unfold_gate,eq]

theorem constant_gate_is_impossible (pre tail : List Gate) (g : Gate) (o : Nat)
    (low : Minimum ⟨pre ++ g :: tail,o⟩) (c : Bool) (eq : ∀ x, ahead pre g x = c) : False := by
  let g' : Gate := ⟨if c then .and else .or,[]⟩
  have pointwise (x : Row) : ahead pre g x = ahead pre g' x := by
    rw [eq]
    cases c <;> rfl
  exact patch_trivial_impossible pre tail g g' o low
    (by cases c <;> simp [g']) (by simp [g'])
    (fun x => (patch_same_value pre tail g g' o x (pointwise x)).trans (low.1.2.2 x))

theorem repeated_input_is_impossible (pre tail : List Gate) (g : Gate) (o a : Nat)
    (low : Minimum ⟨pre ++ g :: tail,o⟩)
    (binary : g.op = .and ∨ g.op = .or) (same : g.inputs = [a,a]) : False := by
  let g' : Gate := ⟨.or,[a]⟩
  have pointwise (x : Row) : ahead pre g x = ahead pre g' x := by
    rcases binary with op | op <;> simp [ahead,same,op,g',GateOp.eval]
  exact patch_trivial_impossible pre tail g g' o low (Or.inr rfl) (by simp [g'])
    (fun x => (patch_same_value pre tail g g' o x (pointwise x)).trans (low.1.2.2 x))

theorem needed_gate (pre tail : List Gate) (g : Gate) (o : Nat)
    (low : Minimum ⟨pre ++ g :: tail,o⟩) :
    o = 8+pre.length ∨ ∃ t ∈ tail, 8+pre.length ∈ t.inputs := by
  let w0 := 8+pre.length
  by_contra! dead
  let replacement : Gate := ⟨.or,[]⟩
  apply patch_trivial_impossible pre tail g replacement o low (Or.inr rfl) (by decide)
  intro x
  have len : (wiresFrom pre (List.ofFn x)).length = w0 := by simp [length_wiresFrom,w0]
  let keep (i : Nat) := i ≠ w0
  let ws := wiresFrom pre (List.ofFn x)
  have agree : agrees keep (ws ++ [ahead pre replacement x]) (ws ++ [ahead pre g x]) := by
    refine ⟨by simp,?_⟩
    intro i neigh
    have hi : i ≠ ws.length := fun e => neigh (e.trans len)
    rw [getD_snoc_ne _ _ _ _ hi,getD_snoc_ne _ _ _ _ hi]
  have same := (agree_after keep tail _ _ agree (fun h hh i hi bad => by
    apply dead.2 h hh
    rw [← show i = 8+pre.length from bad]
    exact hi)).2 o dead.1
  rw [unfold_gate]
  exact same.trans ((unfold_gate pre tail g o x).symm.trans (low.1.2.2 x))

private theorem singleton_negative : ∀ i : Fin 8, graph (fun j => decide (i = j)) = false := by
  decide +kernel

theorem output_not_input (C : Circuit) (good : Good C) : 8 ≤ C.output := by
  by_contra! raw
  let i : Fin 8 := ⟨C.output,raw⟩
  let x : Row := fun j => decide (i = j)
  have h := get_raw C.gates x i
  change C.eval (List.ofFn x) = x i at h
  have xi : x i = true := by simp [x]
  rw [xi,good.2.2 x, singleton_negative i] at h
  cases h

theorem output_in_range (C : Circuit) (good : Good C) : C.output < 8+C.gates.length := by
  by_contra! outside
  have raw := good.2.2 (fun _ => true)
  change (wiresFrom C.gates (List.ofFn (fun _ : Fin 8 => true))).getD C.output false = _ at raw
  rw [List.getD_eq_default _ _ (by simpa [length_wiresFrom] using outside)] at raw
  exact Bool.false_ne_true (raw.trans (by decide +kernel))

end PNP59677Restriction.TwinTrace

namespace PNP59677Restriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace MarkedRestriction

open CircuitProof Restrict

theorem elim_append_cons (n : Nat) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
  rw [elim_split]
  rfl

theorem two_marked (n : Nat) (A B C : List Gate) (a b : Gate) (acc : List Stat × List Gate)
    (first : erasedBinary n (elim n A acc) a = true)
    (second : erasedBinary n (elim n (A ++ a :: B) acc) b = true) :
    2 ≤ erasedCount n (A ++ a :: B ++ b :: C) acc := by
  rw [elim_append_cons] at second
  rw [show A ++ a :: B ++ b :: C = A ++ (a :: (B ++ b :: C)) from by
    simp [List.append_assoc]]
  rw [count_append n A, count_head _ _ _ _ first, count_append n B,
    count_head _ _ _ _ second]
  omega

theorem constant_after_producer (n : Nat) (A B : List Gate) (g : Gate)
    (acc : List Stat × List Gate) (c : Bool)
    (fixed : (elimStep n (elim n A acc) g).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl c) :
    (elim n (A ++ g :: B) acc).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl c := by
  have bound : acc.1.length + A.length < (elimStep n (elim n A acc) g).1.length := by
    simp [elimStep, elim_stats_length]
  rw [elim_append_cons, previous_status n _ B _ bound]
  exact fixed

theorem erased_direct_after (n : Nat) (A : List Gate) (acc : List Stat × List Gate)
    (p : Nat) (inRange : p < acc.1.length) (v : Bool)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl v)
    (g : Gate) (binary : g.op = .and ∨ g.op = .or) (reads : p ∈ g.inputs) :
    erasedBinary n (elim n A acc) g = true :=
  erased_reading_constant n (elim n A acc) g binary p reads v
    ((previous_status n acc A p inRange).trans fixed)

theorem zero_from_marked_and (n : Nat) (A B : List Gate) (acc : List Stat × List Gate)
    (p q : Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false) :
    (elim n (A ++ (⟨.and, [p,q]⟩ : Gate) :: B) acc).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl false := by
  apply constant_after_producer
  rw [← elim_stats_length n A acc]
  exact zero_after_and n (elim n A acc) p q
    (Or.inl ((previous_status n acc A p inRange).trans fixed))

theorem zero_from_marked_and_right (n : Nat) (A B : List Gate) (acc : List Stat × List Gate)
    (p q : Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false) :
    (elim n (A ++ (⟨.and, [q,p]⟩ : Gate) :: B) acc).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl false := by
  apply constant_after_producer
  rw [← elim_stats_length n A acc]
  exact zero_after_and n (elim n A acc) q p
    (Or.inr ((previous_status n acc A p inRange).trans fixed))

theorem inverted_from_marked_not (n : Nat) (A B : List Gate) (acc : List Stat × List Gate)
    (p : Nat) (rest : List Nat) (v : Bool)
    (fixed : (elim n A acc).1.getD p (Sum.inl false) = Sum.inl v) :
    (elim n (A ++ (⟨.not, p :: rest⟩ : Gate) :: B) acc).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl (!v) := by
  apply constant_after_producer
  rw [← elim_stats_length n A acc]
  exact inverted_constant n (elim n A acc) p rest v fixed

theorem and_then_binary_two_erased (n : Nat) (A B C : List Gate) (acc : List Stat × List Gate)
    (p q : Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (g : Gate) (binary : g.op = .and ∨ g.op = .or)
    (reads : acc.1.length + A.length ∈ g.inputs) :
    2 ≤ erasedCount n (A ++ (⟨.and, [p,q]⟩ : Gate) :: B ++ g :: C) acc := by
  refine two_marked n A B C ⟨.and, [p,q]⟩ g acc ?_ ?_
  · exact erased_direct_after n A acc p inRange false fixed _ (Or.inl rfl) (by simp)
  · exact erased_reading_constant n _ g binary _ reads false
      (zero_from_marked_and n A B acc p q inRange fixed)

theorem and_then_binary_two_erased_right (n : Nat) (A B C : List Gate) (acc : List Stat × List Gate)
    (p q : Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (g : Gate) (binary : g.op = .and ∨ g.op = .or)
    (reads : acc.1.length + A.length ∈ g.inputs) :
    2 ≤ erasedCount n (A ++ (⟨.and, [q,p]⟩ : Gate) :: B ++ g :: C) acc := by
  refine two_marked n A B C ⟨.and, [q,p]⟩ g acc ?_ ?_
  · exact erased_direct_after n A acc p inRange false fixed _ (Or.inl rfl) (by simp)
  · exact erased_reading_constant n _ g binary _ reads false
      (zero_from_marked_and_right n A B acc p q inRange fixed)

theorem and_then_not_then_binary_two_erased
    (n : Nat) (A B C D : List Gate) (acc : List Stat × List Gate)
    (p q : Nat) (left : Bool) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (g : Gate) (binary : g.op = .and ∨ g.op = .or)
    (reads : acc.1.length + A.length + 1 + B.length ∈ g.inputs) :
    let a : Gate := ⟨.and, if left then [p,q] else [q,p]⟩
    let b : Gate := ⟨.not, [acc.1.length + A.length]⟩
    2 ≤ erasedCount n (A ++ a :: B ++ b :: C ++ g :: D) acc := by
  dsimp only
  let a : Gate := ⟨.and, if left then [p,q] else [q,p]⟩
  let b : Gate := ⟨.not, [acc.1.length + A.length]⟩
  change 2 ≤ erasedCount n (A ++ a :: B ++ b :: C ++ g :: D) acc
  have drop : erasedBinary n (elim n A acc) a = true :=
    erased_direct_after n A acc p inRange false fixed a (Or.inl rfl) (by
      cases left <;> simp [a])
  have zero : (elim n (A ++ a :: B) acc).1.getD (acc.1.length + A.length)
      (Sum.inl false) = Sum.inl false := by
    cases left
    · exact zero_from_marked_and_right n A B acc p q inRange fixed
    · exact zero_from_marked_and n A B acc p q inRange fixed
  have one := inverted_from_marked_not n (A ++ a :: B) C acc
    (acc.1.length + A.length) [] false zero
  have pos : acc.1.length + (A ++ a :: B).length = acc.1.length + A.length + 1 + B.length := by
    simp
    omega
  rw [← pos] at reads
  have second : erasedBinary n (elim n ((A ++ a :: B) ++ b :: C) acc) g = true :=
    erased_reading_constant n _ g binary _ reads true one
  rw [show A ++ a :: B ++ b :: C ++ g :: D = A ++ a :: (B ++ b :: C) ++ g :: D from by
    simp [List.append_assoc]]
  apply two_marked n A (B ++ b :: C) D a g acc drop
  simpa only [List.append_assoc, List.cons_append] using second

end MarkedRestriction

namespace TwinPinBound

open CircuitProof MarkedRestriction PNP59677TwinPivot

theorem at_most_one_erased_on_twin_pin (lower : CofactorFloor) (C : Circuit)
    (fan : FanInTwo C) (signed : opCount isNotGate C.gates = 1) (budget : C.gates.length ≤ 15)
    (computes : ∀ x : Row, C.eval (List.ofFn x) = graph x)
    (i : Fin 8) (which : i = 0 ∨ i = 3) :
    erasedCount 7 C.gates (List.ofFn (stats i), []) ≤ 1 := by
  have pinComputes (y : Fin 7 → Bool) :
      C.eval (List.ofFn (fun j => Stat.val (List.ofFn y) (stats i j))) = baseGraph y :=
    (computes _).trans (exactPins i which y)
  obtain ⟨D,legal,nots,count,eval⟩ := restrict_counted C fan (stats i) (statValid i)
    baseGraph pinComputes ⟨fun _ => false,fun _ => true,by decide +kernel⟩
  have floor := lower D legal eval (signed ▸ nots)
  have before := split_count C.gates
  omega

end TwinPinBound

namespace MarkedRestriction

open CircuitProof Restrict

theorem direct_not_binary_consumer_erased (n : Nat) (A B : List Gate) (acc : List Stat × List Gate)
    (p : Nat) (rest : List Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (g : Gate) (binary : g.op = .and ∨ g.op = .or)
    (reads : acc.1.length + A.length ∈ g.inputs) :
    erasedBinary n (elim n (A ++ (⟨.not, p :: rest⟩ : Gate) :: B) acc) g = true :=
  erased_reading_constant n _ g binary _ reads true
    (inverted_from_marked_not n A B acc p rest false
      ((previous_status n acc A p inRange).trans fixed))

theorem binary_then_direct_not_consumer_two_erased
    (n : Nat) (A B C P Q : List Gate) (acc : List Stat × List Gate)
    (p : Nat) (rest : List Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (a b : Gate) (binaryA : a.op = .and ∨ a.op = .or) (binaryB : b.op = .and ∨ b.op = .or)
    (readA : p ∈ a.inputs) (readB : acc.1.length + P.length ∈ b.inputs)
    (notBeforeConsumer : A ++ a :: B = P ++ (⟨.not, p :: rest⟩ : Gate) :: Q) :
    2 ≤ erasedCount n (A ++ a :: B ++ b :: C) acc := by
  refine two_marked n A B C a b acc
    (erased_direct_after n A acc p inRange false fixed a binaryA readA) ?_
  rw [notBeforeConsumer]
  exact direct_not_binary_consumer_erased n P Q acc p rest inRange fixed b binaryB readB

theorem direct_not_consumer_then_binary_two_erased
    (n : Nat) (A B C P Q : List Gate) (acc : List Stat × List Gate)
    (p : Nat) (rest : List Nat) (inRange : p < acc.1.length)
    (fixed : acc.1.getD p (Sum.inl false) = Sum.inl false)
    (a b : Gate) (binaryA : a.op = .and ∨ a.op = .or) (binaryB : b.op = .and ∨ b.op = .or)
    (readA : acc.1.length + P.length ∈ a.inputs) (readB : p ∈ b.inputs)
    (notBeforeConsumer : A = P ++ (⟨.not, p :: rest⟩ : Gate) :: Q) :
    2 ≤ erasedCount n (A ++ a :: B ++ b :: C) acc := by
  refine two_marked n A B C a b acc ?_
    (erased_direct_after n (A ++ a :: B) acc p inRange false fixed b binaryB readB)
  rw [notBeforeConsumer]
  exact direct_not_binary_consumer_erased n P Q acc p rest inRange fixed a binaryA readA

end MarkedRestriction

namespace SoleReader

open CircuitProof

end SoleReader

namespace SoleReader

open CircuitProof

def AwayLE (p : Nat) (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ j, j ≠ p → u.getD j false ≤ v.getD j false

private theorem awayLE_snoc {p : Nat} {u v : List Bool} (input : AwayLE p u v)
    {a b : Bool} (output : a ≤ b) : AwayLE p (u ++ [a]) (v ++ [b]) := by
  refine ⟨by simp [input.1], ?_⟩
  intro j hp
  by_cases hj : j = u.length
  · subst j
    rw [getD_snoc_eq, input.1, getD_snoc_eq]
    exact output
  · have hj' : j ≠ v.length := by simpa only [input.1] using hj
    rw [getD_snoc_ne u a false j hj, getD_snoc_ne v b false j hj']
    exact input.2 j hp

private theorem binary_eval_le (op : GateOp) (binary : op = .and ∨ op = .or)
    (ins : List Nat) (u v : List Bool)
    (h : ∀ j ∈ ins, u.getD j false ≤ v.getD j false) :
    op.eval (ins.map fun j => u.getD j false) ≤ op.eval (ins.map fun j => v.getD j false) := by
  induction ins with
  | nil => rcases binary with rfl | rfl <;> simp [GateOp.eval]
  | cons a tail ih =>
    have hA := h a (by simp)
    have hT := ih (fun j hj => h j (by simp [hj]))
    rcases binary with rfl | rfl
    · change (u.getD a false && (.and : GateOp).eval (tail.map fun j => u.getD j false)) ≤
        (v.getD a false && (.and : GateOp).eval (tail.map fun j => v.getD j false))
      have mono : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d) := by decide +kernel
      exact mono _ _ _ _ hA hT
    · change (u.getD a false || (.or : GateOp).eval (tail.map fun j => u.getD j false)) ≤
        (v.getD a false || (.or : GateOp).eval (tail.map fun j => v.getD j false))
      have mono : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || c) ≤ (b || d) := by decide +kernel
      exact mono _ _ _ _ hA hT

theorem binary_suffix_awayLE (p : Nat) (gs : List Gate) (u v : List Bool)
    (initial : AwayLE p u v)
    (avoids : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ p ∉ g.inputs) :
    AwayLE p (wiresFrom gs u) (wiresFrom gs v) := by
  induction gs generalizing u v with
  | nil => exact initial
  | cons g gs ih =>
    have hg := avoids g (by simp)
    have hvalue := binary_eval_le g.op hg.1 g.inputs u v
      (fun j hj => initial.2 j (fun e => hg.2 (e ▸ hj)))
    change AwayLE p
      (wiresFrom gs (u ++ [g.op.eval (g.inputs.map fun j => u.getD j false)]))
      (wiresFrom gs (v ++ [g.op.eval (g.inputs.map fun j => v.getD j false)]))
    exact ih _ _ (awayLE_snoc initial hvalue) (fun k hk => avoids k (by simp [hk]))

private theorem wiresFrom_keeps_raw (gs : List Gate) (u : List Bool) (p : Nat)
    (bound : p < u.length) : (wiresFrom gs u).getD p false = u.getD p false := by
  obtain ⟨tail, hPrefix, _⟩ := wiresFrom_prefix gs u
  rw [hPrefix, List.getD_append _ _ _ _ bound]

theorem sole_direct_not_nonincrease (p out : Nat) (P Q : List Gate) (on off : List Bool)
    (initial : AwayLE p on off) (raw : p < on.length)
    (one : on.getD p false = true) (zero : off.getD p false = false)
    (avoids : ∀ g ∈ P ++ Q, (g.op = .and ∨ g.op = .or) ∧ p ∉ g.inputs)
    (output : out ≠ p) :
    (⟨P ++ (⟨.not,[p]⟩ : Gate) :: Q, out⟩ : Circuit).eval on ≤
      (⟨P ++ (⟨.not,[p]⟩ : Gate) :: Q, out⟩ : Circuit).eval off := by
  have front := binary_suffix_awayLE p P on off initial (fun g h => avoids g (by simp [h]))
  have onRaw := wiresFrom_keeps_raw P on p raw
  have offRaw := wiresFrom_keeps_raw P off p (by simpa only [initial.1] using raw)
  have post : AwayLE p (wiresFrom P on ++ [false]) (wiresFrom P off ++ [true]) :=
    awayLE_snoc front (by decide)
  have h := binary_suffix_awayLE p Q _ _ post (fun g hg => avoids g (by simp [hg]))
  change (wiresFrom (P ++ (⟨.not,[p]⟩ : Gate) :: Q) on).getD out false ≤
    (wiresFrom (P ++ (⟨.not,[p]⟩ : Gate) :: Q) off).getD out false
  simp only [wiresFrom_append]
  change (wiresFrom Q (wiresFrom P on ++ [!((wiresFrom P on).getD p false)])).getD out false ≤
    (wiresFrom Q (wiresFrom P off ++ [!((wiresFrom P off).getD p false)])).getD out false
  rw [onRaw, offRaw, one, zero]
  exact h.2 out output

end SoleReader

namespace TwinPinBound

open CircuitProof Restrict PNP59677TwinPivot

abbrev twinPinStart (i : Fin 8) : List Stat × List Gate := (List.ofFn (stats i), [])

theorem twin_pin_raw_in_range (i : Fin 8) : i.val < (twinPinStart i).1.length := by
  simpa [twinPinStart] using i.isLt

theorem twin_pin_raw_false (i : Fin 8) (which : i = 0 ∨ i = 3) :
    (twinPinStart i).1.getD i.val (Sum.inl false) = Sum.inl false :=
  pinValue i which

theorem twin_pin_output_is_not_constant (C : Circuit) (fan : FanInTwo C)
    (computes : ∀ x : Row, C.eval (List.ofFn x) = graph x)
    (i : Fin 8) (which : i = 0 ∨ i = 3) (c : Bool) :
    (elim 7 C.gates (twinPinStart i)).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
  intro fixed
  obtain ⟨_, eval⟩ := restrict_sem C.gates fan (stats i) (statValid i)
  have all (y : Fin 7 → Bool) : c = baseGraph y := by
    have eq := (eval y C.output).trans ((computes _).trans (exactPins i which y))
    simpa only [twinPinStart, fixed, Stat.val] using eq
  have impossible : baseGraph (fun _ => false) ≠ baseGraph (fun _ => true) := by decide
  exact impossible ((all _).symm.trans (all _))

end TwinPinBound

namespace SoleReader

open CircuitProof

def LaterConsumer (m : Nat) (C : Circuit) : Prop :=
  ∀ (P Q : List Gate) (g : Gate), C.gates = P ++ g :: Q →
    C.output ≠ m + P.length → ∃ h ∈ Q, m + P.length ∈ h.inputs

def NoComplementConsumer (m : Nat) (C : Circuit) (p : Nat) : Prop :=
  ∀ (P Q : List Gate), C.gates = P ++ (⟨.not,[p]⟩ : Gate) :: Q →
    ∀ h ∈ Q, p ∈ h.inputs → m + P.length ∉ h.inputs

def AwayEq (p : Nat) (u v : List Bool) : Prop :=
  u.length = v.length ∧ ∀ j, j ≠ p → u.getD j false = v.getD j false

theorem no_direct_reader_eval_eq (C : Circuit) (p : Nat) (u v : List Bool)
    (initial : AwayEq p u v) (avoids : ∀ g ∈ C.gates, p ∉ g.inputs)
    (output : C.output ≠ p) : C.eval u = C.eval v := by
  have h := TwinTrace.agree_after (fun j => j ≠ p) C.gates u v initial
    (fun g hg j hj eq => avoids g hg (eq ▸ hj))
  exact h.2 C.output output

end SoleReader

namespace SoleReader

open CircuitProof MarkedRestriction

theorem clean_at_split (m : Nat) (A B : List Gate) (g : Gate)
    (clean : CleanL m (A ++ g :: B)) : CleanGate (m + A.length) g := by
  apply clean A.length g
  rw [List.getElem?_append_right le_rfl]
  simp

theorem other_gates_binary (A B : List Gate) (g : Gate)
    (legal : ∀ h ∈ A ++ g :: B, Ok h) (notG : g.op = .not)
    (one : opCount isNotGate (A ++ g :: B) = 1) :
    ∀ h ∈ A ++ B, h.op = .and ∨ h.op = .or := by
  have noNot : opCount isNotGate (A ++ B) = 0 := by
    rw [opCount_append, opCount_cons, notG] at one
    simp only [isNotGate, if_true] at one
    rw [opCount_append]
    omega
  intro h hh
  have hmem : h ∈ A ++ g :: B := by
    simpa only [List.mem_append, List.mem_cons] using
      (List.mem_append.mp hh).imp_right (fun hB => Or.inr hB)
  have hOp : h.op = .and ∨ h.op = .or ∨ h.op = .not := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (legal h hmem).1
  rcases hOp with hA | hO | hN
  · exact Or.inl hA
  · exact Or.inr hO
  · have positive : 0 < opCount isNotGate (A ++ B) :=
      List.countP_pos_iff.mpr ⟨h, hh, by simp [hN, isNotGate]⟩
    omega

theorem other_binary_gates_avoid (n p : Nat) (acc : List Stat × List Gate)
    (inRange : p < acc.1.length) (fixed : acc.1.getD p (.inl false) = .inl false)
    (A B : List Gate) (g : Gate) (binary : g.op = .and ∨ g.op = .or)
    (reads : p ∈ g.inputs) (one : erasedCount n (A ++ g :: B) acc ≤ 1) :
    ∀ h ∈ A ++ B, (h.op = .and ∨ h.op = .or) → p ∉ h.inputs := by
  intro h hm hb hr
  rcases List.mem_append.mp hm with front | back
  · obtain ⟨P,Q,shape⟩ := List.append_of_mem front
    have two := two_marked n P Q B h g acc
      (erased_direct_after n P acc p inRange false fixed h hb hr)
      (erased_direct_after n (P ++ h :: Q) acc p inRange false fixed g binary reads)
    have reindex : A ++ g :: B = P ++ h :: Q ++ g :: B := by
      simp [shape,List.append_assoc]
    rw [reindex] at one
    omega
  · obtain ⟨P,Q,shape⟩ := List.append_of_mem back
    have two := two_marked n A P Q g h acc
      (erased_direct_after n A acc p inRange false fixed g binary reads)
      (erased_direct_after n (A ++ g :: P) acc p inRange false fixed h hb hr)
    have reindex : A ++ g :: B = A ++ g :: P ++ h :: Q := by
      simp [shape,List.append_assoc]
    rw [reindex] at one
    omega

end SoleReader

end PNP59677Restriction

namespace PNP59435AliasTail
open PEqualNP.CircuitLowerBounds

private def redirect (cut replacement i : Nat) : Nat :=
  if i < cut then i else if i = cut then replacement else i - 1

private def mapGate (cut replacement : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (redirect cut replacement)⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def related (cut replacement : Nat) (long short : List Bool) : Prop :=
  replacement < cut ∧ cut < long.length ∧ long.length = short.length + 1 ∧
    ∀ i, long.getD i false = short.getD (redirect cut replacement i) false

private theorem append_same {cut replacement : Nat} {long short : List Bool}
    (h : related cut replacement long short) (b : Bool) :
    related cut replacement (long ++ [b]) (short ++ [b]) := by
  obtain ⟨hr, hc, hlen, he⟩ := h
  refine ⟨hr, by simp; omega, by simp; omega, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i long.length with hi | hi | hi
  · have him : redirect cut replacement i < short.length := by
      unfold redirect
      split_ifs <;> omega
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ him]
    exact he i
  · subst i
    have him : redirect cut replacement long.length = short.length := by
      unfold redirect
      split_ifs <;> omega
    simp [him]
  · have him : short.length + 1 ≤ redirect cut replacement i := by
      unfold redirect
      split_ifs <;> omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private theorem step_related {cut replacement : Nat} {long short : List Bool}
    (h : related cut replacement long short) (g : Gate) :
    related cut replacement (step long g) (step short (mapGate cut replacement g)) := by
  have he : g.inputs.map (fun i => long.getD i false) =
      (g.inputs.map (redirect cut replacement)).map (fun i => short.getD i false) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i _ => h.2.2.2 i)
  unfold step mapGate
  rw [← he]
  exact append_same h _

private theorem run_related {cut replacement : Nat} {long short : List Bool}
    (h : related cut replacement long short) (tail : List Gate) :
    related cut replacement (tail.foldl step long)
      ((tail.map (mapGate cut replacement)).foldl step short) := by
  induction tail generalizing long short with
  | nil => exact h
  | cons g gs ih => exact ih (step_related h g)

private theorem append_alias {replacement : Nat} (w : List Bool) (hr : replacement < w.length) :
    related w.length replacement (w ++ [w.getD replacement false]) w := by
  refine ⟨hr, by simp, by simp, ?_⟩
  intro i
  rcases Nat.lt_trichotomy i w.length with hi | hi | hi
  · rw [redirect, ite_eq_left hi, List.getD_append _ _ _ _ hi]
  · subst i
    simp [redirect]
  · have hlt : ¬ i < w.length := by omega
    have hne : i ≠ w.length := by omega
    simp only [redirect, ite_eq_right hlt, ite_eq_right hne]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem elide_alias_from_tail (w : List Bool) (replacement : Nat) (hr : replacement < w.length)
    (tail : List Gate) (output : Nat) :
    (tail.foldl step (w ++ [w.getD replacement false])).getD output false =
      ((tail.map (mapGate w.length replacement)).foldl step w).getD
        (redirect w.length replacement output) false :=
  (run_related (append_alias w hr) tail).2.2.2 output

private def disjoin (a b : Nat) : Gate := ⟨.or, [a, b]⟩

private def moveToOutput (n : Nat) (headGates suffix : List Gate) (raw partner output : Nat) : Circuit :=
  let cut := n + headGates.length
  ⟨headGates ++ suffix.map (mapGate cut raw) ++ [disjoin (redirect cut raw output) partner],
    cut + suffix.length⟩

private theorem run_length (gates : List Gate) (w : List Bool) :
    (gates.foldl step w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega

theorem move_to_output_size (n : Nat) (headGates suffix : List Gate) (raw partner output : Nat) :
    (moveToOutput n headGates suffix raw partner output).size =
      (Circuit.mk (headGates ++ disjoin raw partner :: suffix) output).size := by
  simp [moveToOutput, Circuit.size]

theorem move_to_output_eval (headGates suffix : List Gate) (raw partner output : Nat)
    (x : List Bool) (hr : raw < x.length + headGates.length)
    (hp : partner < x.length + headGates.length)
    (implies_target : (headGates.foldl step x).getD partner false = true →
      (Circuit.mk (headGates ++ disjoin raw partner :: suffix) output).eval x = true) :
    (moveToOutput x.length headGates suffix raw partner output).eval x =
      (Circuit.mk (headGates ++ disjoin raw partner :: suffix) output).eval x := by
  let w := headGates.foldl step x
  let cut := x.length + headGates.length
  let shorter := (suffix.map (mapGate cut raw)).foldl step w
  have hw : w.length = cut := run_length headGates x
  have hs : shorter.length = cut + suffix.length := by simp [shorter, run_length, hw]
  have keep (i : Nat) (hi : i < w.length) : shorter.getD i false = w.getD i false := by
    have respects (gs : List Gate) (ys : List Bool) (j : Nat) (hj : j < ys.length) :
        (gs.foldl step ys).getD j false = ys.getD j false := by
      induction gs generalizing ys with
      | nil => rfl
      | cons g gs ih =>
        change (gs.foldl step (step ys g)).getD j false = _
        rw [ih (step ys g) (by simp [step]; omega)]
        exact List.getD_append _ _ _ _ hj
    exact respects _ _ i hi
  have after : (moveToOutput x.length headGates suffix raw partner output).eval x =
      (shorter.getD (redirect cut raw output) false || w.getD partner false) := by
    unfold moveToOutput Circuit.eval Circuit.wires
    change (List.foldl step _ _).getD _ _ = _
    rw [List.foldl_append, List.foldl_append]
    change (step shorter (disjoin (redirect cut raw output) partner)).getD (cut + suffix.length) false = _
    rw [← hs]
    have same := keep partner (by omega)
    change shorter[partner]?.getD false = w[partner]?.getD false at same
    simp [step, disjoin, GateOp.eval, same]
  rw [after]
  cases hpart : w.getD partner false with
  | true => simp [implies_target hpart]
  | false =>
    unfold Circuit.eval Circuit.wires
    change (_ || false) = (List.foldl step _ _).getD _ false
    rw [Bool.or_false, List.foldl_append]
    change _ = (suffix.foldl step (step w (disjoin raw partner))).getD output false
    have prev : step w (disjoin raw partner) = w ++ [w.getD raw false] := by
      change w[partner]?.getD false = false at hpart
      simp [step, disjoin, GateOp.eval, hpart]
    rw [prev, elide_alias_from_tail w raw (by omega) suffix output]
    simp [shorter, hw]

end PNP59435AliasTail

namespace PNP59435AliasTail

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PNP59677Restriction.CircuitProof (CleanGate CleanL isNotGate opCount wiresFrom)

abbrev sweepMove := moveToOutput
abbrev sweepOr := disjoin

private theorem sweep_redirect_below {cut raw bound i : Nat}
    (hr : raw < cut) (hb : cut ≤ bound) (hi : i < bound + 1) :
    redirect cut raw i < bound := by
  unfold redirect
  split_ifs <;> omega

private theorem sweep_clean_append {n : Nat} {a b : List Gate}
    (ha : CleanL n a) (hb : CleanL (n + a.length) b) : CleanL n (a ++ b) := by
  intro j g hj
  by_cases h : j < a.length
  · rw [List.getElem?_append_left h] at hj
    exact ha j g hj
  · rw [List.getElem?_append_right (by omega)] at hj
    have hidx : n + a.length + (j - a.length) = n + j := by omega
    simpa only [hidx] using hb (j - a.length) g hj

private theorem sweep_clean_mapGate {cut raw bound : Nat} {g : Gate}
    (hr : raw < cut) (hb : cut ≤ bound) (hg : CleanGate (bound + 1) g) :
    CleanGate bound (mapGate cut raw g) := by
  rcases hg with ⟨hop, i, hi, hinput⟩ | ⟨hop, i, j, hi, hj, hinput⟩
  · exact Or.inl ⟨hop, redirect cut raw i, sweep_redirect_below hr hb hi,
      by simp [mapGate, hinput]⟩
  · exact Or.inr ⟨hop, redirect cut raw i, redirect cut raw j,
      sweep_redirect_below hr hb hi, sweep_redirect_below hr hb hj,
      by simp [mapGate, hinput]⟩

theorem sweep_move_clean (n : Nat) (pre suffix : List Gate) (raw partner output : Nat)
    (clean : CleanL n (pre ++ disjoin raw partner :: suffix))
    (hr : raw < n + pre.length) (hp : partner < n + pre.length)
    (ho : output < n + (pre ++ disjoin raw partner :: suffix).length) :
    CleanL n (moveToOutput n pre suffix raw partner output).gates := by
  let cut := n + pre.length
  have preClean : CleanL n pre := by
    intro j g hj
    have hlt : j < pre.length := (List.getElem?_eq_some_iff.mp hj).1
    apply clean j g
    rwa [List.getElem?_append_left hlt]
  have mapClean : CleanL cut (suffix.map (mapGate cut raw)) := by
    intro j g hj
    rw [List.getElem?_map] at hj
    cases hk : suffix[j]? with
    | none => simp [hk] at hj
    | some k =>
      simp [hk] at hj
      subst g
      have old : (pre ++ disjoin raw partner :: suffix)[pre.length + 1 + j]? = some k := by
        rw [List.getElem?_append_right (by omega)]
        rw [show pre.length + 1 + j - pre.length = j + 1 by omega]
        exact hk
      have hg : CleanGate (cut + j + 1) k := by
        have hidx : n + (pre.length + 1 + j) = cut + j + 1 := by dsimp [cut]; omega
        simpa only [hidx] using clean _ _ old
      exact sweep_clean_mapGate (by exact hr) (by omega) hg
  have prefixClean : CleanL n (pre ++ suffix.map (mapGate cut raw)) :=
    sweep_clean_append preClean mapClean
  have outputBound : output < (cut + suffix.length) + 1 := by
    simp only [List.length_append, List.length_cons] at ho
    dsimp [cut]
    omega
  have outClean : CleanL (n + (pre ++ suffix.map (mapGate cut raw)).length)
      [disjoin (redirect cut raw output) partner] := by
    intro j g hj
    cases j with
    | zero =>
      have heq : disjoin (redirect cut raw output) partner = g := by simpa using hj
      subst g
      have hindex : n + (pre ++ suffix.map (mapGate cut raw)).length + 0 =
          cut + suffix.length := by simp [cut, Nat.add_assoc]
      rw [hindex]
      exact Or.inr ⟨Or.inr rfl, redirect cut raw output, partner,
        sweep_redirect_below hr (by omega) outputBound, by dsimp [cut] at *; omega, rfl⟩
    | succ j => simp at hj
  simpa [moveToOutput, cut, List.append_assoc] using sweep_clean_append prefixClean outClean

private theorem sweep_count_map (cut raw : Nat) (gs : List Gate) :
    (gs.map (mapGate cut raw)).countP (fun g => isNotGate g.op) =
      gs.countP (fun g => isNotGate g.op) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.countP_cons, mapGate, ih]

theorem sweep_move_not_count (n : Nat) (pre suffix : List Gate) (raw partner output : Nat) :
    opCount isNotGate (moveToOutput n pre suffix raw partner output).gates =
      opCount isNotGate (pre ++ disjoin raw partner :: suffix) := by
  simp only [moveToOutput, opCount, List.countP_append, List.countP_cons, List.countP_nil]
  rw [sweep_count_map]
  simp [disjoin,isNotGate]

theorem sweep_move_computes {n : Nat} (pre suffix : List Gate) (raw partner output : Nat)
    (f : (Fin n → Bool) → Bool)
    (hr : raw < n + pre.length) (hp : partner < n + pre.length)
    (computes : ∀ x, (Circuit.mk (pre ++ disjoin raw partner :: suffix) output).eval
      (List.ofFn x) = f x)
    (dominates : ∀ x, (wiresFrom pre (List.ofFn x)).getD partner false = true → f x = true) :
    ∀ x, (moveToOutput n pre suffix raw partner output).eval (List.ofFn x) = f x := by
  intro x
  have eq := move_to_output_eval pre suffix raw partner output (List.ofFn x)
    (by simpa using hr) (by simpa using hp) (fun h => (computes x).trans (dominates x h))
  simpa using eq.trans (computes x)

theorem sweep_swap_or_eval (pre suffix : List Gate) (raw partner output : Nat) (x : List Bool) :
    (Circuit.mk (pre ++ disjoin partner raw :: suffix) output).eval x =
      (Circuit.mk (pre ++ disjoin raw partner :: suffix) output).eval x := by
  let w := pre.foldl step x
  have hstep : step w (disjoin partner raw) = step w (disjoin raw partner) := by
    simp [step, disjoin, GateOp.eval, Bool.or_comm]
  unfold Circuit.eval Circuit.wires
  change ((pre ++ disjoin partner raw :: suffix).foldl step x).getD output false =
    ((pre ++ disjoin raw partner :: suffix).foldl step x).getD output false
  rw [List.foldl_append, List.foldl_append]
  change (suffix.foldl step (step w (disjoin partner raw))).getD output false =
    (suffix.foldl step (step w (disjoin raw partner))).getD output false
  rw [hstep]

theorem sweep_swap_or_clean {n : Nat} {pre suffix : List Gate} {raw partner : Nat}
    (before : CleanL n (pre ++ disjoin partner raw :: suffix))
    (hr : raw < n + pre.length) (hp : partner < n + pre.length) :
    CleanL n (pre ++ disjoin raw partner :: suffix) := by
  intro j g hj
  by_cases left : j < pre.length
  · apply before j g
    rw [List.getElem?_append_left left] at hj ⊢
    exact hj
  · rw [List.getElem?_append_right (by omega)] at hj
    cases hpos : j - pre.length with
    | zero =>
      have he : disjoin raw partner = g := by simpa [hpos] using hj
      subst g
      have hidx : j = pre.length := by omega
      subst j
      exact Or.inr ⟨Or.inr rfl, raw, partner, hr, hp, rfl⟩
    | succ k =>
      apply before j g
      rw [List.getElem?_append_right (by omega), hpos]
      simpa only [hpos,List.getElem?_cons_succ] using hj

theorem sweep_no_infinite_progress {State : Type*} (good : State → Nat → Prop)
    (bound : Nat) (bounded : ∀ s k, good s k → k ≤ bound)
    (advance : ∀ s k, good s k → ∃ t, good t (k + 1)) : ¬ ∃ s k, good s k := by
  rintro ⟨s, k, hs⟩
  have impossible : ∀ d (s : State) k, bound - k = d → good s k → False := by
    intro d
    induction d with
    | zero =>
      intro s k hd hs
      obtain ⟨t, ht⟩ := advance s k hs
      have h := bounded t (k + 1) ht
      omega
    | succ d ih =>
      intro s k hd hs
      obtain ⟨t, ht⟩ := advance s k hs
      exact ih t (k + 1) (by omega) ht
  exact impossible _ s k rfl hs

def OrCarry (next carry : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.op = .or ∧ carry ∈ g.inputs ∧ OrCarry (next + 1) next gs

def carriedWire (next carry : Nat) : List Gate → Nat
  | [] => carry
  | _ :: gs => carriedWire (next + 1) next gs

private theorem carriedWire_snoc (gs : List Gate) (g : Gate) (next carry : Nat) :
    carriedWire next carry (gs ++ [g]) = next + gs.length := by
  induction gs generalizing next carry with
  | nil => simp [carriedWire]
  | cons a gs ih =>
    change carriedWire (next + 1) next (gs ++ [g]) = next + (a :: gs).length
    rw [ih]
    simp only [List.length_cons]
    omega

private theorem orCarry_snoc {gs : List Gate} {g : Gate} {next carry : Nat}
    (chain : OrCarry next carry gs) (hop : g.op = .or)
    (hinput : carriedWire next carry gs ∈ g.inputs) : OrCarry next carry (gs ++ [g]) := by
  induction gs generalizing next carry with
  | nil => exact ⟨hop, hinput, trivial⟩
  | cons a gs ih =>
    exact ⟨chain.1, chain.2.1, ih chain.2.2 hinput⟩

private theorem sweep_redirect_later {cut raw i : Nat} (hi : cut < i) :
    redirect cut raw i = i - 1 := by
  unfold redirect
  split_ifs <;> omega

private theorem orCarry_map {cut raw next carry : Nat} {gs : List Gate}
    (hnext : cut < next) (chain : OrCarry next carry gs) :
    OrCarry (next - 1) (redirect cut raw carry) (gs.map (mapGate cut raw)) := by
  induction gs generalizing next carry with
  | nil => trivial
  | cons g gs ih =>
    have h := ih (next := next + 1) (carry := next) (by omega) chain.2.2
    have hidx : next + 1 - 1 = next - 1 + 1 := by omega
    rw [hidx, sweep_redirect_later (raw := raw) hnext] at h
    exact ⟨chain.1, List.mem_map.mpr ⟨carry, chain.2.1, rfl⟩, h⟩

private theorem carriedWire_map (cut raw next carry : Nat) (gs : List Gate)
    (hnext : cut < next) :
    carriedWire (next - 1) (redirect cut raw carry) (gs.map (mapGate cut raw)) =
      redirect cut raw (carriedWire next carry gs) := by
  induction gs generalizing next carry with
  | nil => rfl
  | cons g gs ih =>
    have h := ih (next + 1) next (by omega)
    have hidx : next + 1 - 1 = next - 1 + 1 := by omega
    rw [hidx, sweep_redirect_later (raw := raw) hnext] at h
    exact h

theorem sweep_move_carry (n : Nat) (pre middle tail : List Gate)
    (raw partner output carry : Nat)
    (chain : OrCarry (n + pre.length + 1 + middle.length) carry tail)
    (hout : output = carriedWire (n + pre.length + 1 + middle.length) carry tail) :
    ∃ a b c, (moveToOutput n pre (middle ++ tail) raw partner output).gates = a ++ b ∧
      b.length = tail.length + 1 ∧ OrCarry (n + a.length) c b ∧
      (moveToOutput n pre (middle ++ tail) raw partner output).output =
        carriedWire (n + a.length) c b := by
  let cut := n + pre.length
  let r := mapGate cut raw
  let last := disjoin (redirect cut raw output) partner
  let a := pre ++ middle.map r
  let b := tail.map r
  let c := redirect cut raw carry
  have hbase : n + a.length = cut + 1 + middle.length - 1 := by
    simp only [a, List.length_append, List.length_map]
    dsimp [cut]
    omega
  have hnext : cut < cut + 1 + middle.length := by omega
  have hc : OrCarry (n + a.length) c b := by
    rw [hbase]
    exact orCarry_map hnext chain
  have hlink : carriedWire (n + a.length) c b ∈ last.inputs := by
    rw [hbase]
    change carriedWire (cut + 1 + middle.length - 1) (redirect cut raw carry)
      (tail.map (mapGate cut raw)) ∈ [redirect cut raw output, partner]
    rw [carriedWire_map cut raw _ _ _ hnext, ← hout]
    simp
  refine ⟨a, b ++ [last], c, ?_, by simp [b], orCarry_snoc hc rfl hlink, ?_⟩
  · simp [moveToOutput, a, b, r, last, cut, List.map_append, List.append_assoc]
  · rw [carriedWire_snoc]
    change cut + (middle ++ tail).length = n + a.length + b.length
    simp [a, b, cut, Nat.add_assoc]

private theorem sweep_or_step_true (w : List Bool) (g : Gate) (i : Nat)
    (hop : g.op = .or) (hm : i ∈ g.inputs) (htrue : w.getD i false = true) :
    (step w g).getD w.length false = true := by
  have hh : true ∈ g.inputs.map (fun j => w.getD j false) :=
    List.mem_map.mpr ⟨i, hm, htrue⟩
  change (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).getD w.length false = true
  rw [PNP59677Restriction.CircuitProof.getD_snoc_eq, hop]
  exact List.any_eq_true.mpr ⟨true, hh, rfl⟩

private theorem sweep_orCarry_true (gs : List Gate) (w : List Bool) (carry : Nat)
    (chain : OrCarry w.length carry gs) (ht : w.getD carry false = true) :
    (gs.foldl step w).getD (carriedWire w.length carry gs) false = true := by
  induction gs generalizing w carry with
  | nil => exact ht
  | cons g gs ih =>
    have hw : (step w g).length = w.length + 1 := by simp [step]
    have hc : OrCarry (step w g).length w.length gs := by rw [hw]; exact chain.2.2
    have h := ih (step w g) w.length hc (sweep_or_step_true w g carry chain.1 chain.2.1 ht)
    simpa only [List.foldl_cons, carriedWire, hw] using h

private theorem sweep_orCarry_read_true (gs : List Gate) (w : List Bool) (carry raw : Nat)
    (chain : OrCarry w.length carry gs) (hr : raw < w.length)
    (ht : w.getD raw false = true) (reader : ∃ g ∈ gs, raw ∈ g.inputs) :
    (gs.foldl step w).getD (carriedWire w.length carry gs) false = true := by
  induction gs generalizing w carry with
  | nil => simp at reader
  | cons g gs ih =>
    have hw : (step w g).length = w.length + 1 := by simp [step]
    have hc : OrCarry (step w g).length w.length gs := by rw [hw]; exact chain.2.2
    obtain ⟨r, hrg, hri⟩ := reader
    rcases List.mem_cons.mp hrg with he | rest
    · subst r
      have h := sweep_orCarry_true gs (step w g) w.length hc
        (sweep_or_step_true w g raw chain.1 hri ht)
      simpa only [List.foldl_cons, carriedWire, hw] using h
    · have ht' : (step w g).getD raw false = true := by
        unfold step
        rwa [List.getD_append _ _ _ _ hr]
      have h := ih (step w g) w.length hc (by omega) ht' ⟨r, rest, hri⟩
      simpa only [List.foldl_cons, carriedWire, hw] using h

theorem sweep_tail_no_reader (n : Nat) (pre tail : List Gate) (carry raw : Nat)
    (chain : OrCarry (n + pre.length) carry tail) (x : List Bool) (hlen : x.length = n)
    (hr : raw < n) (ht : x.getD raw false = true)
    (rejects : (Circuit.mk (pre ++ tail) (carriedWire (n + pre.length) carry tail)).eval x = false) :
    ∀ g ∈ tail, raw ∉ g.inputs := by
  intro g hg hread
  let w := pre.foldl step x
  have hw : w.length = n + pre.length := by simp [w, run_length, hlen]
  have same : w.getD raw false = x.getD raw false := by
    change (wiresFrom pre x).getD raw false = x.getD raw false
    obtain ⟨t, h, _⟩ := PNP59677Restriction.CircuitProof.wiresFrom_prefix pre x
    rw [h, List.getD_append _ _ _ _ (by omega)]
  have hc : OrCarry w.length carry tail := by rwa [hw]
  have h := sweep_orCarry_read_true tail w carry raw hc (by omega) (same.trans ht) ⟨g, hg, hread⟩
  unfold Circuit.eval Circuit.wires at rejects
  change ((pre ++ tail).foldl step x).getD (carriedWire (n + pre.length) carry tail) false = false at rejects
  rw [List.foldl_append] at rejects
  change (tail.foldl step w).getD (carriedWire (n + pre.length) carry tail) false = false at rejects
  rw [hw, rejects] at h
  contradiction

def HasCarryTail (n k : Nat) (C : Circuit) : Prop :=
  ∃ pre tail carry, C.gates = pre ++ tail ∧ tail.length = k ∧
    OrCarry (n + pre.length) carry tail ∧ C.output = carriedWire (n + pre.length) carry tail

theorem carryTail_zero (n : Nat) (C : Circuit) : HasCarryTail n 0 C :=
  ⟨C.gates, [], C.output, by simp, rfl, trivial, rfl⟩

theorem carryTail_bound {n k : Nat} {C : Circuit} (h : HasCarryTail n k C) :
    k ≤ C.gates.length := by
  obtain ⟨pre, tail, carry, hg, hk, _, _⟩ := h
  rw [hg, ← hk]
  simp

theorem sweep_move_carryTail (n : Nat) (pre middle tail : List Gate)
    (raw partner output carry : Nat)
    (chain : OrCarry (n + pre.length + 1 + middle.length) carry tail)
    (hout : output = carriedWire (n + pre.length + 1 + middle.length) carry tail) :
    HasCarryTail n (tail.length + 1) (moveToOutput n pre (middle ++ tail) raw partner output) :=
  sweep_move_carry n pre middle tail raw partner output carry chain hout

end PNP59435AliasTail

namespace PNP59677Restriction.ReaderClassification

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitProof MarkedRestriction TwinPinBound SoleReader PNP59677TwinPivot

private def Binary (g : Gate) : Prop := g.op = .and ∨ g.op = .or

private theorem positive_rows : ∀ i : Fin 8, (i = 0 ∨ i = 3) → ∃ x : Row,
    graph (Function.update x i false) = false ∧ graph (Function.update x i true) = true := by
  decide +kernel

private theorem input_agreement (i : Fin 8) (x : Row) :
    AwayEq i.val (List.ofFn (Function.update x i true)) (List.ofFn (Function.update x i false)) := by
  apply TwinTrace.inputAgree (fun j => j ≠ i.val)
  intro j no
  have diff : j ≠ i := fun eq => no (congrArg Fin.val eq)
  simp [Function.update,diff]

private theorem op_of_not_flag (g : Gate) (h : isNotGate g.op = true) : g.op = .not := by
  cases hop : g.op <;> simp_all [isNotGate]

private theorem clean_not_shape {m : Nat} {g : Gate} (clean : CleanGate m g) (op : g.op = .not) :
    ∃ r, g = ⟨.not,[r]⟩ := by
  rcases clean with ⟨_,r,_,ports⟩ | ⟨binary,_,_,_,_,_⟩
  · exact ⟨r, by cases g; simp_all⟩
  · rcases binary with a | b <;> simp_all

private theorem clean_binary_shape {m : Nat} {g : Gate}
    (clean : CleanGate m g) (binary : Binary g) (p : Nat) (reads : p ∈ g.inputs) :
    ∃ r, g.inputs = [p,r] ∨ g.inputs = [r,p] := by
  rcases clean with ⟨op,_,_,_⟩ | ⟨_,a,b,_,_,ports⟩
  · rcases binary with e | e <;> simp_all
  · have hit : p = a ∨ p = b := by simpa [ports] using reads
    rcases hit with rfl | rfl
    · exact ⟨b,Or.inl ports⟩
    · exact ⟨a,Or.inr ports⟩

private theorem has_binary_reader (C : Circuit) (fan : FanInTwo C)
    (computes : ∀ x : Row, C.eval (List.ofFn x) = graph x)
    (i : Fin 8) (which : i = 0 ∨ i = 3) (out : C.output ≠ i.val)
    (P Q : List Gate) (r : Nat)
    (shape : C.gates = P ++ (⟨.not,[r]⟩ : Gate) :: Q)
    (signed : opCount isNotGate C.gates = 1) :
    ∃ g ∈ C.gates, Binary g ∧ i.val ∈ g.inputs := by
  classical
  by_contra none
  have legal : ∀ g ∈ P ++ (⟨.not,[r]⟩ : Gate) :: Q, Ok g := shape ▸ fan
  have binaries := other_gates_binary P Q ⟨.not,[r]⟩ legal rfl (shape ▸ signed)
  have avoid : ∀ g ∈ P ++ Q, (g.op = .and ∨ g.op = .or) ∧ i.val ∉ g.inputs := by
    intro g hg
    have mem : g ∈ C.gates := by
      rw [shape,List.mem_append,List.mem_cons]
      rcases List.mem_append.mp hg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact ⟨binaries g hg, fun hit => none ⟨g,mem,binaries g hg,hit⟩⟩
  obtain ⟨x,off,on⟩ := positive_rows i which
  let yon := List.ofFn (Function.update x i true)
  let yoff := List.ofFn (Function.update x i false)
  have difference : C.eval yon = true ∧ C.eval yoff = false :=
    ⟨(computes _).trans on,(computes _).trans off⟩
  have agree : AwayEq i.val yon yoff := input_agreement i x
  by_cases same : r = i.val
  · have ordered : AwayLE i.val yon yoff :=
      ⟨agree.1,fun j ne => le_of_eq (agree.2 j ne)⟩
    have bitOn : yon.getD i.val false = true := by
      change (List.ofFn (Function.update x i true)).getD i.val false = true
      rw [getD_ofFn]
      simp
    have bitOff : yoff.getD i.val false = false := by
      change (List.ofFn (Function.update x i false)).getD i.val false = false
      rw [getD_ofFn]
      simp
    have antitone := sole_direct_not_nonincrease i.val C.output P Q yon yoff ordered
      (by simpa [yon] using i.isLt) bitOn bitOff avoid out
    have shape' : C.gates = P ++ (⟨.not,[i.val]⟩ : Gate) :: Q := by simpa [same] using shape
    have h : C.eval yon ≤ C.eval yoff := by
      obtain ⟨gs,out⟩ := C
      change gs = _ at shape'
      rw [shape']
      exact antitone
    rw [difference.1,difference.2] at h
    exact (by decide : ¬ (true ≤ false)) h
  · have avoidsAll : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
      rw [shape]
      intro g hg
      simp only [List.mem_append,List.mem_cons] at hg
      rcases hg with h | rfl | h
      · exact (avoid g (List.mem_append.mpr (.inl h))).2
      · simpa using Ne.symm same
      · exact (avoid g (List.mem_append.mpr (.inr h))).2
    have eq := no_direct_reader_eval_eq C i.val yon yoff agree avoidsAll out
    exact (by decide : true ≠ false) (difference.1.symm.trans (eq.trans difference.2))

private theorem pin_length (i : Fin 8) : (twinPinStart i).1.length = 8 := by
  simp [twinPinStart]

private theorem not_reader_ne_pin (C : Circuit) (i : Fin 8) (which : i = 0 ∨ i = 3)
    (bound : erasedCount 7 C.gates (twinPinStart i) ≤ 1)
    (nonconstant : ∀ b, (elim 7 C.gates (twinPinStart i)).1.getD C.output (.inl false) ≠ .inl b)
    (live : LaterConsumer 8 C) (noComplement : NoComplementConsumer 8 C i.val)
    (fan : FanInTwo C) (signed : opCount isNotGate C.gates = 1)
    (P Q : List Gate) (r : Nat)
    (shape : C.gates = P ++ (⟨.not,[r]⟩ : Gate) :: Q)
    (b : Gate) (bmem : b ∈ C.gates) (bb : Binary b) (breads : i.val ∈ b.inputs) :
    r ≠ i.val := by
  rintro rfl
  let acc := twinPinStart i
  let nG : Gate := ⟨.not,[i.val]⟩
  have whereN : C.gates = P ++ nG :: Q := shape
  have inRange := twin_pin_raw_in_range i
  have fixed : acc.1.getD i.val (.inl false) = .inl false := twin_pin_raw_false i which
  have fixedOut := inverted_from_marked_not 7 P Q acc i.val [] false
      ((previous_status 7 acc P i.val inRange).trans fixed)
  have notOutput : C.output ≠ 8 + P.length := by
    intro same
    apply nonconstant true
    rw [whereN, same]
    simpa [acc,nG,pin_length] using fixedOut
  obtain ⟨h,hm,reads⟩ := live P Q nG whereN notOutput
  have allLegal : ∀ t ∈ P ++ nG :: Q, Ok t := whereN ▸ fan
  have hb : Binary h := other_gates_binary P Q nG allLegal rfl (whereN ▸ signed)
    h (List.mem_append.mpr (.inr hm))
  have avoids : i.val ∉ h.inputs := by
    intro hit
    exact noComplement P Q shape h hm hit reads
  obtain ⟨M,T,qsplit⟩ := List.append_of_mem hm
  let begin := P ++ nG :: M
  have all : C.gates = begin ++ h :: T := by
    rw [whereN,qsplit]
    simp [begin,List.append_assoc]
  have reads' : acc.1.length + P.length ∈ h.inputs := by simpa [acc,pin_length] using reads
  rw [all,List.mem_append,List.mem_cons] at bmem
  rcases bmem with inFront | rfl | inTail
  · obtain ⟨A,B,split⟩ := List.append_of_mem inFront
    have count := binary_then_direct_not_consumer_two_erased 7 A B T P M acc i.val []
      inRange fixed b h bb hb breads reads' (by simpa [begin,nG] using split.symm)
    have whole : C.gates = A ++ b :: B ++ h :: T := by
      rw [all,split] <;> simp [List.append_assoc]
    rw [whole] at bound
    change erasedCount 7 (A ++ b :: B ++ h :: T) acc ≤ 1 at bound
    omega
  · exact avoids breads
  · obtain ⟨A,B,split⟩ := List.append_of_mem inTail
    have count := direct_not_consumer_then_binary_two_erased 7 begin A B P M acc i.val []
      inRange fixed h b hb bb reads' breads rfl
    have whole : C.gates = begin ++ h :: A ++ b :: B := by rw [all,split]; simp [List.append_assoc]
    rw [whole] at bound
    change erasedCount 7 (begin ++ h :: A ++ b :: B) acc ≤ 1 at bound
    omega

private theorem and_reader_impossible (C : Circuit) (i : Fin 8) (which : i = 0 ∨ i = 3)
    (bound : erasedCount 7 C.gates (twinPinStart i) ≤ 1)
    (nonconstant : ∀ b, (elim 7 C.gates (twinPinStart i)).1.getD C.output (.inl false) ≠ .inl b)
    (live : LaterConsumer 8 C) (clean : CleanL 8 C.gates)
    (fan : FanInTwo C) (signed : opCount isNotGate C.gates = 1)
    (A B : List Gate) (r : Nat) (left : Bool)
    (shape : C.gates = A ++ (⟨.and,if left then [i.val,r] else [r,i.val]⟩ : Gate) :: B) :
    False := by
  let a : Gate := ⟨.and,if left then [i.val,r] else [r,i.val]⟩
  let acc := twinPinStart i
  have whereA : C.gates = A ++ a :: B := shape
  have inRange : i.val < acc.1.length := twin_pin_raw_in_range i
  have fixed : acc.1.getD i.val (.inl false) = .inl false := twin_pin_raw_false i which
  have zero (T : List Gate) :
      (elim 7 (A ++ a :: T) acc).1.getD (acc.1.length + A.length) (.inl false) = .inl false := by
    cases left
    · exact zero_from_marked_and_right 7 A T acc i.val r inRange fixed
    · exact zero_from_marked_and 7 A T acc i.val r inRange fixed
  have notOutput : C.output ≠ 8 + A.length := by
    intro same
    apply nonconstant false
    rw [whereA,same]
    simpa [acc,pin_length] using zero B
  obtain ⟨g,mem,reads⟩ := live A B a whereA notOutput
  obtain ⟨M,T,split⟩ := List.append_of_mem mem
  have whole : C.gates = (A ++ a :: M) ++ g :: T := by
    rw [whereA,split]
    simp [List.append_assoc]
  have legal : Ok g := fan g (by rw [whereA]; simp [mem])
  have op : Binary g ∨ g.op = .not := by
    rcases (show g.op = .and ∨ g.op = .or ∨ g.op = .not from by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using legal.1) with aop | oop | nop
    · exact Or.inl (Or.inl aop)
    · exact Or.inl (Or.inr oop)
    · exact Or.inr nop
  rcases op with gBinary | gNot
  · have readWire : acc.1.length + A.length ∈ g.inputs := by
      simpa [acc,pin_length] using reads
    have twice : 2 ≤ erasedCount 7 (A ++ a :: M ++ g :: T) acc := by
      cases left
      · exact and_then_binary_two_erased_right 7 A M T acc i.val r inRange fixed g gBinary readWire
      · exact and_then_binary_two_erased 7 A M T acc i.val r inRange fixed g gBinary readWire
    rw [whole] at bound
    have bound' : erasedCount 7 (A ++ a :: M ++ g :: T) acc ≤ 1 := by
      simpa [acc,List.append_assoc] using bound
    omega
  · let before := A ++ a :: M
    have wh : C.gates = before ++ g :: T := whole
    have hClean : CleanGate (8 + before.length) g :=
      clean_at_split 8 before T g (wh ▸ clean)
    obtain ⟨j,gj⟩ := clean_not_shape hClean gNot
    have wire : j = acc.1.length + A.length := by
      have h := reads
      rw [gj] at h
      simpa [acc,pin_length,eq_comm] using h
    let b : Gate := ⟨.not,[acc.1.length + A.length]⟩
    have gb : g = b := by simpa [b,wire] using gj
    have whB : C.gates = before ++ b :: T := by simpa [gb] using wh
    have once := inverted_from_marked_not 7 before T acc (acc.1.length + A.length) [] false
      (zero M)
    have notOut : C.output ≠ 8 + before.length := by
      intro same
      apply nonconstant true
      rw [whB,same]
      simpa [acc,pin_length,b] using once
    obtain ⟨h,hm,hr⟩ := live before T b whB notOut
    have allLegal : ∀ h ∈ before ++ b :: T, Ok h := whB ▸ fan
    have binary : Binary h := other_gates_binary before T b allLegal rfl (whB ▸ signed)
      h (List.mem_append.mpr (.inr hm))
    obtain ⟨U,V,hT⟩ := List.append_of_mem hm
    have index : acc.1.length + A.length + 1 + M.length = 8 + before.length := by
      simp [before,acc,pin_length] <;> omega
    have hx : acc.1.length + A.length + 1 + M.length ∈ h.inputs := by simpa [index] using hr
    have twice := and_then_not_then_binary_two_erased 7 A M U V acc i.val r left inRange fixed h binary hx
    dsimp only at twice
    have whole' : C.gates = A ++ a :: M ++ b :: U ++ h :: V := by
      rw [whB,hT]
      simp [before,List.append_assoc]
    rw [whole'] at bound
    change erasedCount 7 (A ++ a :: M ++ b :: U ++ h :: V) acc ≤ 1 at bound
    change 2 ≤ erasedCount 7 (A ++ a :: M ++ b :: U ++ h :: V) acc at twice
    omega

theorem sole_twin_or (lower : CofactorFloor) (C : Circuit)
    (fan : FanInTwo C) (signed : opCount isNotGate C.gates = 1) (budget : C.gates.length ≤ 15)
    (computes : ∀ x : Row, C.eval (List.ofFn x) = graph x)
    (clean : CleanL 8 C.gates) (live : LaterConsumer 8 C)
    (noRepeat : ∀ g ∈ C.gates, ∀ r : Nat, g.inputs ≠ [r,r])
    (i : Fin 8) (which : i = 0 ∨ i = 3)
    (out : C.output ≠ i.val) (noComplement : NoComplementConsumer 8 C i.val) :
    ∃ pre tail : List Gate, ∃ p : Nat,
      (C.gates = pre ++ (⟨.or,[i.val,p]⟩ : Gate) :: tail ∨
       C.gates = pre ++ (⟨.or,[p,i.val]⟩ : Gate) :: tail) ∧
      p ≠ i.val ∧ p < 8 + pre.length ∧ ∀ h ∈ pre ++ tail, i.val ∉ h.inputs := by
  have oneErase : erasedCount 7 C.gates (twinPinStart i) ≤ 1 :=
    at_most_one_erased_on_twin_pin lower C fan signed budget computes i which
  have nonconstant := twin_pin_output_is_not_constant C fan computes i which
  have hasNot : 0 < opCount isNotGate C.gates := by omega
  obtain ⟨ng,ngMem,flag⟩ := List.countP_pos_iff.mp hasNot
  obtain ⟨NP,NQ,splitN⟩ := List.append_of_mem ngMem
  have ngClean := clean_at_split 8 NP NQ ng (splitN ▸ clean)
  obtain ⟨nPort,nShape⟩ := clean_not_shape ngClean (op_of_not_flag ng flag)
  have shapeN : C.gates = NP ++ (⟨.not,[nPort]⟩ : Gate) :: NQ := by rw [splitN,nShape]
  obtain ⟨g,gm,binary,reads⟩ := has_binary_reader C fan computes i which out NP NQ nPort shapeN signed
  have notAvoid := not_reader_ne_pin C i which oneErase nonconstant live noComplement
    fan signed NP NQ nPort shapeN g gm binary reads
  have allNotAvoid (h : Gate) (hm : h ∈ C.gates) (hn : h.op = .not) : i.val ∉ h.inputs := by
    have legal : ∀ k ∈ NP ++ (⟨.not,[nPort]⟩ : Gate) :: NQ, Ok k := shapeN ▸ fan
    have others := other_gates_binary NP NQ ⟨.not,[nPort]⟩ legal rfl (shapeN ▸ signed)
    rw [shapeN,List.mem_append,List.mem_cons] at hm
    rcases hm with inFront | rfl | inTail
    · rcases others h (List.mem_append.mpr (.inl inFront)) with e | e <;> simp_all
    · simpa using Ne.symm notAvoid
    · rcases others h (List.mem_append.mpr (.inr inTail)) with e | e <;> simp_all
  obtain ⟨A,B,splitG⟩ := List.append_of_mem gm
  have gClean := clean_at_split 8 A B g (splitG ▸ clean)
  obtain ⟨p,hports⟩ := clean_binary_shape gClean binary i.val reads
  have orOp : g.op = .or := by
    rcases binary with hand | hor
    · exfalso
      rcases hports with h | h
      · apply and_reader_impossible C i which oneErase nonconstant live clean fan signed A B p true
        rw [splitG]
        have he : g = ⟨.and,[i.val,p]⟩ := by cases g; simp_all
        simp [he]
      · apply and_reader_impossible C i which oneErase nonconstant live clean fan signed A B p false
        rw [splitG]
        have he : g = ⟨.and,[p,i.val]⟩ := by cases g; simp_all
        simp [he]
    · exact hor
  refine ⟨A,B,p,?_,?_,?_,?_⟩
  · rcases hports with h | h
    · left; rw [splitG]
      have he : g = ⟨.or,[i.val,p]⟩ := by cases g; simp_all
      rw [he]
    · right; rw [splitG]
      have he : g = ⟨.or,[p,i.val]⟩ := by cases g; simp_all
      rw [he]
  · rintro rfl
    exact noRepeat g gm i.val (hports.elim id id)
  · exact gClean.lt p (by rcases hports with h | h <;> simp [h])
  · intro h hm
    have hh : h ∈ C.gates := by
      rw [splitG,List.mem_append,List.mem_cons]
      rcases List.mem_append.mp hm with inFront | inTail
      · exact Or.inl inFront
      · exact Or.inr (Or.inr inTail)
    have hop : h.op = .and ∨ h.op = .or ∨ h.op = .not := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (fan h hh).1
    rcases hop with e | e | e
    · exact other_binary_gates_avoid 7 i.val (twinPinStart i)
        (twin_pin_raw_in_range i) (twin_pin_raw_false i which)
        A B g (Or.inr orOp) reads (splitG ▸ oneErase)
        h hm (Or.inl e)
    · exact other_binary_gates_avoid 7 i.val (twinPinStart i)
        (twin_pin_raw_in_range i) (twin_pin_raw_false i which)
        A B g (Or.inr orOp) reads (splitG ▸ oneErase)
        h hm (Or.inr e)
    · exact allNotAvoid h hh e

private theorem unique_reader_split (raw : Nat) (L A B X Y : List Gate) (g h : Gate)
    (one : L = A ++ g :: B) (other : L = X ++ h :: Y)
    (avoid : ∀ t ∈ A ++ B, raw ∉ t.inputs) (reads : raw ∈ h.inputs) :
    A = X ∧ g = h ∧ B = Y := by
  have atX : L[X.length]? = some h := by
    rw [other,List.getElem?_append_right le_rfl]
    simp
  have len : A.length = X.length := by
    rcases Nat.lt_trichotomy X.length A.length with small | same | large
    · have atA : A[X.length]? = some h := by
        rwa [one,List.getElem?_append_left small] at atX
      exact (avoid h (List.mem_append.mpr (.inl (List.mem_of_getElem? atA))) reads).elim
    · exact same.symm
    · have atB : B[X.length - (A ++ [g]).length]? = some h := by
        rw [show L = (A ++ [g]) ++ B by rw [one]; simp [List.append_assoc],
          List.getElem?_append_right (by simp; omega)] at atX
        exact atX
      exact (avoid h (List.mem_append.mpr (.inr (List.mem_of_getElem? atB))) reads).elim
  obtain ⟨eqA,eqRest⟩ := List.append_inj (one.symm.trans other) len
  simp only [List.cons.injEq] at eqRest
  exact ⟨eqA,eqRest.1,eqRest.2⟩

theorem reader_shape_at (C : Circuit) (raw : Nat)
    (found : ∃ pre tail : List Gate, ∃ p : Nat,
      (C.gates = pre ++ (⟨.or,[raw,p]⟩ : Gate) :: tail ∨
       C.gates = pre ++ (⟨.or,[p,raw]⟩ : Gate) :: tail) ∧
      p ≠ raw ∧ p < 8 + pre.length ∧ ∀ h ∈ pre ++ tail, raw ∉ h.inputs) :
    (∃ g ∈ C.gates, raw ∈ g.inputs) ∧
    ∀ pre tail g, C.gates = pre ++ g :: tail → raw ∈ g.inputs →
      ∃ p, p ≠ raw ∧ p < 8 + pre.length ∧
        (g = (⟨.or,[raw,p]⟩ : Gate) ∨ g = (⟨.or,[p,raw]⟩ : Gate)) ∧
        ∀ h ∈ pre ++ tail, raw ∉ h.inputs := by
  obtain ⟨A,B,p,shape,ne,prior,avoid⟩ := found
  rcases shape with one | one
  · let g₀ : Gate := ⟨.or,[raw,p]⟩
    refine ⟨⟨g₀,by rw [one]; simp [g₀],by simp [g₀]⟩,?_⟩
    intro X Y h split reads
    obtain ⟨rfl,rfl,rfl⟩ := unique_reader_split raw C.gates A B X Y g₀ h one split avoid reads
    exact ⟨p,ne,prior,Or.inl rfl,avoid⟩
  · let g₀ : Gate := ⟨.or,[p,raw]⟩
    refine ⟨⟨g₀,by rw [one]; simp [g₀],by simp [g₀]⟩,?_⟩
    intro X Y h split reads
    obtain ⟨rfl,rfl,rfl⟩ := unique_reader_split raw C.gates A B X Y g₀ h one split avoid reads
    exact ⟨p,ne,prior,Or.inr rfl,avoid⟩

end PNP59677Restriction.ReaderClassification

namespace PNP59677Restriction.TwinTrace

open PEqualNP.CircuitLowerBounds CircuitProof SoleReader MinimumTools PNP59677TwinPivot

theorem minimum_later_consumer (C : Circuit) (low : Minimum C) : LaterConsumer 8 C := by
  intro P Q g decomp notOut
  cases C with
  | mk gs o =>
    change gs = P ++ g :: Q at decomp
    subst gs
    exact (needed_gate P Q g o low).resolve_left notOut

theorem minimum_no_repeated_input (C : Circuit) (low : Minimum C) (clean : CleanL 8 C.gates) :
    ∀ g ∈ C.gates, ∀ r : Nat, g.inputs ≠ [r,r] := by
  intro g mem r same
  obtain ⟨P,Q,form⟩ := List.append_of_mem mem
  have cg := clean_at_split 8 P Q g (form ▸ clean)
  have binary : g.op = .and ∨ g.op = .or := by
    rcases cg with ⟨_,u,_,input⟩ | ⟨op,_⟩
    · rw [input] at same
      simp at same
    · exact op
  cases C with
  | mk gs o =>
    change gs = P ++ g :: Q at form
    subst gs
    exact repeated_input_is_impossible P Q g o r low binary same

theorem minimum_no_complement (C : Circuit) (low : Minimum C) (clean : CleanL 8 C.gates)
    (raw : Fin 8) : NoComplementConsumer 8 C raw.val := by
  intro P Q decomp h hmem hraw hnot
  let N : Gate := ⟨.not,[raw.val]⟩
  let wire := 8+P.length
  obtain ⟨A,B,put⟩ := List.append_of_mem hmem
  let pre := P ++ [N] ++ A
  have full : C.gates = pre ++ h :: B := by
    simp [decomp,put,pre,N,List.append_assoc]
  have hg := clean_at_split 8 pre B h (full ▸ clean)
  have distinct : raw.val ≠ wire := by have := raw.isLt; dsimp [wire]; omega
  obtain ⟨ops,a,b,_,_,ports⟩ : (h.op = .and ∨ h.op = .or) ∧
      ∃ a b, a < 8+pre.length ∧ b < 8+pre.length ∧ h.inputs = [a,b] := by
    rcases hg with ⟨_,r,_,rports⟩ | b
    · rw [rports] at hraw hnot
      simp only [List.mem_singleton] at hraw hnot
      exact (distinct (hraw.trans hnot.symm)).elim
    · exact b
  have either : h.inputs = [raw.val,wire] ∨ h.inputs = [wire,raw.val] := by
    have rawPort : raw.val = a ∨ raw.val = b := by simpa [ports] using hraw
    have notPort : wire = a ∨ wire = b := by simpa [ports,wire] using hnot
    rcases rawPort with ha | hb <;> rcases notPort with hc | hd
    · exact (distinct (ha.trans hc.symm)).elim
    · exact Or.inl (by rw [ports,← ha,← hd])
    · exact Or.inr (by rw [ports,← hc,← hb])
    · exact (distinct (hb.trans hd.symm)).elim
  have negBit (x : Row) : (wiresFrom pre (List.ofFn x)).getD wire false = !(x raw) := by
    let w := wiresFrom P (List.ofFn x)
    have wlen : w.length = wire := by simp [w,wire,length_wiresFrom]
    have eq : wiresFrom pre (List.ofFn x) = wiresFrom A (w ++ [!(x raw)]) := by
      simp only [pre,wiresFrom_append]
      change wiresFrom A (w ++ [GateOp.not.eval [w.getD raw.val false]]) = _
      rw [get_raw P x raw]
      rfl
    rw [eq]
    obtain ⟨t,k,_⟩ := wiresFrom_prefix A (w ++ [!(x raw)])
    rw [k,List.getD_append _ _ _ _ (by simp [wlen]),←wlen,getD_snoc_eq]
  have impossible (c : Bool) (pointwise : ∀ x, ahead pre h x = c) : False := by
    cases C with
    | mk gs o =>
      change gs = pre ++ h :: B at full
      subst gs
      exact constant_gate_is_impossible pre B h o low c pointwise
  rcases ops with andOp | orOp
  · apply impossible false
    intro x
    rcases either with e | e
    · unfold ahead
      rw [andOp,e]
      simp only [List.map_cons, List.map_nil, GateOp.eval]
      rw [get_raw pre x raw,negBit x]
      cases x raw <;> rfl
    · unfold ahead
      rw [andOp,e]
      simp only [List.map_cons, List.map_nil, GateOp.eval]
      rw [get_raw pre x raw,negBit x]
      cases x raw <;> rfl
  · apply impossible true
    intro x
    rcases either with e | e
    · unfold ahead
      rw [orOp,e]
      simp only [List.map_cons, List.map_nil, GateOp.eval]
      rw [get_raw pre x raw,negBit x]
      cases x raw <;> rfl
    · unfold ahead
      rw [orOp,e]
      simp only [List.map_cons, List.map_nil, GateOp.eval]
      rw [get_raw pre x raw,negBit x]
      cases x raw <;> rfl

end PNP59677Restriction.TwinTrace

namespace PNP59677Restriction.TwinSweep

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PNP59677TwinPivot
open PNP59435AliasTail CircuitProof Restrict TwinTrace MinimumTools

def ReadShape (C : Circuit) (raw : Nat) : Prop :=
  (∃ g ∈ C.gates, raw ∈ g.inputs) ∧
  ∀ pre tail g, C.gates = pre ++ g :: tail → raw ∈ g.inputs →
    ∃ p, p ≠ raw ∧ p < 8+pre.length ∧ (g = sweepOr raw p ∨ g = sweepOr p raw) ∧
      (∀ h ∈ pre ++ tail, raw ∉ h.inputs)

private def hits (g : Gate) : Prop := 0 ∈ g.inputs ∨ 3 ∈ g.inputs

private theorem earliest (l : List Gate) (ex : ∃ g ∈ l, hits g) :
    ∃ pre g tail, l = pre ++ g :: tail ∧ hits g ∧ ∀ h ∈ pre, ¬ hits h := by
  classical
  induction l with
  | nil => simp at ex
  | cons h l ih =>
    by_cases hr : hits h
    · exact ⟨[],h,l,rfl,hr,by simp⟩
    · obtain ⟨g,ig,yes⟩ := ex
      have rest : g ∈ l := (List.mem_cons.mp ig).resolve_left (fun e => hr (e ▸ yes))
      obtain ⟨a,g,b,e,hit,none⟩ := ih ⟨g,rest,yes⟩
      exact ⟨h::a,g,b,by simp [e],hit,by simpa using ⟨hr,none⟩⟩

private theorem rebuilt_eval {C : Circuit} {gs : List Gate} {o : Nat}
    (gatesEq : C.gates = gs) (outEq : C.output = o) (x : List Bool) :
    (Circuit.mk gs o).eval x = C.eval x := by
  cases C with
  | mk oldGates oldOutput =>
    change oldGates = gs at gatesEq
    change oldOutput = o at outEq
    subst oldGates
    subst oldOutput
    rfl

private theorem condition_on_both (C : Circuit) (pre tail : List Gate) (p : Nat) (raw : Fin 8)
    (twin : raw = 0 ∨ raw = 3) (pne : p ≠ raw.val)
    (gatesEq : C.gates = pre ++ sweepOr raw.val p :: tail)
    (nonread : ∀ h ∈ pre ++ tail, raw.val ∉ h.inputs)
    (other_avoid : p = (otherTwin raw).val → ∀ h ∈ pre ++ tail, p ∉ h.inputs)
    (good : Good C) : p ≠ 0 ∧ p ≠ 3 := by
  have bothRaw := output_not_input C good
  have hout : C.output ≠ 0 ∧ C.output ≠ 3 := ⟨by omega, by omega⟩
  rcases twin with rfl | rfl
  · refine ⟨pne, ?_⟩
    intro hp
    have rawValue : (0 : Fin 8).val = 0 := by decide
    have oa := other_avoid (by simpa [otherTwin] using hp)
    have hg : C.gates = pre ++ (⟨.or,[0,3]⟩ : Gate) :: tail := by
      simpa only [hp,rawValue,sweepOr,disjoin] using gatesEq
    have eq : ∀ x : Row, (Circuit.mk (pre ++ ⟨.or,[0,3]⟩ :: tail) C.output).eval (List.ofFn x) = graph x := by
      intro x
      exact (rebuilt_eval hg rfl _).trans (good.2.2 x)
    apply common_reader_impossible pre tail C.output _ hout eq
    intro g hmem i hi
    refine ⟨?_, ?_⟩
    · intro e
      apply nonread g hmem
      simpa only [e,rawValue] using hi
    · intro e
      apply oa g hmem
      simpa only [hp,e] using hi
  · refine ⟨?_, pne⟩
    intro hp
    have rawValue : (3 : Fin 8).val = 3 := by decide
    have oa := other_avoid (by simpa [otherTwin] using hp)
    have hg : C.gates = pre ++ (⟨.or,[3,0]⟩ : Gate) :: tail := by
      simpa only [hp,rawValue,sweepOr,disjoin] using gatesEq
    have eq : ∀ x : Row, (Circuit.mk (pre ++ ⟨.or,[0,3]⟩ :: tail) C.output).eval (List.ofFn x) = graph x := by
      intro x
      exact (swap_reader pre tail 0 3 C.output x).trans
        ((rebuilt_eval hg rfl _).trans (good.2.2 x))
    apply common_reader_impossible pre tail C.output _ hout eq
    intro g hmem i hi
    refine ⟨?_, ?_⟩
    · intro e
      apply oa g hmem
      simpa only [hp,e] using hi
    · intro e
      apply nonread g hmem
      simpa only [e,rawValue] using hi

def Small (C : Circuit) : Prop :=
  Minimum C ∧ CleanL 8 C.gates ∧ opCount isNotGate C.gates = 1 ∧ C.gates.length ≤ 15

theorem no_small_signed_of_reader_classification
    (classification : ∀ C, Small C → ∀ raw : Fin 8, (raw = 0 ∨ raw = 3) → ReadShape C raw.val) :
    ¬ ∃ C, Small C := by
  intro witness
  let Accepted (C : Circuit) (k : Nat) := Small C ∧ HasCarryTail 8 k C
  apply sweep_no_infinite_progress Accepted 15 ?_ ?_
    (by obtain ⟨C,h⟩ := witness; exact ⟨C,0,h,carryTail_zero 8 C⟩)
  · intro C k h
    exact (carryTail_bound h.2).trans h.1.2.2.2
  · intro C k h
    obtain ⟨small,front,tail,carry,listEq,tailLen,chain,outEq⟩ := h
    rcases small with ⟨minimal,clean,count,limit⟩
    have s : Small C := ⟨minimal,clean,count,limit⟩
    have t0 := classification C s 0 (Or.inl rfl)
    have t3 := classification C s 3 (Or.inr rfl)
    have tailAvoid (raw : Fin 8) : ∀ g ∈ tail, raw.val ∉ g.inputs := by
      let x : Row := fun j => decide (raw = j)
      have rejects : (Circuit.mk (front ++ tail) (carriedWire (8+front.length) carry tail)).eval
          (List.ofFn x) = false := by
        have old := minimal.1.2.2 x
        rw [singleton_negative raw] at old
        exact (rebuilt_eval listEq outEq _).trans old
      exact sweep_tail_no_reader 8 front tail carry raw.val chain (List.ofFn x) (by simp) raw.isLt
        (by rw [getD_ofFn 8 x false raw]; simp [x]) rejects
    obtain ⟨r,rmem,rhit⟩ := t0.1
    rw [listEq,List.mem_append] at rmem
    have inFront := rmem.resolve_right (fun hr => tailAvoid 0 r hr rhit)
    obtain ⟨a,g,b,frontEq,has,earlier⟩ := earliest front ⟨r,inFront,Or.inl rhit⟩
    have full : C.gates = a ++ g :: (b ++ tail) := by simp [listEq,frontEq,List.append_assoc]
    obtain ⟨raw,twin,reads⟩ : ∃ raw : Fin 8, (raw = 0 ∨ raw = 3) ∧ raw.val ∈ g.inputs := by
      rcases has with hh | hh
      · exact ⟨0,Or.inl rfl,hh⟩
      · exact ⟨3,Or.inr rfl,hh⟩
    obtain ⟨p,ne,prior,order,exclusive⟩ := (classification C s raw twin).2 a (b++tail) g full reads
    have other : ReadShape C (otherTwin raw).val := by
      rcases twin with e | e
      · have val : (otherTwin raw).val = 3 := by simp [e, otherTwin]
        rw [val]
        exact t3
      · have val : (otherTwin raw).val = 0 := by simp [e, otherTwin]
        rw [val]
        exact t0
    have rawEarly : raw.val < 8+a.length := by have := raw.isLt; omega
    have graphOld (x : Row) : (Circuit.mk (a ++ g :: (b ++ tail)) C.output).eval (List.ofFn x) = graph x := by
      exact (rebuilt_eval full rfl _).trans (minimal.1.2.2 x)
    have graphNew (x : Row) : (Circuit.mk (a ++ sweepOr raw.val p :: (b ++ tail)) C.output).eval
        (List.ofFn x) = graph x := by
      rcases order with eq | eq
      · simpa only [eq] using graphOld x
      · exact (sweep_swap_or_eval a (b++tail) raw.val p C.output (List.ofFn x)).symm.trans (by simpa only [eq] using graphOld x)
    have cleanNew : CleanL 8 (a ++ sweepOr raw.val p :: (b ++ tail)) := by
      rw [full] at clean
      rcases order with eq | eq
      · simpa only [eq] using clean
      · exact sweep_swap_or_clean (by simpa only [eq] using clean) rawEarly prior
    have newCount : opCount isNotGate (a ++ sweepOr raw.val p :: (b ++ tail)) = 1 := by
      have oldCount := count
      rw [full] at oldCount
      rcases order with e | e <;> rw [e] at oldCount <;>
        simpa [opCount_append,opCount_cons,sweepOr,disjoin] using oldCount
    have hg : Good ⟨a ++ sweepOr raw.val p :: (b ++ tail),C.output⟩ := by
      refine ⟨clean_fan 8 _ _ cleanNew, ?_, graphNew⟩
      change opCount isNotGate (a ++ sweepOr raw.val p :: (b++tail)) ≤ 1
      exact newCount.le
    have avoidOther (e : p = (otherTwin raw).val) : ∀ h ∈ a ++ (b++tail), p ∉ h.inputs := by
      have hitsOther : (otherTwin raw).val ∈ g.inputs := by
        rcases order with go | go <;> rw [go] <;> simp [sweepOr,disjoin,e]
      obtain ⟨_,_,_,_,avoid⟩ := other.2 _ _ _ full hitsOther
      simpa only [e] using avoid
    have distinctPorts := condition_on_both ⟨a ++ sweepOr raw.val p :: (b++tail), C.output⟩ a (b++tail) p raw twin ne rfl exclusive avoidOther hg
    let D := sweepMove 8 a (b++tail) raw.val p C.output
    have noTwinBefore : ∀ g ∈ a, ∀ i ∈ g.inputs, i ≠ 0 ∧ i ≠ 3 := by
      intro g hg i hi
      refine ⟨?_, ?_⟩
      · intro e
        exact earlier g hg (Or.inl (by simpa only [e] using hi))
      · intro e
        exact earlier g hg (Or.inr (by simpa only [e] using hi))
    have dominated := earliest_reader_dominates raw twin a (b++tail) p C.output
      noTwinBefore
      (fun g hg => exclusive g (by simp [hg])) distinctPorts (by have ho := output_not_input C minimal.1; have hr := raw.isLt; omega) graphNew
    have activeClean := sweep_move_clean 8 a (b++tail) raw.val p C.output cleanNew rawEarly prior
      (by simpa [full] using output_in_range C minimal.1)
    have dSize : D.size = C.size := by
      calc
        D.size = (Circuit.mk (a ++ sweepOr raw.val p :: (b++tail)) C.output).size :=
          move_to_output_size 8 a (b++tail) raw.val p C.output
        _ = C.size := by simp only [Circuit.size, full, List.length_append, List.length_cons]
    have signed : opCount isNotGate D.gates = 1 :=
      (sweep_move_not_count 8 a (b++tail) raw.val p C.output).trans newCount
    have dGood : Good D := ⟨clean_fan 8 _ _ activeClean, signed.le,
      sweep_move_computes a (b++tail) raw.val p C.output graph rawEarly prior graphNew dominated⟩
    have dTail : HasCarryTail 8 (k+1) D := by
      rw [← tailLen]
      have fl : front.length = a.length + 1 + b.length := by simp [frontEq]; omega
      rw [fl] at chain outEq
      exact sweep_move_carryTail 8 a b tail raw.val p C.output carry (by simpa [Nat.add_assoc] using chain)
        (by simpa [Nat.add_assoc] using outEq)
    have dMinimum : Minimum D := ⟨dGood, fun E eh => by
      rw [dSize]
      exact minimal.2 E eh⟩
    have dLimit : D.gates.length ≤ 15 := by
      change D.size ≤ 15
      rw [dSize]
      exact limit
    exact ⟨D,⟨dMinimum,activeClean,signed,dLimit⟩,dTail⟩

end PNP59677Restriction.TwinSweep

namespace PNP59677Restriction.TwinSweep

open PEqualNP.CircuitLowerBounds
open CircuitProof MinimumTools TwinTrace TwinPinBound ReaderClassification

theorem read_shape_of_floor (lower : CofactorFloor) (C : Circuit)
    (minimum : Minimum C) (clean : CleanL 8 C.gates)
    (signed : opCount isNotGate C.gates = 1) (small : C.gates.length ≤ 15)
    (raw : Fin 8) (twin : raw = 0 ∨ raw = 3) : ReadShape C raw.val := by
  have notRaw : C.output ≠ raw.val := by
    intro same
    have output := output_not_input C minimum.1
    rw [same] at output
    exact (Nat.not_lt_of_ge output) raw.isLt
  have localShape := sole_twin_or lower C minimum.1.1 signed small minimum.1.2.2 clean
    (minimum_later_consumer C minimum) (minimum_no_repeated_input C minimum clean) raw twin notRaw
    (minimum_no_complement C minimum clean raw)
  exact reader_shape_at C raw.val localShape

theorem no_small_signed_of_pin_floor (lower : CofactorFloor) :
    ¬ ∃ C : Circuit, Minimum C ∧ CleanL 8 C.gates ∧
      opCount isNotGate C.gates = 1 ∧ C.gates.length ≤ 15 := by
  apply no_small_signed_of_reader_classification
  intro C h raw twin
  exact read_shape_of_floor lower C h.1 h.2.1 h.2.2.1 h.2.2.2 raw twin

end PNP59677Restriction.TwinSweep

namespace PNP59677Restriction.Finish

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PNP59677TwinPivot
open CircuitProof MinimumTools TwinSweep TwinPinBound

def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false
lemma isNotOp_eq_true (g : Gate) : isNotOp g = true ↔ g.op = GateOp.not := by
  cases g with | mk op ins => cases op <;> simp [isNotOp]
lemma countP_not_le_one (gs : List Gate)
    (huniq : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    gs.countP isNotOp ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hgn : g.op = GateOp.not
    · have hrest : gs.countP isNotOp = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hx
        intro hxn
        have heq := huniq ⟨0, by simp⟩ ⟨idx.val + 1, by simp [idx.isLt]⟩ hgn ((isNotOp_eq_true _).1 hxn)
        simp at heq
      simp [(isNotOp_eq_true g).2 hgn, hrest]
    · have hle := ih (fun i j hi hj => by
        have heq := huniq ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hgnf : isNotOp g = false := Bool.eq_false_iff.2 fun h => hgn ((isNotOp_eq_true g).1 h)
      simp [hgnf, hle]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem upper_bound : ∃ (gates : List Gate) (o : ℕ),
    (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    gates.length ≤ 16 ∧
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = graph x := by
  refine ⟨[⟨.or, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [9, 16]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 20]⟩], 23, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

def Monotone (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem monotone_of_zero (C : Circuit) (fan : FanInTwo C)
    (zero : opCount isNotGate C.gates = 0) : Monotone C := by
  intro g hg
  have notGate : g.op ≠ GateOp.not := by
    intro gn
    have positive : 0 < opCount isNotGate C.gates :=
      List.countP_pos_iff.mpr ⟨g,hg,by simp [isNotGate,gn]⟩
    omega
  obtain ⟨ops,small⟩ := fan g hg
  exact ⟨ops.imp_right (fun other => other.resolve_right notGate),small⟩

theorem replace_with_monotone (floor : CofactorFloor) (C : Circuit)
    (good : Good C) :
    ∃ D : Circuit, Monotone D ∧ D.size ≤ C.size ∧ ∀ x : Row, D.eval (List.ofFn x) = graph x := by
  obtain ⟨D, minimum, smaller⟩ := exists_minimum C good
  obtain ⟨E, norm, same, clean⟩ := normalize_minimum D minimum
  have bound : E.size ≤ C.size := same.le.trans smaller
  by_cases zero : opCount isNotGate E.gates = 0
  · exact ⟨E,monotone_of_zero E norm.1.1 zero,bound,norm.1.2.2⟩
  · have maxOne := norm.1.2.1
    have one : opCount isNotGate E.gates = 1 := by omega
    have large : 16 ≤ E.size := by
      by_contra! short
      exact no_small_signed_of_pin_floor floor ⟨E,norm,clean,one,by change E.size ≤ 15; omega⟩
    obtain ⟨gates,o,mono,upper,ev⟩ := upper_bound
    exact ⟨⟨gates,o⟩,mono,upper.trans (large.trans bound),ev⟩

end PNP59677Restriction.Finish

namespace PNP59677Restriction.Finish

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitProof TwinPinBound

private theorem certified_floor : CofactorFloor := by
  let core := CofactorCertificate.Core.sevenFloor
    CofactorCertificate.Core.iroot
  let coreOne := CofactorCertificate.Core.sevenWithNotFloor
    CofactorCertificate.Core.iroot CofactorCertificate.Core.iroot_one
  exact binary_floor_of_total_floors core coreOne

end PNP59677Restriction.Finish

end PEqualNP.Outside.L_meta_59677

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_59677.PNP59677TwinPivot PEqualNP.Outside.L_meta_59677.PNP59677Restriction.CircuitProof PEqualNP.Outside.L_meta_59677.PNP59677Restriction.MinimumTools PEqualNP.Outside.L_meta_59677.PNP59677Restriction.Finish in
theorem PEqualNP.Outside.L_meta_59677 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  have lower := PEqualNP.Outside.L_meta_59677.PNP59677Restriction.Finish.certified_floor
  intro gates output legal unique computes
  let C : Circuit := ⟨gates,output⟩
  have count : opCount isNotGate gates ≤ 1 := by
    change gates.countP isNotOp ≤ 1
    exact countP_not_le_one gates unique
  have good : Good C :=
    ⟨legal,count,fun x => (computes x).trans (graph_is_leased_predicate x).symm⟩
  obtain ⟨D,monotone,budget,evaluates⟩ := replace_with_monotone lower C good
  exact ⟨D.gates,D.output,monotone,budget,
    fun x => (evaluates x).trans (graph_is_leased_predicate x)⟩
