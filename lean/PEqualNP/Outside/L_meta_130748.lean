import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_meta_130748.PorTransfer
def bnS (a b : Nat) : Nat := Nat.lor (Nat.shiftLeft a 64) b
def bn0 := (bnS 0x402010080 0x4020100804020100)
def bn1 := (bnS 0x4020100 0x8040201008040201)
def bn2 := (bnS 0x1 0xc6954cf38d144081)
def bn3 := (bnS 0x802008020 0x802008020080200)
def bn4 := (bnS 0x4010040 0x1004010040100401)
def bn5 := (bnS 0x400801002 0x40080100200400)
def bn6 := (bnS 0x1002004 0x80100200400801)
def bn7 := (bnS 0x2 0x28606d95942891c3)
def bn8 := (bnS (bnS 0x8008 0x80080080080080) 0x800800800800800)
def bn9 := (bnS (bnS 0x10 0x100100100100100) 0x1001001001001001)
def bn10 := (bnS 0x7d 0xc6954cf38d204081)
def bn11 := (bnS 0x8a 0x181b6565102891c3)
def bn12 := (bnS 0xfffffffff 0xffffffffffffffff)
def bn13 := (bnS 0x7ffffffff 0xffffffffffffffff)
def bn14 := (bnS (bnS 0xffff 0xffffffffffffffff) 0xffffffffffffffff)
def bn15 := (bnS 0x2082082082 0x820820820820820)
def bn16 := (bnS 0x218638e38e 0x38e38e38e3861861)
def bn17 := (bnS (bnS 0xe0 0xe00e00e00e00e00) 0xe00e00e00e00e00e)
def bn18 := (bnS 0x100000 0x1000)
def bn19 := (bnS 0xfffff 0xffff000000000000)
def bn20 := (bnS (bnS 0x100 0x1001001001001001) 0x10010010010010)
def bn21 := (bnS 0x100004104 0x0)
def bn22 := (bnS 0xffffff00000 0x0)
def bn23 := (bnS (bnS 0x600 0x6006006006006006) 0x60060060060060)
def bn24 := (bnS (bnS 0xf 0xfffff00000000000) 0x0)
def bn25 := (bnS (bnS 0x1801 0x8018018018018018) 0x180180180180180)
def bn26 := (bnS 0x4000000 0x1040000000000)
def bn27 := (bnS (bnS 0xfff0 0x0) 0x0)
def bn28 := (bnS (bnS 0xe00e 0xe00e00e00e00e0) 0xe00e00e00e00e00)
def bn29 := (bnS (bnS 0xfff0 0xfff00000) 0xfff000000000fff)
def bn30 := (bnS (bnS 0x820 0x8208208208208208) 0x2082082082082082)
def bn31 := (bnS 0xfff000000000ff 0xf000fff000fff000)
def bn32 := (bnS (bnS 0x2202 0x2022022022022022) 0x220220220220220)
def bn33 := (bnS 0x4000 0x1000000040000000)
def bn34 := (bnS 0xfff000fff00 0x0)
def bn35 := (bnS (bnS 0x5055 0x550550550550550) 0x5505505505505505)
def bn36 := (bnS 0x100 0x40000001000000)
def bn37 := (bnS (bnS 0xf 0xff00000000000000) 0xfff000000)
def bn38 := (bnS (bnS 0x8588 0x5885885885885885) 0x8858858858858858)
def bn39 := (bnS 0x100004 0x40000000000)
def bn40 := (bnS 0x2082186186 0x1862862861860820)
def bn41 := (bnS 0x208218a186 0x28618618a1860820)
def bn42 := (bnS 0x2082186286 0x18a1861862860820)
def bn43 := (bnS 0x208228618a 0x18618a1861860820)
def bn44 := (bnS 0x2082186186 0x1861861861860820)
def bn45 := (bnS 0x2082286186 0x1862862861821820)
def bn46 := (bnS 0x208228a186 0x28618618a1821820)
def bn47 := (bnS 0x2082286286 0x18a1861862821820)
def bn48 := (bnS 0x208238618a 0x18618a1861821820)
def bn49 := (bnS 0x2082286186 0x1861861861821820)
def bn50 := (bnS 0x218218a28a 0x1862862861820820)
def bn51 := (bnS 0x218218e28a 0x28618618a1820820)
def bn52 := (bnS 0x218218a38a 0x18a1861862820820)
def bn53 := (bnS 0x218228a28e 0x18618a1861820820)
def bn54 := (bnS 0x218218a28a 0x1861861861820820)
def bn55 := (bnS 0x2082186186 0x28a2862861820860)
def bn56 := (bnS 0x208218a186 0x38a18618a1820860)
def bn57 := (bnS 0x2082186286 0x28e1861862820860)
def bn58 := (bnS 0x208228618a 0x28a18a1861820860)
def bn59 := (bnS 0x2082186186 0x28a1861861820860)
def bn60 := (bnS 0x2086186186 0x18638a2861820820)
def bn61 := (bnS 0x208618a186 0x28628a18a1820820)
def bn62 := (bnS 0x2086186286 0x18a28a1862820820)
def bn63 := (bnS 0x208628618a 0x18628e1861820820)
def bn64 := (bnS 0x2086186186 0x18628a1861820820)
def bn65 := (bnS 0x2082186186 0x18628638a2820821)
def bn66 := (bnS 0x208218a186 0x28618628e2820821)
def bn67 := (bnS 0x2082186286 0x18a18628a3820821)
def bn68 := (bnS 0x208228618a 0x18618a28a2820821)
def bn69 := (bnS 0x2082186186 0x18618628a2820821)
def bn70 := (bnS 0x2082186186 0x1862862861820820)
def bn71 := (bnS 0x208218a186 0x28618618a1820820)
def bn72 := (bnS 0x2082186286 0x18a1861862820820)
def bn73 := (bnS 0x208228618a 0x18618a1861820820)
def bn74 := (bnS 0x2082186186 0x1861861861820820)
def bn75 := (bnS (bnS 0x22e2 0x2e22e22e22e22e22) 0xe22e22e22e22e22e)
def bn76 := (bnS 0x208228218a 0x8618a1821860820)
def bn77 := (bnS 0xfff000fff00 0xfff000000000)
def bn78 := (bnS (bnS 0x50f5 0xf50f50f50f50f50) 0xf50f50f50f50f50f)
def bn79 := (bnS 0x208228608a 0x18218a1860860820)
def bn80 := (bnS (bnS 0xfff0 0xffffffff) 0xffff000000000fff)
def bn81 := (bnS (bnS 0x920 0x9209209209209209) 0x2092092092092092)
def bn82 := (bnS 0x208228618a 0x18608a0861860820)
def bn83 := (bnS 0xfff000000fffff 0xfffffff000fff000)
def bn84 := (bnS (bnS 0x2302 0x3023023023023023) 0x230230230230230)
def bn85 := (bnS 0x4000 0x0)
def bn86 := (bnS (bnS 0xfff0 0xffffff00000) 0xfff000000000fff)
def bn87 := (bnS (bnS 0xe20 0xe20e20e20e20e20e) 0x20e20e20e20e20e2)
def bn88 := (bnS (bnS 0xf 0xfffff000000000ff) 0xf000fff000fff000)
def bn89 := (bnS (bnS 0x3a03 0xa03a03a03a03a03a) 0x3a03a03a03a03a0)
def bn90 := (bnS (bnS 0xf 0xffffffff000fff00) 0x0)
def bn91 := (bnS (bnS 0x5855 0x8558558558558558) 0x5585585585585585)
def bn92 := (bnS (bnS 0xe82e 0x82e82e82e82e82e8) 0x2e82e82e82e82e82)
def bn93 := (bnS (bnS 0xfff0 0xfff000fff00) 0x0)
def bn94 := (bnS (bnS 0xf05f 0x5f05f05f05f05f0) 0x5f05f05f05f05f05)
def bn95 := (bnS (bnS 0xfff0 0xfff000fff000ff) 0xfffffff000ffffff)
def bn96 := (bnS (bnS 0x2a22 0xa22a22a22a22a22a) 0x22a22a22a22a22a2)
def bn97 := (bnS 0x208228218a 0x8608a0821860820)
def bn98 := (bnS (bnS 0xfff0 0xfffffffff00) 0xfff000000000fff)
def bn99 := (bnS (bnS 0x5875 0x8758758758758758) 0x7587587587587587)
def bn100 := (bnS 0x208228608a 0x18208a0860860820)
def bn101 := (bnS 0xffffff000fffff 0xf000fff000fff000)
def bn102 := (bnS (bnS 0x7257 0x2572572572572572) 0x5725725725725725)
def bn103 := (bnS 0x208228208a 0x8218a1820860820)
def bn104 := (bnS (bnS 0xf 0xffffffff000fffff) 0xf000fffffffff000)
def bn105 := (bnS (bnS 0xf7df 0x7df7df7df7df7df7) 0xdf7df7df7df7df7d)
def bn106 := (bnS (bnS 0xffff 0xff000fffffffff00) 0xfff000fff000fff)
def bn107 := (bnS (bnS 0xddfd 0xdfddfddfddfddfdd) 0xfddfddfddfddfddf)
def bn108 := (bnS (bnS 0xffff 0xfffff000fff000ff) 0xffffffffffffffff)
def bn109 := (bnS (bnS 0xafaa 0xfaafaafaafaafaaf) 0xaafaafaafaafaafa)
def bn110 := (bnS 0x2082182186 0x861861821860820)
def bn111 := (bnS 0x2082186086 0x1821861860860820)
def bn112 := (bnS 0x2082186186 0x1860860861860820)
def bn113 := (bnS (bnS 0xf 0xfffff00000000000) 0xfff000000)
def bn114 := (bnS (bnS 0x9d89 0xd89d89d89d89d89d) 0x89d89d89d89d89d8)
def bn115 := (bnS 0x2082086182 0x1861821861860820)
def bn116 := (bnS (bnS 0xffff 0xff000000fff00000) 0xfff000fff000fff)
def bn117 := (bnS (bnS 0x8da8 0xda8da8da8da8da8d) 0xa8da8da8da8da8da)
def bn118 := (bnS (bnS 0xf 0xfffff000000000ff) 0xf000fffffffff000)
def bn119 := (bnS (bnS 0xa78a 0x78a78a78a78a78a7) 0x8a78a78a78a78a78)
def bn120 := (bnS (bnS 0xf 0xff000fff000fff00) 0xfff000000)
def bn121 := (bnS (bnS 0xd5dd 0x5dd5dd5dd5dd5dd5) 0xdd5dd5dd5dd5dd5d)
def bn122 := (bnS (bnS 0xfff0 0xffffffffffffff) 0xfffffff000ffffff)
def bn123 := (bnS (bnS 0x7a77 0xa77a77a77a77a77a) 0x77a77a77a77a77a7)
def bn124 := (bnS 0xfff000000000ff 0xf000ffffffffffff)
def bn125 := (bnS (bnS 0x2212 0x2122122122122122) 0x1221221221221221)
def bn126 := (bnS 0x2082282186 0x862862821821820)
def bn127 := (bnS 0xfff000fff00 0xfffffffff)
def bn128 := (bnS 0x2082286086 0x1822862860821820)
def bn129 := (bnS (bnS 0xf 0xff000000000fffff) 0xffff000fff000000)
def bn130 := (bnS 0x4 0x0)
def bn131 := (bnS 0x2082186182 0x1862822861821820)
def bn132 := (bnS (bnS 0xf 0xff000ffffff00000) 0xfff000000)
def bn133 := (bnS (bnS 0x8788 0x7887887887887887) 0x8878878878878878)
def bn134 := (bnS (bnS 0xffff 0xff00000000000000) 0xfff000000)
def bn135 := (bnS (bnS 0xe58e 0x58e58e58e58e58e5) 0x8e58e58e58e58e58)
def bn136 := (bnS 0x2082282086 0x822862820821820)
def bn137 := (bnS 0x2082182182 0x862822821821820)
def bn138 := (bnS 0x2082186082 0x1822822860821820)
def bn139 := (bnS 0x2082282186 0x861861821821820)
def bn140 := (bnS 0x2082286086 0x1821861860821820)
def bn141 := (bnS 0x2082186182 0x1861821861821820)
def bn142 := (bnS (bnS 0xffff 0xfffff000fff00000) 0xfff000000000fff)
def bn143 := (bnS (bnS 0x1821 0x8218218218218218) 0x2182182182182182)
def bn144 := (bnS 0x2082286186 0x1860860861821820)
def bn145 := (bnS 0x218218628a 0x862862821820820)
def bn146 := (bnS (bnS 0xf 0xff00000000000000) 0xffffff000000)
def bn147 := (bnS (bnS 0x85e8 0x5e85e85e85e85e85) 0xe85e85e85e85e85e)
def bn148 := (bnS 0x100000 0x0)
def bn149 := (bnS 0x218208a286 0x1862822861820820)
def bn150 := (bnS 0xfffffffff00 0x0)
def bn151 := (bnS (bnS 0x5655 0x6556556556556556) 0x5565565565565565)
def bn152 := (bnS 0x218218a18a 0x1822862860820820)
def bn153 := (bnS 0x218218618a 0x822862820820820)
def bn154 := (bnS 0x2182086286 0x862822821820820)
def bn155 := (bnS 0x218208a186 0x1822822860820820)
def bn156 := (bnS (bnS 0xfff0 0xfff00000) 0xfff000fffffffff)
def bn157 := (bnS (bnS 0x830 0x8308308308308308) 0x3083083083083083)
def bn158 := (bnS 0x218218a38a 0x18a0860862820820)
def bn159 := (bnS 0x218218638a 0x8a1861822820820)
def bn160 := (bnS 0x218208a386 0x18a1821862820820)
def bn161 := (bnS 0x218218638a 0x8a0860822820820)
def bn162 := (bnS 0x218208a386 0x18a0820862820820)
def bn163 := (bnS 0x2182086386 0x8a1821822820820)
def bn164 := (bnS 0x218218a28a 0x1860860861820820)
def bn165 := (bnS 0x218218628a 0x861861821820820)
def bn166 := (bnS 0x218208a286 0x1861821861820820)
def bn167 := (bnS 0x218218a18a 0x1821861860820820)
def bn168 := (bnS 0x208218a186 0x28608618e2820821)
def bn169 := (bnS 0x208218a086 0x28218628e1820821)
def bn170 := (bnS 0x208208a182 0x28618228e2820821)
def bn171 := (bnS 0x208218a086 0x28208618e1820821)
def bn172 := (bnS 0x208208a182 0x28608218e2820821)
def bn173 := (bnS 0x208208a082 0x28218228e1820821)
def bn174 := (bnS 0x208228618a 0x18608a18a2820821)
def bn175 := (bnS 0x208228608a 0x18218a28a1820821)
def bn176 := (bnS 0xfffffffff000ff 0xf000fff000fff000)
def bn177 := (bnS (bnS 0x2602 0x6026026026026026) 0x260260260260260)
def bn178 := (bnS 0x208228218a 0x8618a2862820821)
def bn179 := (bnS 0x208228218a 0x8608a1862820821)
def bn180 := (bnS 0x208228608a 0x18208a18a1820821)
def bn181 := (bnS 0x208228208a 0x8218a2861820821)
def bn182 := (bnS 0x2082186186 0x18608618a2820821)
def bn183 := (bnS 0x2082186086 0x18218628a1820821)
def bn184 := (bnS 0x2082086182 0x18618228a2820821)
def bn185 := (bnS 0x2082182186 0x861862862820821)
def bn186 := (bnS 0x2082186186 0x1860860861820820)
def bn187 := (bnS 0x2082182186 0x861861821820820)
def bn188 := (bnS 0x2082186086 0x1821861860820820)
def bn189 := (bnS (bnS 0xf 0xff00000000000000) 0xfffffffff)
def bn190 := (bnS (bnS 0x8598 0x5985985985985985) 0x9859859859859859)
def bn191 := (bnS 0x2082086182 0x1861821861820820)
def bn192 := (bnS (bnS 0xfff0 0xfff00000) 0xffffff000000fff)
def bn193 := (bnS (bnS 0x8e0 0x8e08e08e08e08e08) 0xe08e08e08e08e08e)
def bn194 := (bnS 0xfff000fffff 0xffff000000000000)
def bn195 := (bnS (bnS 0x5155 0x1551551551551551) 0x5515515515515515)
def bn196 := (bnS 0x100 0x0)
def bn197 := (bnS (bnS 0xfff0 0xfff000000000ff) 0xf000fff000fff000)
def bn198 := (bnS (bnS 0xe20e 0x20e20e20e20e20e2) 0xe20e20e20e20e20)
def bn199 := (bnS 0x2082182186 0x860860821820820)
def bn200 := (bnS 0x2082186086 0x1820860860820820)
def bn201 := (bnS 0x2082086182 0x1860820861820820)
def bn202 := (bnS 0x2082182086 0x821861820820820)
def bn203 := (bnS 0x2082082182 0x861821821820820)
def bn204 := (bnS 0x2082086082 0x1821821860820820)
def bn205 := (bnS (bnS (bnS (bnS (bnS 0x7 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff) 0xffffffffffffffff)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))
def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)
def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)
def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'
variable {bop uop goal}
theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)
theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)
theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h
theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩
theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)
theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'
variable {bop uop goal}
theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2
lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩
lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩
theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))
namespace ReadOnce605
structure Witness where
  a : Nat
  b : Nat
  p : Nat
  n : Nat
  m1 : Nat
  q1 : Nat
  m2 : Nat
  q2 : Nat
def onlyWire (ws : List W) (a p n : Nat) : Bool :=
  ws.all fun w => Nat.beq w.tt a || !(w.tt.testBit p && !w.tt.testBit n)
def validate (t : Nat) (ws : List W) (w : Witness) : Bool :=
  !(Nat.beq w.a w.b) && t.testBit w.p && !t.testBit w.n &&
  !t.testBit w.m1 && t.testBit w.q1 && !t.testBit w.m2 && t.testBit w.q2 &&
  onlyWire ws w.a w.p w.m1 && onlyWire ws w.a w.q1 w.n &&
  onlyWire ws w.b w.p w.m2 && onlyWire ws w.b w.q2 w.n
structure Layout where
  width : Nat
  low : Nat
  high : Nat
  col : Nat
  rowLut : Nat
  colLut : Nat
  height : Nat
def atlas (m : Nat) : Layout := if Nat.beq m 956534841 then ⟨5,31,17734058512,1108378657,1950169977088,493687811,7⟩ else if Nat.beq m 436315802 then ⟨7,127,17315143744,270549121,473747713,1882540511683,5⟩ else if Nat.beq m 3408717 then ⟨4,15,559240,69905,357073024,5280131,5⟩ else if Nat.beq m 7341852 then ⟨5,31,541200,33825,5538050,374383171,4⟩ else if Nat.beq m 511182750 then ⟨8,255,0x8080808080808080,72340172838076673,124954878165121,120489203241411,8⟩ else if Nat.beq m 7720989 then ⟨4,15,2290649224,286331153,93612271485056,5850115,8⟩ else if Nat.beq m 511180830 then ⟨5,31,17734058512,1108378657,1952419954817,459629827,7⟩ else if Nat.beq m 511303710 then ⟨6,63,585610922974906400,18300341342965825,511815188651196545,29416309763,10⟩ else if Nat.beq m 1056694334 then ⟨9,511,bn0,bn1,bn2,8283264637801475,11⟩ else if Nat.beq m 7604061 then ⟨6,63,34905131040,1090785345,22852681856,23960523139,6⟩ else if Nat.beq m 990097467 then ⟨6,63,9150170671482912,285942833483841,7987897417613376,31598121987,9⟩ else if Nat.beq m 937168320 then ⟨9,511,9024825867763968,35253226045953,30507349128,8274329996140998,6⟩ else if Nat.beq m 503441310 then ⟨7,127,0x4081020408102040,72624976668147841,7996694601941121,1882540511683,9⟩ else if Nat.beq m 956538489 then ⟨9,511,0x4020100804020100,18049651735527937,1950169977088,8282707178590595,7⟩ else if Nat.beq m 120669 then ⟨5,31,17734058512,1108378657,1046027976832,271094147,7⟩ else if Nat.beq m 688036457 then ⟨7,127,17315143744,270549121,406634816,2022143988099,5⟩ else if Nat.beq m 32212379550 then ⟨8,255,0x8080808080808080,72340172838076673,137385486598273,151835954942403,8⟩ else if Nat.beq m 32220243870 then ⟨10,1023,bn3,bn4,564441937233330305,621920494616613315,10⟩ else if Nat.beq m 511182720 then ⟨7,127,17315143744,270549121,476665032,1882643800647,5⟩ else if Nat.beq m 23997187478 then ⟨7,127,36312488334073920,567382630219905,138291825361025,2371247227527,8⟩ else if Nat.beq m 988520506 then ⟨8,255,0x8080808080808080,72340172838076673,124609067503873,129426009953283,8⟩ else if Nat.beq m 32723437440 then ⟨10,1023,577024252550054400,1127000493261825,33762661576,621920843685995079,6⟩ else if Nat.beq m 32723437470 then ⟨11,2047,bn5,bn6,8850679156195457,bn7,9⟩ else if Nat.beq m 1056694272 then ⟨8,255,36170086419038336,282578800148737,1952420000653,129426009965648,7⟩ else if Nat.beq m 1056440382 then ⟨7,127,36312488334073920,567382630219905,124954877378689,2022281405699,8⟩ else if Nat.beq m 528222144 then ⟨8,255,36170086419038336,282578800148737,1952470873224,120489203241414,7⟩ else if Nat.beq m 32723560350 then ⟨12,4095,bn8,bn9,bn10,bn11,12⟩ else ⟨0,0,0,0,0,0,0⟩
structure Mark where
  tt : Nat
  mask : Nat
  rows : Nat
  cols : Nat
def rowCol (c : Layout) (q : Nat) : Nat :=
  stT (Nat.lor q (q >>> c.width)) fun a =>
  stT (Nat.lor a (a >>> (2*c.width))) fun b =>
  stT (Nat.lor b (b >>> (4*c.width))) fun d =>
  Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low
def cellAt (lut i : Nat) : Nat := (lut >>> (6*i)) &&& 63
def witnessBetween (c : Layout) (a b : Mark) : Option Witness :=
  stT (Nat.land a.rows b.rows) fun r =>
  if r == 0 then none else
    stT (Nat.land a.cols b.cols) fun col =>
    if col == 0 then none else
      stT (r.log2 / c.width) fun i =>
      stT col.log2 fun j =>
      stT (c.col <<< j) fun lone =>
      let cm := c.low
      let fromP := fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
      let fromN := fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
      some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩
def clashes (c : Layout) (a : Mark) : List Mark → Option Witness
  | [] => none
  | b::rest => match witnessBetween c a b with
    | some v => some v
    | none => clashes c a rest
def scan (c : Layout) (once : Nat) : List W → List Mark → Option Witness
  | [], _ => none
  | w::ws, seen =>
    stT (Nat.land w.s0 once) fun v =>
    if v == 0 then scan c once ws seen else
      let low := c.high-c.col
      stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
      stT (rowCol c v) fun cs =>
      let a : Mark := ⟨w.tt,v,rows,cs⟩
      match clashes c a seen with
      | some hit => some hit
      | none => scan c once ws (a::seen)
def singles (ws : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
    (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws
def hint (m : Nat) (ws : List W) : Option Witness :=
  let c := atlas m
  if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []
def block (m t k : Nat) (ws : List W) : Bool :=
  Nat.ble 5 k && Nat.beq (lenW ws) (Nat.succ k) &&
    (match hint m ws with | none => false | some v => validate t ws v)
end ReadOnce605
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if ReadOnce605.block cell target (k2 + 3) ws then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)
theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if ReadOnce605.block cell target (k + 3) ws then false else
      Bool.rec (motive := fun _ => Bool)
        (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) ls pz ws)
        (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) ls pz ws)
        (Nat.beq nu 0)) := rfl
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [quad_step]
  by_cases hcut : ReadOnce605.block cell target (k + 3) s.ws = true
  · simp [hcut]
  rw [if_neg hcut]
  cases hnu : Nat.beq nu 0
  · simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]
lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩
namespace ReadOnce605
abbrev Pos (t : Nat) := {p : Nat // t.testBit p = true}
abbrev Neg (t : Nat) := {n : Nat // t.testBit n = false}
structure Coloring (t : Nat) (s : Finset Nat) where
  f : Pos t → Neg t → Nat
  inside : ∀ p n, f p n ∈ s
  pos : ∀ p n, (f p n).testBit p.val = true
  neg : ∀ p n, (f p n).testBit n.val = false
  rect : ∀ p n q m, f p n = f q m → f p m = f p n
theorem splitColor {s : Finset Nat} {t a b z : Nat} {rest : Finset Nat}
    (hs : s = insert a (insert b rest)) (ha : a ∉ rest) (hb : b ∉ rest)
    (c : Coloring t (insert z rest))
    (κ : Pos t → Neg t → Nat) (choice : ∀ p n, κ p n = a ∨ κ p n = b)
    (rectangle : ∀ p n q m, κ p n = κ q m → κ p m = κ p n)
    (bits : ∀ p n, c.f p n = z → (κ p n).testBit p.val = true ∧ (κ p n).testBit n.val = false) :
    Nonempty (Coloring t s) := by
  let g (p : Pos t) (n : Neg t) := if c.f p n = z then κ p n else c.f p n
  have hg (p : Pos t) (n : Neg t) (hz : c.f p n ≠ z) : c.f p n ∈ rest :=
    (Finset.mem_insert.mp (c.inside p n)).resolve_left hz
  have hnot (p : Pos t) (n : Neg t) : κ p n ∉ rest := by
    rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · intro p n; rw [hs]; dsimp [g]; split_ifs with h
    · rcases choice p n with v | v <;> simp [v]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hg p n h))
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).1
    · exact c.pos p n
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).2
    · exact c.neg p n
  · intro p n q m eq
    by_cases u : c.f p n = z <;> by_cases v : c.f q m = z
    · have same := c.rect p n q m (u.trans v.symm)
      simpa only [g, u, same, ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
    · have h : κ p n = c.f q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot p n (h ▸ hg q m v))
    · have h : c.f p n = κ q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot q m (h ▸ hg p n u))
    · have h : c.f p n = c.f q m := by simpa only [g,u,v,ite_false] using eq
      have cross := c.rect p n q m h
      simp only [g, cross, u, ite_false]
theorem tightColor {M t nu : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hc : s.card = zs.length+1) :
    Nonempty (Coloring t s) := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h
    exact ⟨⟨fun _ _ => t, fun _ _ => by simp [h], fun p _ => p.property, fun _ n => n.property, fun _ _ _ _ _ => rfl⟩⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, hout, hs, rfl⟩, tail⟩
    have hz : z ∉ rest := fun h => hout (hs ▸ Finset.mem_union_right _ h)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a,b,hab,rfl,op⟩
      have ht := liveTrace_card tail; rw [Finset.card_insert_of_notMem hz] at ht
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      have hup := Finset.card_insert_le a ({b} : Finset Nat)
      simp only [Finset.card_singleton] at hup
      have hc' : (insert z rest).card = zs.length+1 := by
        rw [Finset.card_insert_of_notMem hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      have hsize : s.card = rest.card+2 := by rw [Finset.card_insert_of_notMem hz] at hc'; simp only [List.length_cons] at hc; omega
      have ha : a ∉ rest := by
        intro hh; have h : a ∈ insert b rest := Finset.mem_insert_of_mem hh
        rw [hs',Finset.insert_eq_of_mem h] at hsize
        have := Finset.card_insert_le b rest; omega
      have hb : b ∉ rest := by
        intro hh; rw [hs',Finset.insert_eq_of_mem hh] at hsize
        have := Finset.card_insert_le a rest; omega
      obtain ⟨c⟩ := ih tail hc'
      have hop := (Finset.mem_filter.mp op).1
      rcases Finset.mem_insert.mp hop with e | e
      · subst z
        apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
        · intro p n; cases a.testBit n.val <;> simp
        · intro p n q m e; exact e.symm
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_and] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
      · have ee := Finset.mem_singleton.mp e; subst z
        apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
        · intro p n; cases a.testBit p.val <;> simp
        · intro p n q m e; rfl
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_or] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a,rfl,_⟩
      rcases tail with ⟨_,_,tail'⟩
      have ht := liveTrace_card tail'; rw [Finset.card_insert_of_notMem hz] at ht
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
theorem noWitness {t : Nat} {ws : List W} {v : Witness} (h : validate t ws v = true)
    (c : Coloring t (ws.map W.tt).toFinset) : False := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩ := h
  have owner {a : Nat} (p : Pos t) (n : Neg t) (one : onlyWire ws a p.val n.val = true) : c.f p n = a := by
    obtain ⟨w,hw,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp (c.inside p n))
    have hv := List.all_eq_true.mp one w hw
    rw [hh] at hv
    simpa only [c.pos, c.neg, Bool.not_false, Bool.true_and, Bool.not_true, Bool.or_false, Nat.beq_eq] using hv
  let p : Pos t := ⟨v.p,hp⟩
  let n : Neg t := ⟨v.n,hn⟩
  let m1 : Neg t := ⟨v.m1,hm1⟩
  let q1 : Pos t := ⟨v.q1,hq1⟩
  let m2 : Neg t := ⟨v.m2,hm2⟩
  let q2 : Pos t := ⟨v.q2,hq2⟩
  have A := (c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
  have B := (c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
  have ne : v.a ≠ v.b := by intro e; simp [e] at hab
  exact ne (A.symm.trans B)
theorem block_sound {M t k nu ls : Nat} {ws : List W} {zs : List Nat}
    (hn : (ws.map W.tt).Nodup) (hl : zs.length ≤ k)
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M t k ws = true := by
  intro h
  simp only [block,Bool.and_eq_true] at h
  obtain ⟨⟨_,hsize⟩,hbad⟩ := h
  have hcard : (ws.map W.tt).toFinset.card = k+1 := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    simpa only [lenW_eq,Nat.beq_eq] using hsize
  have trace := livePor_to_trace tr
  have hc := liveTrace_card trace
  have hlen : (ws.map W.tt).toFinset.card = zs.length+1 := by omega
  obtain ⟨c⟩ := tightColor trace hlen
  cases e : hint M ws with
  | none => simp [e] at hbad
  | some v => exact noWitness (by simpa [e] using hbad) c
end ReadOnce605
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        rw [quad_step, if_neg (ReadOnce605.block_sound hnd hle hpor)]
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 2502750519
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)
lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def genRoots (m60 guard binit K : ℕ) : List W → ℕ → ℕ → List W → List St
  | [], pz, _, acc =>
      let l := acc.reverse
      if okRoot m60 guard binit K l then [⟨0, pz, l⟩] else []
  | w :: ws, pz, curS1, acc =>
      let r0 :=
        if Nat.beq (Nat.lor curS1 (ncuts true ws)) m60 then
          genRoots m60 guard binit K ws pz curS1 acc
        else []
      let pz1 := Nat.sub pz w.c
      let r1 :=
        if Nat.beq (Nat.land pz1 guard) guard then
          genRoots m60 guard binit K ws pz1 (Nat.lor curS1 w.s1) (w :: acc)
        else []
      r0 ++ r1
private lemma sumC_append (a b : List W) : sumC (a ++ b) = sumC a + sumC b := by
  induction a with
  | nil => simp [sumC]
  | cons x xs ih => change x.c + sumC (xs ++ b) = (x.c + sumC xs) + sumC b; rw [ih, Nat.add_assoc]
private lemma sumC_reverse (a : List W) : sumC a.reverse = sumC a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumC_append, ih]
    change sumC xs + (x.c + 0) = x.c + sumC xs; omega
private lemma ncuts_reverse (d : Bool) (a : List W) : ncuts d a.reverse = ncuts d a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, ncuts_append, ih, ncuts_cons, ncuts_cons, ncuts_nil, Nat.or_zero, Nat.or_comm]
private lemma sumLaneC_sublist {p q : List W} (h : p.Sublist q) (idx : ℕ) : sumLaneC p idx ≤ sumLaneC q idx := by
  induction h with
  | slnil => exact le_refl _
  | cons _ _ ih => simp only [sumLaneC, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons _ _ ih => simp only [sumLaneC, List.map_cons, List.sum_cons] at ih ⊢; omega
private lemma mem_genRoots {m60 guard binit K : ℕ} {l : List W}
    (hok : okRoot m60 guard binit K l = true)
    (hl_nc : ncuts true l = m60)
    (hgd_sub : ∀ p : List W, p.Sublist l → (binit - sumC p) &&& guard = guard) :
    ∀ (ws acc tail : List W),
      tail.Sublist ws →
      acc.reverse ++ tail = l →
      (∀ w ∈ ws, ∀ r, w.s1.testBit r = true → m60.testBit r = true) →
      ⟨0, binit - sumC l, l⟩ ∈ genRoots m60 guard binit K ws (binit - sumC acc) (ncuts true acc) acc := by
  intro ws; induction ws with
  | nil =>
    intro acc tail hsub heq _
    cases hsub
    simp only [List.append_nil] at heq
    subst heq
    simp only [genRoots, hok, ↓reduceIte, sumC_reverse, List.mem_singleton]
  | cons w ws ih =>
    intro acc tail hsub heq hbit
    have hbit_ws : ∀ x ∈ ws, ∀ r, x.s1.testBit r = true → m60.testBit r = true :=
      fun x hx => hbit x (List.mem_cons_of_mem _ hx)
    unfold genRoots
    cases hsub with
    | cons _ hsub' =>
      have hcur : ncuts true acc ||| ncuts true ws = m60 := by
        have h1 : ncuts true acc ||| ncuts true tail = m60 := by
          rw [← ncuts_reverse true acc, ← ncuts_append, heq, hl_nc]
        apply Nat.eq_of_testBit_eq; intro r
        have hr := congrArg (fun n => n.testBit r) h1
        rw [Nat.testBit_lor] at hr ⊢
        cases hc : (ncuts true acc).testBit r
        · rw [hc] at hr
          rw [Bool.false_or, testBit_ncuts] at hr ⊢
          cases hm : m60.testBit r
          · rw [hm] at hr
            rw [List.any_eq_false]
            intro x hx
            cases hxbit : (wsep true x).testBit r
            · decide
            · exact absurd (hbit_ws x hx r hxbit) (by simp [hm])
          · rw [hm] at hr
            rw [List.any_eq_true] at hr ⊢
            obtain ⟨x, hx, hxbit⟩ := hr
            exact ⟨x, hsub'.subset hx, hxbit⟩
        · rw [hc] at hr
          rw [Bool.true_or] at hr ⊢; exact hr
      have hcond : Nat.beq (Nat.lor (ncuts true acc) (ncuts true ws)) m60 = true := Nat.beq_eq.mpr hcur
      simp only [hcond, ↓reduceIte, List.mem_append]
      exact Or.inl (ih acc tail hsub' heq hbit_ws)
    | cons_cons _ hsub' =>
      rename_i tail'
      have heq' : (w :: acc).reverse ++ tail' = l := by
        simpa [List.reverse_cons, List.append_assoc] using heq
      have hsub_acc : (w :: acc).reverse.Sublist l := by
        rw [← heq']; exact List.sublist_append_left _ _
      have hgd1 : (binit - sumC (w :: acc)) &&& guard = guard := by
        have h := hgd_sub (w :: acc).reverse hsub_acc
        rwa [sumC_reverse] at h
      have hpz1 : Nat.sub (binit - sumC acc) w.c = binit - sumC (w :: acc) := by
        change (binit - sumC acc) - w.c = binit - (w.c + sumC acc); omega
      have hcond : Nat.beq (Nat.land (binit - sumC (w :: acc)) guard) guard = true := Nat.beq_eq.mpr hgd1
      have hnc1 : Nat.lor (ncuts true acc) w.s1 = ncuts true (w :: acc) := by
        rw [ncuts_cons]; exact Nat.or_comm _ _
      simp only [hpz1, hcond, ↓reduceIte, hnc1, List.mem_append]
      exact Or.inr (ih (w :: acc) tail' hsub' heq' hbit_ws)
theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : (genRoots m60 guard binit K inpw binit 0 []).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hs1_bit : ∀ w ∈ inpw, ∀ r, w.s1.testBit r = true → m60.testBit r = true := by
    intro w hw r hr
    have hwf := checkW_WWF (hwf_inpw w hw)
    rw [hwf.hs1, hwf.hlo, hwf.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf] at hr
    rw [hm60, Nat.testBit_two_pow_sub_one]
    by_cases hlt : r < pairs.length
    · exact decide_eq_true hlt
    · dsimp only [pairs] at hlt; simp only [hlt, ↓reduceDIte] at hr; exact Bool.noConfusion hr
  have hgd_sub : ∀ p : List W, p.Sublist l → (binit - sumC p) &&& guard = guard := by
    intro p hp
    have hwf_p : ∀ w ∈ p, WWF M pairs lanes w := fun w hw => hwf_l w (hp.subset hw)
    have hp_len : p.length ≤ l.length := hp.length_le
    have hscp := sumC_props hwf_p (by omega)
    have hsub_p := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC p) hbi.1 hscp.1 (fun idx hidx => by
      have hmem : lanes.getD idx (0, 0) ∈ lanes := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
      have := hL_bnd _ hmem
      have hle_sl := sumLaneC_sublist hp idx
      rw [hbi.2 idx hidx, (hscp.2 idx hidx).1]
      have := (hsc.2 idx hidx).2; omega)
    have hgd_l' : ∀ idx < lanes.length, 32 ≤ laneVal (packedBInit K lanes - sumC l) idx := by
      rw [hbinit, hguard] at hgd_l
      exact (laneVal_guard_iff lanes.length _ hsub_bi.1).mp hgd_l
    rw [hbinit, hguard, laneVal_guard_iff lanes.length _ hsub_p.1]
    intro idx hidx
    have hle_sl := sumLaneC_sublist hp idx
    have h1_l := hgd_l' idx hidx
    rw [hsub_bi.2 idx hidx, (hsc.2 idx hidx).1] at h1_l
    rw [hsub_p.2 idx hidx, (hscp.2 idx hidx).1]; omega
  have hl_gen : ⟨0, binit - sumC l, l⟩ ∈ genRoots m60 guard binit K inpw binit 0 [] := by
    simpa [sumC, ncuts_nil] using mem_genRoots hok (hm60 ▸ ncuts1_of_live hpairs hwf_l htr') hgd_sub inpw [] l List.filter_sublist rfl hs1_bit
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ hl_gen
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
end CircP
end PEqualNP.Outside.L_meta_130748.PorTransfer
namespace PEqualNP.Outside.L_meta_130748.PorTransfer.Grid605
set_option maxRecDepth 100000 in
structure Job where
  cell : Nat
  target : Nat
  neg : Nat
  pairs : Nat
  guard : Nat
  init : Nat
  budget : Nat
  nu : Nat
  lanes : List (Nat × Nat)
set_option maxRecDepth 100000 in
def Job.inputs (p : Job) := mkInpw p.cell p.target p.lanes
set_option maxRecDepth 100000 in
def Job.roots (p : Job) : List St :=
  genRoots p.pairs p.guard p.init p.budget p.inputs p.init 0 []
set_option maxRecDepth 100000 in
def Job.valid (p : Job) := checkNode p.cell p.target p.neg p.pairs p.guard p.init p.budget p.lanes p.inputs
set_option maxRecDepth 100000 in
def Job.reject (p : Job) (s : St) := !noptF p.cell p.target p.neg p.pairs p.guard p.budget p.nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def Job.clear (p : Job) := p.roots.all p.reject
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Job.cert (p : Job) (hv : p.valid = true)
    (sub : ∀ a ∈ p.lanes, SubRefute a.1 (a.2 - 1) p.nu)
    (hr : p.clear = true) : SubRefute p.cell p.budget p.nu :=
  prove_submat hv sub hr
private theorem liveTrace_eq_bit {M target p q : ℕ} (hMp : M.testBit p = true) (hMq : M.testBit q = true) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, w.testBit p = w.testBit q) →
      target.testBit p = target.testBit q := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s htr heq; exact heq target (by change s = {target} at htr; subst htr; simp)
  | cons z zs ih =>
    intro s htr heq
    rcases htr with ⟨s', isU, ⟨A, rest, hok, _, hs, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok htl
      rcases hok with ⟨a, b, _, rfl, hz⟩
      refine ih _ htl (fun w hw => ?_)
      rcases Finset.mem_insert.mp hw with rfl | hwr
      · have ha := heq a (hs ▸ Finset.mem_union_left _ (by simp))
        have hb := heq b (hs ▸ Finset.mem_union_left _ (by simp))
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl <;> simp [Nat.testBit_land, Nat.testBit_lor, ha, hb]
      · exact heq w (hs ▸ Finset.mem_union_right _ hwr)
    · simp only [stepOk, ↓reduceIte] at hok htl
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      refine ih _ htl' (fun w hw => ?_)
      rcases Finset.mem_insert.mp hw with rfl | hwr
      · have ha := heq a (hs ▸ Finset.mem_union_left _ (by simp))
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
        rw [hz.1]; simp [Nat.testBit_xor, hMp, hMq, ha]
      · exact heq w (hs ▸ Finset.mem_union_right _ hwr)
theorem prove_zero_roots {M K nu p q : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : (M.testBit p && M.testBit q && (TARGET_FULL &&& M).testBit p && !(TARGET_FULL &&& M).testBit q &&
      lanes.all (fun a => Nat.beq (a.1 &&& M) a.1 && !Nat.beq (TARGET_FULL &&& a.1) 0 &&
        !Nat.beq (TARGET_FULL &&& a.1) a.1 && Nat.beq a.2 K) &&
      INP_ALL.all (fun u => let w := u &&& M;
        Nat.beq w 0 || Nat.beq w M ||
        (w.testBit p == w.testBit q) ||
        lanes.any (fun a => isFlatOn a.1 w))) = true)
    (hL : ∀ a ∈ lanes, SubRefute a.1 (a.2 - 1) nu) :
    SubRefute M K nu := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hMp, hMq⟩, htp⟩, htq⟩, hlanes⟩, hinp⟩ := hchk
  intro hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  have htr := livePor_to_trace hpor
  have hbit : ∀ w ∈ S, w.testBit p = w.testBit q := by
    intro w hw
    have hav := hS_sub hw
    simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, hw0, hwM⟩ := hav
    rcases hinp u hu with ((h0 | h1) | heq) | ⟨a, ha, hflat⟩
    · exact absurd h0 hw0
    · exact absurd h1 hwM
    · exact heq
    · exfalso
      obtain ⟨⟨⟨ha_sub, ht0⟩, ht1⟩, haK⟩ := hlanes a ha
      have htm : (TARGET_FULL &&& M) &&& a.1 = TARGET_FULL &&& a.1 := by
        rw [Nat.and_assoc, Nat.and_comm M a.1, ha_sub]
      have ht0' : (TARGET_FULL &&& M) &&& a.1 ≠ 0 := by rw [htm]; intro h; simp [h] at ht0
      have ht1' : (TARGET_FULL &&& M) &&& a.1 ≠ a.1 := by rw [htm]; intro h; simp [h] at ht1
      have hinv : ∀ x ∈ S, inAvailM a.1 (avM a.1) (x &&& a.1) := by
        intro x hx
        have hxav := hS_sub hx
        simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxav
        obtain ⟨⟨u', hu', rfl⟩, _, _⟩ := hxav
        have hxm : (u' &&& M) &&& a.1 = u' &&& a.1 := by rw [Nat.and_assoc, Nat.and_comm M a.1, ha_sub]
        rw [hxm]
        by_cases h0 : u' &&& a.1 = 0
        · exact Or.inl h0
        · by_cases h1 : u' &&& a.1 = a.1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u', hu', rfl⟩), h0, h1⟩))
      obtain ⟨m, nu_m, hcard, hnum, hbm⟩ := liveTrace_proj_submat ha_sub ht0' ht1' zs S (avM a.1) htr hinv
      have hpos : 0 < (S.filter (fun x => isFlatOn a.1 x = true)).card :=
        Finset.card_pos.mpr ⟨u &&& M, Finset.mem_filter.mpr ⟨hw, hflat⟩⟩
      rw [htm] at hbm
      exact hL a ha (build_mono_u (build_mono hbm (by omega)) hnum)
  have heq := liveTrace_eq_bit hMp hMq zs S htr hbit
  rw [htp, htq] at heq; exact Bool.noConfusion heq
end PEqualNP.Outside.L_meta_130748.PorTransfer.Grid605
namespace PEqualNP.Outside.L_meta_130748.PorTransfer.Sym605
def idx (i j r : Nat) := if r = i then j else if r = j then i else r
def sw (i j a : Nat) := if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
theorem bit_sw (i j a r : Nat) : (sw i j a).testBit r = a.testBit (idx i j r) := by
  by_cases h : i = j
  · subst j
    simp [sw,idx]; split <;> simp_all
  by_cases hi : r = i
  · subst r
    simp only [sw,idx,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  by_cases hj : r = j
  · subst r
    simp only [sw,idx,if_neg hi,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  simp [sw,idx,hi,hj]
  split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,Ne.symm]
def applySw : List (Nat × Nat) → Nat → Nat
  | [],a => a
  | (i,j)::ps,a => applySw ps (sw i j a)
def loc : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
theorem bit_apply (ps : List (Nat × Nat)) (a r : Nat) :
    (applySw ps a).testBit r = a.testBit (loc ps r) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
theorem sw_inj (i j : Nat) : Function.Injective (sw i j) := by
  intro a b eq
  apply Nat.eq_of_testBit_eq
  intro r
  have ht := congrArg (fun z : Nat => z.testBit (idx i j r)) eq
  simp only [bit_sw] at ht
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
theorem inj (ps : List (Nat × Nat)) : Function.Injective (applySw ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
theorem zero (ps) : applySw ps 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
theorem andW (ps) (a b : Nat) : applySw ps (a &&& b) = applySw ps a &&& applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_land]
set_option maxHeartbeats 1000000 in
theorem orW (ps) (a b : Nat) : applySw ps (a ||| b) = applySw ps a ||| applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_lor]
set_option maxHeartbeats 1000000 in
theorem xorW (ps) (a b : Nat) : applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_xor]
set_option maxHeartbeats 1000000 in
theorem bmap (ps) {M a b z : Nat} (hz : z ∈ bopM M a b) :
    applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
    fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem umap (ps) {M a z : Nat} (hz : z ∈ uopM M a) :
    applySw ps z ∈ uopM (applySw ps M) (applySw ps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1 ▸ xorW ps M a, fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem mapBuild (ps) {M t k nu : Nat} {av : Finset Nat}
    (hb : build (bopM M) (uopM M) t k nu av) :
    build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ hb
  | succ k ih =>
    rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
        fun e => hab (inj ps e),_,bmap ps hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨_,hn,_,Finset.mem_image_of_mem _ ha,_,umap ps hz,
        by simpa only [Finset.image_insert] using ih tail⟩)
set_option maxHeartbeats 1000000 in
theorem transfer (ps : List (Nat × Nat)) {A B k nu : Nat}
    (hm : applySw ps A = B) (ht : applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hav : (avM A).image (applySw ps) ⊆ avM B) (hb : SubRefute B k nu) : SubRefute A k nu := by
  intro h
  have hh := mapBuild ps h
  rw [hm,ht] at hh
  exact hb (build_subset hh hav)
end PEqualNP.Outside.L_meta_130748.PorTransfer.Sym605
namespace PEqualNP.Outside.L_meta_130748.PorTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
set_option maxRecDepth 100000 in
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
set_option maxRecDepth 100000 in
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
set_option maxRecDepth 100000 in
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
set_option maxRecDepth 100000 in
def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false
set_option maxRecDepth 100000 in
def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_len : X_FULL.length = NM := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (allCells.map (fun p => (2502750519 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (main_refute : SubRefute CELL_FULL 11 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2502750519 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish_from_certificate (hfull : SubRefute CELL_FULL 11 1) : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  intro C hf _ hnot hr
  have huc : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
  by_contra hlt
  exact refute_core hfull C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr

end PEqualNP.Outside.L_meta_130748.PorTransfer
namespace PEqualNP.Outside.L_meta_130748.PorTransfer.Grid605
abbrev Ck (L : List St) (s c : Nat) (f : St → Bool) := ((L.drop s).take c).all f = true
abbrev Rj (j : Job) (s : St) := j.reject s = true
abbrev bc := @ball_cons
abbrev bnil := @ball_nil
abbrev an := @all_next
def mW (t l h a b : Nat) : W := let s := Nat.xor l h; ⟨t, l, h, Nat.land l s, s, a, b, Nat.lor a b⟩
def j0 : Job := ⟨956534841,285249585,671285256,34359738367,0,0,6,1,[]⟩
set_option maxHeartbeats 0 in
theorem g0 : SubRefute 956534841 6 1 := j0.cert (by decide +kernel) bnil (by decide +kernel)
theorem g1 : SubRefute 374867350 6 1 := Sym605.transfer [(2,0),(14,1),(32,2),(20,3),(26,4),(8,5),(32,6),(12,7),(30,8),(18,9),(24,10),(32,11),(14,12),(31,14),(19,15),(25,16),(31,17),(20,18),(33,20),(27,22),(33,23),(26,24),(34,26),(34,29),(35,32)] (B := 956534841) (by decide +kernel) (by decide +kernel) (by decide +kernel) g0
def j2 : Job := ⟨436315802,268476434,167839368,34359738367,0,0,6,1,[]⟩
set_option maxHeartbeats 0 in
theorem g2 : SubRefute 436315802 6 1 := j2.cert (by decide +kernel) bnil (by decide +kernel)
theorem g3 : SubRefute 443025050 6 1 := Sym605.transfer [(18,12),(19,13),(20,14),(21,15),(22,16),(23,17)] (B := 436315802) (by decide +kernel) (by decide +kernel) (by decide +kernel) g2
def j4 : Job := ⟨3408717,2359557,1049160,1048575,0,0,5,1,[]⟩
set_option maxHeartbeats 0 in
theorem g4 : SubRefute 3408717 5 1 := j4.cert (by decide +kernel) bnil (by decide +kernel)
theorem g5 : SubRefute 3670926 5 1 := Sym605.transfer [(1,0),(7,6),(13,12),(19,18),(25,24),(31,30)] (B := 3408717) (by decide +kernel) (by decide +kernel) (by decide +kernel) g4
theorem g6 : SubRefute 238551054 5 1 := Sym605.transfer [(1,0),(25,6),(24,7),(26,8),(27,9),(28,10),(29,11),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17),(19,18),(25,24),(31,30)] (B := 3408717) (by decide +kernel) (by decide +kernel) (by decide +kernel) g4
theorem g7 : SubRefute 443023386 5 1 := Sym605.transfer [(1,0),(4,2),(25,6),(24,7),(28,8),(27,9),(26,10),(29,11),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17),(19,18),(22,20),(25,24),(28,26),(31,30),(34,32)] (B := 3408717) (by decide +kernel) (by decide +kernel) (by decide +kernel) g4
def j8 : Job := ⟨7341852,2097428,5244424,1048575,0,0,5,1,[]⟩
set_option maxHeartbeats 0 in
theorem g8 : SubRefute 7341852 5 1 := j8.cert (by decide +kernel) bnil (by decide +kernel)
theorem g9 : SubRefute 374867328 5 1 := Sym605.transfer [(24,0),(27,1),(26,2),(25,3),(28,4),(29,5),(9,7),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17),(21,19),(27,25),(33,31)] (B := 7341852) (by decide +kernel) (by decide +kernel) (by decide +kernel) g8
theorem g10 : SubRefute 477103872 5 1 := Sym605.transfer [(24,0),(25,1),(26,2),(27,3),(28,4),(29,5),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17)] (B := 7341852) (by decide +kernel) (by decide +kernel) (by decide +kernel) g8
def j11 : Job := ⟨511182750,338166038,173016712,0xffffffffffffffff,142971416741920,151907130288225,8,1,[(374867350,7),(443025050,7),(3670926,6),(238551054,6),(443023386,6),(374867328,6),(477103872,6),(7341852,6)]⟩
set_option maxHeartbeats 0 in
theorem g11 : SubRefute 511182750 8 1 := j11.cert (by decide +kernel) (bc g1 (bc g3 (bc g5 (bc g6 (bc g7 (bc g9 (bc g10 (bc g8 bnil)))))))) (by decide +kernel)
theorem g12 : SubRefute 1022607420 8 1 := Sym605.transfer [(8,0),(14,1),(20,3),(26,4),(32,5),(11,6),(17,7),(32,8),(23,9),(29,10),(35,11),(35,12),(35,13),(32,14),(18,15),(24,16),(30,17),(23,18),(23,19),(27,22),(33,23),(29,24),(29,25),(34,29),(35,31)] (B := 511182750) (by decide +kernel) (by decide +kernel) (by decide +kernel) g11
def j13 : Job := ⟨7720989,2412565,5308424,4294967295,0,0,6,1,[]⟩
set_option maxHeartbeats 0 in
theorem g13 : SubRefute 7720989 6 1 := j13.cert (by decide +kernel) bnil (by decide +kernel)
theorem g14 : SubRefute 7987230 6 1 := Sym605.transfer [(1,0),(7,6),(13,12),(19,18),(25,24),(31,30)] (B := 7720989) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
theorem g15 : SubRefute 503439390 6 1 := Sym605.transfer [(14,0),(12,1),(13,2),(16,3),(15,4),(17,5),(8,6),(8,7),(10,9),(13,12),(14,13),(26,18),(24,19),(25,20),(28,21),(27,22),(29,23),(25,24),(26,25),(32,30),(32,31),(34,33)] (B := 7720989) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
def j16 : Job := ⟨511180830,338165782,173015048,34359738367,32,32,6,1,[(238551054,6)]⟩
set_option maxHeartbeats 0 in
theorem g16 : SubRefute 511180830 6 1 := j16.cert (by decide +kernel) (bc g6 bnil) (by decide +kernel)
theorem g17 : SubRefute 511303680 6 1 := Sym605.transfer [(12,0),(14,1),(13,2),(16,3),(15,4),(17,5),(12,6),(13,7),(14,8),(15,9),(16,10),(17,11),(14,13),(16,15),(24,18),(26,19),(25,20),(28,21),(27,22),(29,23),(32,31),(34,33)] (B := 511180830) (by decide +kernel) (by decide +kernel) (by decide +kernel) g16
theorem g18 : SubRefute 238608398 6 1 := Sym605.transfer [(14,0),(8,1),(20,3),(26,4),(32,5),(12,6),(12,7),(14,8),(18,9),(24,10),(30,11),(13,12),(19,15),(25,16),(31,17),(19,18),(27,22),(33,23),(25,24),(34,29),(31,30)] (B := 7720989) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
theorem g19 : SubRefute 374956054 6 1 := Sym605.transfer [(1,0),(7,1),(13,2),(25,3),(19,4),(31,5),(7,6),(12,8),(24,9),(18,10),(30,11),(13,12),(26,15),(20,16),(32,17),(19,18),(28,21),(34,23),(25,24),(33,29),(31,30)] (B := 7720989) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
theorem g20 : SubRefute 443129882 6 1 := Sym605.transfer [(7,0),(13,2),(25,3),(19,4),(31,5),(12,8),(24,9),(18,10),(30,11),(26,15),(20,16),(32,17),(28,21),(34,23),(33,29)] (B := 511180830) (by decide +kernel) (by decide +kernel) (by decide +kernel) g16
theorem g21 : SubRefute 477216796 6 1 := Sym605.transfer [(8,0),(14,1),(20,3),(26,4),(32,5),(12,7),(18,9),(24,10),(30,11),(19,15),(25,16),(31,17),(27,22),(33,23),(34,29)] (B := 511180830) (by decide +kernel) (by decide +kernel) (by decide +kernel) g16
def j22 : Job := ⟨511303710,338223126,173080584,1152921504606846975,9150170671482912,9721986528188513,8,1,[(7987230,7),(503439390,7),(511303680,7),(238608398,7),(374956054,7),(443129882,7),(477216796,7),(238551054,6),(443023386,6)]⟩
set_option maxHeartbeats 0 in
theorem g22 : SubRefute 511303710 8 1 := j22.cert (by decide +kernel) (bc g14 (bc g15 (bc g17 (bc g18 (bc g19 (bc g20 (bc g21 (bc g6 (bc g7 bnil))))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem g23 : SubRefute 1056694334 9 1 := prove_zero_roots (M := 1056694334) (K := 9) (nu := 1) (p := 13) (q := 17) (lanes := [(1022607420,9),(511303710,9)]) (by decide +kernel) (ball_cons g12 (ball_cons g22 ball_nil))
theorem g24 : SubRefute 511305630 9 1 := Sym605.transfer [(32,0),(14,1),(20,3),(26,4),(8,5),(30,6),(12,7),(32,8),(18,9),(24,10),(30,11),(31,12),(19,15),(25,16),(31,17),(33,18),(27,22),(33,23),(34,24),(34,29),(35,30)] (B := 1056694334) (by decide +kernel) (by decide +kernel) (by decide +kernel) g23
theorem g25 : SubRefute 453095451 6 1 := Sym605.transfer [(12,0),(14,1),(13,2),(16,3),(15,4),(17,5),(8,7),(10,9),(24,18),(26,19),(25,20),(28,21),(27,22),(29,23),(32,31),(34,33)] (B := 7720989) (by decide +kernel) (by decide +kernel) (by decide +kernel) g13
set_option maxHeartbeats 0 in
theorem g26 : SubRefute 7604061 6 1 := prove_zero_roots (M := 7604061) (K := 6) (nu := 1) (p := 18) (q := 22) (lanes := [(3408717,6),(7341852,6)]) (by decide +kernel) (ball_cons g4 (ball_cons g8 ball_nil))
theorem g27 : SubRefute 973316154 6 1 := Sym605.transfer [(1,0),(4,2),(5,4),(25,6),(24,7),(28,8),(27,9),(29,10),(26,11),(24,12),(25,13),(29,14),(27,15),(26,16),(28,17),(25,18),(24,19),(26,20),(27,21),(28,22),(29,23),(28,26),(29,28),(31,30),(34,32),(35,34)] (B := 7604061) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
set_option maxHeartbeats 0 in
theorem g28 : SubRefute 990097467 7 1 := prove_zero_roots (M := 990097467) (K := 7) (nu := 1) (p := 12) (q := 17) (lanes := [(453095451,7),(973316154,7)]) (by decide +kernel) (ball_cons g25 (ball_cons g27 ball_nil))
theorem g29 : SubRefute 15036113806 7 1 := Sym605.transfer [(13,0),(25,2),(7,3),(19,4),(31,5),(12,6),(13,7),(24,8),(12,9),(18,10),(30,11),(14,12),(25,13),(26,14),(24,15),(20,16),(32,17),(20,18),(28,20),(28,21),(34,23),(27,26),(33,29),(32,30),(33,32)] (B := 990097467) (by decide +kernel) (by decide +kernel) (by decide +kernel) g28
theorem g30 : SubRefute 391906752 6 1 := Sym605.transfer [(24,0),(27,1),(26,2),(25,3),(28,4),(29,5),(9,7),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17),(21,19),(27,25),(33,31)] (B := 7604061) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
theorem g31 : SubRefute 664537536 6 1 := Sym605.transfer [(24,1),(12,2),(6,3),(18,4),(30,5),(30,6),(29,7),(17,8),(11,9),(23,10),(35,11),(26,13),(17,15),(20,16),(32,17),(30,18),(27,19),(32,20),(35,21),(35,22),(33,23),(29,27),(29,28),(31,29),(35,34)] (B := 436315802) (by decide +kernel) (by decide +kernel) (by decide +kernel) g2
set_option maxHeartbeats 0 in
theorem g32 : SubRefute 937168320 7 1 := prove_zero_roots (M := 937168320) (K := 7) (nu := 1) (p := 28) (q := 29) (lanes := [(391906752,7),(664537536,7)]) (by decide +kernel) (ball_cons g30 (ball_cons g31 ball_nil))
theorem g33 : SubRefute 30072227612 7 1 := Sym605.transfer [(12,0),(18,1),(12,2),(24,3),(6,4),(30,5),(16,6),(22,7),(16,8),(28,9),(34,11),(13,12),(19,13),(18,14),(25,15),(22,16),(31,17),(25,18),(21,19),(24,20),(27,21),(28,22),(33,23),(25,24),(27,26),(32,29),(31,30),(33,31),(33,32)] (B := 937168320) (by decide +kernel) (by decide +kernel) (by decide +kernel) g32
def j34 : Job := ⟨503441310,335601942,167839368,0x7fffffffffffffff,32,32,7,1,[(436315802,7)]⟩
set_option maxHeartbeats 0 in
theorem g34 : SubRefute 503441310 7 1 := j34.cert (by decide +kernel) (bc g2 bnil) (by decide +kernel)
theorem g35 : SubRefute 32220241950 7 1 := Sym605.transfer [(12,0),(14,1),(13,2),(16,3),(15,4),(17,5),(30,6),(32,7),(31,8),(34,9),(33,10),(35,11),(30,18),(31,19),(32,20),(33,21),(34,22),(35,23),(30,24),(32,25),(31,26),(34,27),(33,28),(35,29)] (B := 503441310) (by decide +kernel) (by decide +kernel) (by decide +kernel) g34
theorem g36 : SubRefute 939753528 5 1 := Sym605.transfer [(4,2),(5,4),(24,6),(25,7),(28,8),(27,9),(29,10),(26,11),(24,12),(25,13),(29,14),(27,15),(26,16),(28,17),(24,18),(25,19),(26,20),(27,21),(28,22),(29,23),(28,26),(29,28),(34,32),(35,34)] (B := 7341852) (by decide +kernel) (by decide +kernel) (by decide +kernel) g8
def j37 : Job := ⟨104025,36881,67144,1048575,0,0,4,1,[]⟩
set_option maxHeartbeats 0 in
theorem g37 : SubRefute 104025 4 1 := j37.cert (by decide +kernel) bnil (by decide +kernel)
theorem g38 : SubRefute 170601 4 1 := Sym605.transfer [(5,4),(11,10),(17,16),(23,22),(29,28),(35,34)] (B := 104025) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
theorem g39 : SubRefute 419534400 4 1 := Sym605.transfer [(12,0),(13,1),(14,2),(16,3),(15,4),(17,5),(10,9),(24,12),(25,13),(26,14),(28,15),(27,16),(29,17),(24,18),(25,19),(26,20),(28,21),(27,22),(29,23),(34,33)] (B := 104025) (by decide +kernel) (by decide +kernel) (by decide +kernel) g37
def j40 : Job := ⟨184550091,16777219,167772872,262143,0,0,3,1,[]⟩
set_option maxHeartbeats 0 in
theorem g40 : SubRefute 184550091 3 1 := j40.cert (by decide +kernel) bnil (by decide +kernel)
def j41 : Job := ⟨251659215,83886343,167772872,68719476735,32,32,4,1,[(184550091,4)]⟩
set_option maxHeartbeats 0 in
theorem g41 : SubRefute 251659215 4 1 := j41.cert (by decide +kernel) (bc g40 bnil) (by decide +kernel)
theorem g42 : SubRefute 822287473 4 1 := Sym605.transfer [(24,0),(12,1),(24,2),(6,3),(18,4),(30,5),(29,6),(17,7),(30,8),(11,9),(23,10),(35,11),(25,12),(25,14),(17,15),(19,16),(31,17),(26,18),(25,19),(24,20),(30,21),(24,22),(32,23),(28,24),(32,27),(34,29),(32,30),(34,32),(35,33)] (B := 251659215) (by decide +kernel) (by decide +kernel) (by decide +kernel) g41
def j43 : Job := ⟨956538489,285249585,671288904,0x7fffffffffffffff,8521760,9054369,7,1,[(939753528,6),(170601,5),(419534400,5),(822287473,5)]⟩
set_option maxHeartbeats 0 in
theorem g43 : SubRefute 956538489 7 1 := j43.cert (by decide +kernel) (bc g36 (bc g38 (bc g39 (bc g42 bnil)))) (by decide +kernel)
theorem g44 : SubRefute 32220243840 7 1 := Sym605.transfer [(13,0),(25,2),(7,3),(19,4),(31,5),(16,6),(19,7),(28,8),(10,9),(22,10),(34,11),(14,12),(25,13),(26,14),(28,15),(20,16),(32,17),(26,18),(25,19),(24,20),(24,21),(26,22),(30,23),(28,24),(27,26),(33,29),(32,30),(33,32),(34,33)] (B := 956538489) (by decide +kernel) (by decide +kernel) (by decide +kernel) g43
theorem g45 : SubRefute 7866270 6 1 := Sym605.transfer [(1,0),(7,6),(13,12),(19,18),(25,24),(31,30)] (B := 7604061) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
def j46 : Job := ⟨120669,53525,67144,34359738367,0,0,5,1,[]⟩
set_option maxHeartbeats 0 in
theorem g46 : SubRefute 120669 5 1 := j46.cert (by decide +kernel) bnil (by decide +kernel)
theorem g47 : SubRefute 124830 5 1 := Sym605.transfer [(1,0),(7,6),(13,12),(19,18),(25,24),(31,30)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) g46
def j48 : Job := ⟨688036457,16814113,671222344,34359738367,0,0,5,1,[]⟩
set_option maxHeartbeats 0 in
theorem g48 : SubRefute 688036457 5 1 := j48.cert (by decide +kernel) bnil (by decide +kernel)
theorem g49 : SubRefute 32212256670 5 1 := Sym605.transfer [(1,0),(13,1),(19,2),(7,3),(25,4),(31,5),(7,6),(15,7),(21,8),(27,10),(33,11),(19,12),(14,13),(20,14),(21,15),(26,16),(32,17),(20,18),(24,22),(30,23),(25,24),(26,25),(34,29),(31,30),(32,31)] (B := 688036457) (by decide +kernel) (by decide +kernel) (by decide +kernel) g48
theorem g50 : SubRefute 32212377630 5 1 := Sym605.transfer [(2,0),(2,1),(32,6),(30,7),(31,8),(33,9),(34,10),(35,11),(14,12),(14,13),(31,18),(32,19),(30,20),(33,21),(34,22),(35,23),(30,24),(31,25),(32,26),(33,27),(34,28),(35,29),(32,30),(32,31)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) g46
theorem g51 : SubRefute 32212379520 5 1 := Sym605.transfer [(13,0),(19,2),(7,3),(25,4),(31,5),(16,6),(25,7),(22,8),(10,9),(28,10),(34,11),(14,12),(19,13),(20,14),(22,15),(26,16),(32,17),(20,18),(26,21),(24,22),(30,23),(28,27),(33,29),(32,30),(34,33)] (B := 688036457) (by decide +kernel) (by decide +kernel) (by decide +kernel) g48
theorem g52 : SubRefute 15032443790 5 1 := Sym605.transfer [(1,0),(19,1),(13,2),(7,3),(31,4),(25,5),(7,6),(21,7),(15,8),(33,10),(27,11),(13,12),(20,13),(32,16),(26,17),(19,18),(30,22),(24,23),(31,24),(30,25),(32,26),(33,27),(34,28),(34,29),(35,34)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) g46
namespace N53
def job : Job := ⟨32212379550,2147541270,30064838280,0xffffffffffffffff,545392672,579479714,8,1,[(124830,6),(32212256670,6),(32212377630,6),(32212379520,6),(15032443790,6)]⟩
def w0 : W := mW 30 16777215 72340172838076673 262144 0
def w1 : W := mW 1920 4278190080 1012762419733073422 4096 0
def w2 : W := mW 122880 72057589742960640 0x1010101010101010 64 0
def w3 : W := mW 32212254720 0xff00000000000000 0xe0e0e0e0e0e0e0e0 1 0
def w4 : W := mW 2147491970 0xff0000ff000000ff 144680345676153346 0 0
def w5 : W := mW 4294983940 280379743338240 0x2020202020202020 0 0
def w6 : W := mW 8589967880 71776119061217280 0x4545454545454545 0 0
def w7 : W := mW 17179935760 16711680 0x9898989898989898 16777216 0
def s0 : St := ⟨0,562698337,[w1,w2,w3,w5,w6,w7]⟩
def s1 : St := ⟨0,562698337,[w1,w2,w3,w4,w6,w7]⟩
def s2 : St := ⟨0,562698337,[w1,w2,w3,w4,w5,w7]⟩
def s3 : St := ⟨0,579475553,[w1,w2,w3,w4,w5,w6]⟩
def s4 : St := ⟨0,562698337,[w1,w2,w3,w4,w5,w6,w7]⟩
def s5 : St := ⟨0,562440289,[w0,w2,w3,w5,w6,w7]⟩
def s6 : St := ⟨0,562440289,[w0,w2,w3,w4,w6,w7]⟩
def s7 : St := ⟨0,562440289,[w0,w2,w3,w4,w5,w7]⟩
def s8 : St := ⟨0,579217505,[w0,w2,w3,w4,w5,w6]⟩
def s9 : St := ⟨0,562440289,[w0,w2,w3,w4,w5,w6,w7]⟩
def s10 : St := ⟨0,562436257,[w0,w1,w3,w5,w6,w7]⟩
def s11 : St := ⟨0,562436257,[w0,w1,w3,w4,w6,w7]⟩
def s12 : St := ⟨0,562436257,[w0,w1,w3,w4,w5,w7]⟩
def s13 : St := ⟨0,579213473,[w0,w1,w3,w4,w5,w6]⟩
def s14 : St := ⟨0,562436257,[w0,w1,w3,w4,w5,w6,w7]⟩
def s15 : St := ⟨0,562436194,[w0,w1,w2,w5,w6,w7]⟩
def s16 : St := ⟨0,562436194,[w0,w1,w2,w4,w6,w7]⟩
def s17 : St := ⟨0,562436194,[w0,w1,w2,w4,w5,w7]⟩
def s18 : St := ⟨0,579213410,[w0,w1,w2,w4,w5,w6]⟩
def s19 : St := ⟨0,562436194,[w0,w1,w2,w4,w5,w6,w7]⟩
def s20 : St := ⟨0,562436193,[w0,w1,w2,w3,w5,w6,w7]⟩
def s21 : St := ⟨0,562436193,[w0,w1,w2,w3,w4,w6,w7]⟩
def s22 : St := ⟨0,562436193,[w0,w1,w2,w3,w4,w5,w7]⟩
def s23 : St := ⟨0,579213409,[w0,w1,w2,w3,w4,w5,w6]⟩
def s24 : St := ⟨0,562436193,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24] := by rfl
set_option maxHeartbeats 0 in
theorem h0 : Rj job s0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h1 : Rj job s1 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h2 : Rj job s2 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h3 : Rj job s3 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h4 : Rj job s4 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h5 : Rj job s5 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h6 : Rj job s6 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h7 : Rj job s7 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h8 : Rj job s8 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h9 : Rj job s9 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h10 : Rj job s10 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h11 : Rj job s11 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h12 : Rj job s12 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h13 : Rj job s13 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h14 : Rj job s14 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h15 : Rj job s15 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h16 : Rj job s16 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h17 : Rj job s17 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h18 : Rj job s18 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h19 : Rj job s19 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h20 : Rj job s20 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h21 : Rj job s21 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h22 : Rj job s22 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h23 : Rj job s23 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h24 : Rj job s24 := by decide +kernel
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end N53
theorem g53 : SubRefute 32212379550 8 1 := N53.job.cert N53.valid (bc g47 (bc g49 (bc g50 (bc g51 (bc g52 bnil))))) N53.result
def j54 : Job := ⟨32220243870,2150162710,30070081160,bn12,34905131040,34938951777,9,1,[(15036113806,8),(30072227612,8),(32220241950,8),(32220243840,8),(7866270,7),(32212379550,9)]⟩
set_option maxHeartbeats 0 in
theorem g54 : SubRefute 32220243870 9 1 := j54.cert (by decide +kernel) (bc g29 (bc g33 (bc g35 (bc g44 (bc g45 (bc g53 bnil)))))) (by decide +kernel)
theorem g55 : SubRefute 32715696030 9 1 := Sym605.transfer [(12,0),(14,1),(13,2),(16,3),(15,4),(17,5),(30,6),(32,7),(31,8),(34,9),(33,10),(35,11),(24,18),(26,19),(25,20),(28,21),(27,22),(29,23)] (B := 32220243870) (by decide +kernel) (by decide +kernel) (by decide +kernel) g54
theorem g56 : SubRefute 32723558430 9 1 := Sym605.transfer [(7,0),(13,2),(25,3),(19,4),(31,5),(12,8),(24,9),(18,10),(30,11),(26,15),(20,16),(32,17),(28,21),(34,23),(33,29)] (B := 1056694334) (by decide +kernel) (by decide +kernel) (by decide +kernel) g23
def j57 : Job := ⟨511182720,338166016,173016704,34359738367,0,0,6,1,[]⟩
set_option maxHeartbeats 0 in
theorem g57 : SubRefute 511182720 6 1 := j57.cert (by decide +kernel) bnil (by decide +kernel)
theorem g58 : SubRefute 23997187456 6 1 := Sym605.transfer [(18,1),(24,2),(30,3),(6,4),(12,5),(22,7),(28,8),(34,9),(16,11),(30,12),(21,13),(27,14),(33,15),(34,16),(33,17),(25,20),(31,21),(31,23),(32,27),(32,29),(35,33)] (B := 511182720) (by decide +kernel) (by decide +kernel) (by decide +kernel) g57
set_option maxHeartbeats 0 in
theorem g59 : SubRefute 23997187478 7 1 := prove_zero_roots (M := 23997187478) (K := 7) (nu := 1) (p := 2) (q := 32) (lanes := [(374867350,7),(23997187456,7)]) (by decide +kernel) (ball_cons g1 (ball_cons g58 ball_nil))
theorem g60 : SubRefute 28360312474 7 1 := Sym605.transfer [(24,1),(18,2),(12,3),(30,4),(6,5),(12,6),(27,7),(21,8),(15,9),(33,10),(15,11),(18,12),(26,13),(20,14),(20,15),(32,16),(21,17),(30,18),(28,19),(22,20),(32,21),(34,22),(33,23),(28,26),(28,27),(31,28),(31,29),(33,32),(35,34)] (B := 937168320) (by decide +kernel) (by decide +kernel) (by decide +kernel) g32
theorem g61 : SubRefute 32715573150 7 1 := Sym605.transfer [(2,0),(14,1),(20,2),(32,3),(26,4),(8,5),(32,6),(15,7),(21,8),(33,9),(27,10),(33,11),(14,12),(19,14),(31,15),(25,16),(31,17),(20,18),(30,21),(24,22),(32,23),(26,24),(34,27),(34,29),(35,33)] (B := 956538489) (by decide +kernel) (by decide +kernel) (by decide +kernel) g43
theorem g62 : SubRefute 954433592 6 1 := Sym605.transfer [(6,0),(12,1),(6,2),(18,3),(24,4),(30,5),(11,6),(17,7),(30,8),(23,9),(29,10),(35,11),(17,12),(17,14),(19,15),(25,16),(31,17),(23,18),(23,20),(27,22),(33,23),(29,24),(29,26),(34,29),(35,32)] (B := 511182720) (by decide +kernel) (by decide +kernel) (by decide +kernel) g57
set_option maxHeartbeats 0 in
theorem g63 : SubRefute 988520506 7 1 := prove_zero_roots (M := 988520506) (K := 7) (nu := 1) (p := 13) (q := 17) (lanes := [(443129882,7),(954433592,7)]) (by decide +kernel) (ball_cons g20 (ball_cons g62 ball_nil))
theorem g64 : SubRefute 32723435550 7 1 := Sym605.transfer [(7,0),(13,2),(25,3),(19,4),(31,5),(12,8),(24,9),(18,10),(30,11),(26,15),(20,16),(32,17),(28,21),(34,23),(33,29)] (B := 988520506) (by decide +kernel) (by decide +kernel) (by decide +kernel) g63
theorem g65 : SubRefute 15270937472 6 1 := Sym605.transfer [(6,1),(18,2),(24,3),(30,4),(12,5),(24,6),(9,7),(21,8),(27,9),(33,10),(15,11),(30,12),(33,13),(22,14),(28,15),(34,16),(34,17),(21,19),(26,21),(32,22),(32,23),(27,25),(31,28),(33,29),(35,34)] (B := 511182720) (by decide +kernel) (by decide +kernel) (by decide +kernel) g57
set_option maxHeartbeats 0 in
theorem g66 : SubRefute 32723437440 7 1 := prove_zero_roots (M := 32723437440) (K := 7) (nu := 1) (p := 21) (q := 22) (lanes := [(15270937472,7),(23997187456,7)]) (by decide +kernel) (ball_cons g65 (ball_cons g58 ball_nil))
theorem g67 : SubRefute 15036056462 6 1 := Sym605.transfer [(1,0),(13,1),(19,2),(7,3),(31,4),(25,5),(7,6),(15,7),(21,8),(33,10),(27,11),(13,12),(18,14),(30,16),(24,17),(19,18),(32,22),(26,23),(31,24),(30,25),(32,26),(33,27),(34,28),(34,29),(35,34)] (B := 7604061) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
def j68 : Job := ⟨32723437470,2485649686,30237787784,bn13,2233928386592,2236092913761,9,1,[(23997187478,8),(28360312474,8),(32715573150,8),(32723435550,8),(32723437440,8),(15036056462,7),(511182750,9)]⟩
set_option maxHeartbeats 0 in
theorem g68 : SubRefute 32723437470 9 1 := j68.cert (by decide +kernel) (bc g59 (bc g60 (bc g61 (bc g64 (bc g66 (bc g67 (bc g11 bnil))))))) (by decide +kernel)
theorem g69 : SubRefute 32723560320 9 1 := Sym605.transfer [(12,0),(14,1),(13,2),(16,3),(15,4),(17,5),(30,6),(32,7),(31,8),(34,9),(33,10),(35,11),(24,18),(26,19),(25,20),(28,21),(27,22),(29,23)] (B := 32723437470) (by decide +kernel) (by decide +kernel) (by decide +kernel) g68
theorem g70 : SubRefute 374957462 7 1 := Sym605.transfer [(2,0),(14,1),(32,2),(20,3),(26,4),(8,5),(32,6),(12,7),(30,8),(18,9),(24,10),(32,11),(14,12),(31,14),(19,15),(25,16),(31,17),(20,18),(33,20),(27,22),(33,23),(26,24),(34,26),(34,29),(35,32)] (B := 990097467) (by decide +kernel) (by decide +kernel) (by decide +kernel) g28
theorem g71 : SubRefute 920346624 6 1 := Sym605.transfer [(2,0),(14,1),(8,2),(20,3),(26,4),(32,5),(32,6),(17,7),(11,8),(23,9),(29,10),(35,11),(14,12),(17,14),(19,15),(25,16),(31,17),(35,18),(31,19),(32,20),(35,21),(24,22),(30,23),(26,24),(29,26),(29,27),(34,29),(32,30),(35,33)] (B := 436315802) (by decide +kernel) (by decide +kernel) (by decide +kernel) g2
set_option maxHeartbeats 0 in
theorem g72 : SubRefute 1056694272 7 1 := prove_zero_roots (M := 1056694272) (K := 7) (nu := 1) (p := 15) (q := 17) (lanes := [(511303680,7),(920346624,7)]) (by decide +kernel) (ball_cons g17 (ball_cons g71 ball_nil))
theorem g73 : SubRefute 443131546 7 1 := Sym605.transfer [(30,0),(12,1),(30,2),(18,3),(24,4),(6,5),(32,6),(14,7),(30,8),(20,9),(26,10),(30,11),(31,12),(31,14),(19,15),(25,16),(31,17),(33,18),(33,20),(27,22),(33,23),(34,24),(34,26),(34,29),(35,30)] (B := 1056694272) (by decide +kernel) (by decide +kernel) (by decide +kernel) g72
theorem g74 : SubRefute 783810606 6 1 := Sym605.transfer [(1,0),(5,4),(25,6),(24,7),(26,8),(27,9),(29,10),(28,11),(24,12),(25,13),(26,14),(27,15),(28,16),(29,17),(19,18),(23,22),(25,24),(29,28),(31,30),(35,34)] (B := 7604061) (by decide +kernel) (by decide +kernel) (by decide +kernel) g26
set_option maxHeartbeats 0 in
theorem g75 : SubRefute 1056440382 7 1 := prove_zero_roots (M := 1056440382) (K := 7) (nu := 1) (p := 28) (q := 29) (lanes := [(783810606,7),(511180830,7)]) (by decide +kernel) (ball_cons g74 (ball_cons g16 ball_nil))
theorem g76 : SubRefute 477218588 7 1 := Sym605.transfer [(32,0),(14,1),(20,3),(26,4),(8,5),(30,6),(12,7),(32,8),(18,9),(24,10),(30,11),(31,12),(19,15),(25,16),(31,17),(33,18),(27,22),(33,23),(34,24),(34,29),(35,30)] (B := 1056440382) (by decide +kernel) (by decide +kernel) (by decide +kernel) g75
theorem g77 : SubRefute 23991510422 7 1 := Sym605.transfer [(2,0),(14,1),(20,2),(32,3),(26,4),(8,5),(20,6),(12,7),(18,8),(30,9),(24,10),(20,11),(14,12),(19,14),(31,15),(25,16),(19,17),(32,18),(31,19),(21,20),(33,21),(27,22),(30,23),(26,24),(27,26),(34,27),(34,29),(32,30),(35,33)] (B := 990097467) (by decide +kernel) (by decide +kernel) (by decide +kernel) g28
theorem g78 : SubRefute 28353603226 7 1 := Sym605.transfer [(24,1),(12,2),(18,3),(30,4),(6,5),(18,6),(27,7),(15,8),(21,9),(33,10),(21,11),(26,13),(20,15),(32,16),(20,17),(30,18),(28,19),(32,20),(22,21),(34,22),(33,23),(28,27),(31,28),(31,29),(35,34)] (B := 937168320) (by decide +kernel) (by decide +kernel) (by decide +kernel) g32
set_option maxHeartbeats 0 in
theorem g79 : SubRefute 528222144 7 1 := prove_zero_roots (M := 528222144) (K := 7) (nu := 1) (p := 24) (q := 27) (lanes := [(391906752,7),(511182720,7)]) (by decide +kernel) (ball_cons g30 (ball_cons g57 ball_nil))
theorem g80 : SubRefute 15270937486 7 1 := Sym605.transfer [(6,1),(18,2),(24,3),(30,4),(12,5),(24,6),(9,7),(21,8),(27,9),(33,10),(15,11),(30,12),(33,13),(22,14),(28,15),(34,16),(34,17),(21,19),(26,21),(32,22),(32,23),(27,25),(31,28),(33,29),(35,34)] (B := 528222144) (by decide +kernel) (by decide +kernel) (by decide +kernel) g79
theorem g81 : SubRefute 15270993934 7 1 := Sym605.transfer [(13,0),(7,2),(25,3),(19,4),(31,5),(12,6),(13,7),(12,8),(24,9),(18,10),(30,11),(14,12),(26,15),(20,16),(32,17),(20,18),(28,21),(34,23),(26,24),(33,29),(32,30)] (B := 990097467) (by decide +kernel) (by decide +kernel) (by decide +kernel) g28
namespace N82
def job : Job := ⟨32723560350,2485707030,30237853320,bn14,bn15,bn16,11,1,[(511305630,10),(32715696030,10),(32723558430,10),(32723560320,10),(374957462,8),(443131546,8),(477218588,8),(15036113806,8),(30072227612,8),(23991510422,8),(28353603226,8),(15270937486,8),(23997187478,8),(28360312474,8),(15270993934,8),(32220243870,10),(32723437470,10)]⟩
def w0 : W := mW 30 68719476735 bn9 262144 0
def w1 : W := mW 1920 281406257233920 bn17 bn18 0
def w2 : W := mW 122880 bn19 bn20 bn21 0
def w3 : W := mW 7864320 bn22 bn23 0x1040000000000040 0
def w4 : W := mW 503316480 bn24 bn25 bn26 0
def w5 : W := mW 32212254720 bn27 bn28 69809995777 0
def w6 : W := mW 2181570690 bn29 bn30 281543696187392 0
def w7 : W := mW 4363141380 bn31 bn32 bn33 0
def w8 : W := mW 8726282760 bn34 bn35 bn36 0
def w9 : W := mW 17452565520 bn37 bn38 bn39 0
def s0 : St := ⟨0,bn40,[w1,w2,w3,w4,w5,w7,w8,w9]⟩
def s1 : St := ⟨0,bn41,[w1,w2,w3,w4,w5,w6,w8,w9]⟩
def s2 : St := ⟨0,bn42,[w1,w2,w3,w4,w5,w6,w7,w9]⟩
def s3 : St := ⟨0,bn43,[w1,w2,w3,w4,w5,w6,w7,w8]⟩
def s4 : St := ⟨0,bn44,[w1,w2,w3,w4,w5,w6,w7,w8,w9]⟩
def s5 : St := ⟨0,bn45,[w0,w2,w3,w4,w5,w7,w8,w9]⟩
def s6 : St := ⟨0,bn46,[w0,w2,w3,w4,w5,w6,w8,w9]⟩
def s7 : St := ⟨0,bn47,[w0,w2,w3,w4,w5,w6,w7,w9]⟩
def s8 : St := ⟨0,bn48,[w0,w2,w3,w4,w5,w6,w7,w8]⟩
def s9 : St := ⟨0,bn49,[w0,w2,w3,w4,w5,w6,w7,w8,w9]⟩
def s10 : St := ⟨0,bn50,[w0,w1,w3,w4,w5,w7,w8,w9]⟩
def s11 : St := ⟨0,bn51,[w0,w1,w3,w4,w5,w6,w8,w9]⟩
def s12 : St := ⟨0,bn52,[w0,w1,w3,w4,w5,w6,w7,w9]⟩
def s13 : St := ⟨0,bn53,[w0,w1,w3,w4,w5,w6,w7,w8]⟩
def s14 : St := ⟨0,bn54,[w0,w1,w3,w4,w5,w6,w7,w8,w9]⟩
def s15 : St := ⟨0,bn55,[w0,w1,w2,w4,w5,w7,w8,w9]⟩
def s16 : St := ⟨0,bn56,[w0,w1,w2,w4,w5,w6,w8,w9]⟩
def s17 : St := ⟨0,bn57,[w0,w1,w2,w4,w5,w6,w7,w9]⟩
def s18 : St := ⟨0,bn58,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
def s19 : St := ⟨0,bn59,[w0,w1,w2,w4,w5,w6,w7,w8,w9]⟩
def s20 : St := ⟨0,bn60,[w0,w1,w2,w3,w5,w7,w8,w9]⟩
def s21 : St := ⟨0,bn61,[w0,w1,w2,w3,w5,w6,w8,w9]⟩
def s22 : St := ⟨0,bn62,[w0,w1,w2,w3,w5,w6,w7,w9]⟩
def s23 : St := ⟨0,bn63,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
def s24 : St := ⟨0,bn64,[w0,w1,w2,w3,w5,w6,w7,w8,w9]⟩
def s25 : St := ⟨0,bn65,[w0,w1,w2,w3,w4,w7,w8,w9]⟩
def s26 : St := ⟨0,bn66,[w0,w1,w2,w3,w4,w6,w8,w9]⟩
def s27 : St := ⟨0,bn67,[w0,w1,w2,w3,w4,w6,w7,w9]⟩
def s28 : St := ⟨0,bn68,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
def s29 : St := ⟨0,bn69,[w0,w1,w2,w3,w4,w6,w7,w8,w9]⟩
def s30 : St := ⟨0,bn70,[w0,w1,w2,w3,w4,w5,w7,w8,w9]⟩
def s31 : St := ⟨0,bn71,[w0,w1,w2,w3,w4,w5,w6,w8,w9]⟩
def s32 : St := ⟨0,bn72,[w0,w1,w2,w3,w4,w5,w6,w7,w9]⟩
def s33 : St := ⟨0,bn73,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩
def s34 : St := ⟨0,bn74,[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34] := by rfl
set_option maxHeartbeats 0 in
theorem h0 : Rj job s0 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h1 : Rj job s1 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h2 : Rj job s2 := by decide +kernel
def v10 : W := mW 4363143044 bn31 bn75 0 0
def v11 : W := mW 8726284168 bn77 bn78 0 0
def v12 : W := mW 2181685378 bn80 bn81 0 0
def v13 : W := mW 4363247876 bn83 bn84 bn85 0
def v14 : W := mW 2188910722 bn86 bn87 0 0
def v15 : W := mW 4799348996 bn88 bn89 0 0
def v16 : W := mW 9095381512 bn90 bn91 0 0
def v17 : W := mW 32246341762 bn29 bn92 68719476736 0
def v18 : W := mW 32348602888 bn93 bn94 16777216 0
def v19 : W := mW 6544712070 bn95 bn96 0 0
def v20 : W := mW 10907853450 bn98 bn99 0 0
def v21 : W := mW 13089424140 bn101 bn102 0 0
def B3 : List St := [⟨4363143044,bn76,[v10,w7,w2,w3,w4,w5,w6,w8]⟩,⟨8726284168,bn43,[v11,w2,w3,w4,w5,w6,w7]⟩,⟨8726284168,bn79,[v11,w8,w2,w3,w4,w5,w6,w7]⟩,⟨2181685378,bn82,[v12,w6,w1,w3,w4,w5,w7,w8]⟩,⟨4363247876,bn76,[v13,w7,w1,w3,w4,w5,w6,w8]⟩,⟨2188910722,bn82,[v14,w6,w1,w2,w4,w5,w7,w8]⟩,⟨4799348996,bn43,[v15,w1,w2,w3,w5,w6,w8]⟩,⟨4799348996,bn76,[v15,w7,w1,w2,w3,w5,w6,w8]⟩,⟨9095381512,bn79,[v16,w8,w1,w2,w3,w5,w6,w7]⟩,⟨32246341762,bn82,[v17,w6,w1,w2,w3,w4,w7,w8]⟩,⟨32348602888,bn43,[v18,w1,w2,w3,w4,w6,w7]⟩,⟨32348602888,bn79,[v18,w8,w1,w2,w3,w4,w6,w7]⟩,⟨6544712070,bn82,[v19,w6,w1,w2,w3,w4,w5,w8]⟩,⟨6544712070,bn76,[v19,w7,w1,w2,w3,w4,w5,w8]⟩,⟨6544712070,bn97,[v19,w6,w7,w1,w2,w3,w4,w5,w8]⟩,⟨10907853450,bn82,[v20,w6,w1,w2,w3,w4,w5,w7]⟩,⟨10907853450,bn79,[v20,w8,w1,w2,w3,w4,w5,w7]⟩,⟨10907853450,bn100,[v20,w6,w8,w1,w2,w3,w4,w5,w7]⟩,⟨13089424140,bn76,[v21,w7,w1,w2,w3,w4,w5,w6]⟩,⟨13089424140,bn79,[v21,w8,w1,w2,w3,w4,w5,w6]⟩,⟨13089424140,bn103,[v21,w7,w8,w1,w2,w3,w4,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB3 : ([s3] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B3 := rfl
def fB3 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB3a0 : Ck B3 0 5 fB3 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB3a1 : Ck B3 5 16 fB3 := by decide +kernel
lemma hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply an _ _ 0 5 cB3a0
  apply an _ _ 5 16 cB3a1
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 21 by decide +kernel)]
  rfl
def v22 : W := mW 30541989660 bn104 bn105 0 281543696187392
def v23 : W := mW 28360418970 bn106 bn107 0 bn33
def v24 : W := mW 23997277590 bn108 bn109 0 bn36
def U3 : List St := [⟨30541989660,bn82,[v22,w1,w2,w3,w4,w5,w7,w8]⟩,⟨28360418970,bn76,[v23,w1,w2,w3,w4,w5,w6,w8]⟩,⟨23997277590,bn79,[v24,w1,w2,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU3 : ([s3] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U3 := rfl
def fU3 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU3a0 : Ck U3 0 3 fU3 := by decide +kernel
lemma hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply an _ _ 0 3 cU3a0
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h3 : Rj job s3 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s3] (by decide +kernel) (eqB3.symm ▸ hB3) (eqU3.symm ▸ hU3)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v25 : W := mW 17687446544 bn113 bn114 4398046511104 0
def v26 : W := mW 19634136210 bn116 bn117 0 0
def v27 : W := mW 21815706900 bn118 bn119 0 0
def v28 : W := mW 26178848280 bn120 bn121 0 0
def B4 : List St := [⟨4363143044,bn44,[v10,w2,w3,w4,w5,w6,w8,w9]⟩,⟨4363143044,bn110,[v10,w7,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726284168,bn44,[v11,w2,w3,w4,w5,w6,w7,w9]⟩,⟨8726284168,bn111,[v11,w8,w2,w3,w4,w5,w6,w7,w9]⟩,⟨2181685378,bn44,[v12,w1,w3,w4,w5,w7,w8,w9]⟩,⟨2181685378,bn112,[v12,w6,w1,w3,w4,w5,w7,w8,w9]⟩,⟨4363247876,bn44,[v13,w1,w3,w4,w5,w6,w8,w9]⟩,⟨4363247876,bn110,[v13,w7,w1,w3,w4,w5,w6,w8,w9]⟩,⟨2188910722,bn44,[v14,w1,w2,w4,w5,w7,w8,w9]⟩,⟨2188910722,bn112,[v14,w6,w1,w2,w4,w5,w7,w8,w9]⟩,⟨4799348996,bn44,[v15,w1,w2,w3,w5,w6,w8,w9]⟩,⟨4799348996,bn110,[v15,w7,w1,w2,w3,w5,w6,w8,w9]⟩,⟨9095381512,bn44,[v16,w1,w2,w3,w5,w6,w7,w9]⟩,⟨9095381512,bn111,[v16,w8,w1,w2,w3,w5,w6,w7,w9]⟩,⟨17687446544,bn44,[v25,w1,w2,w3,w5,w6,w7,w8]⟩,⟨17687446544,bn115,[v25,w9,w1,w2,w3,w5,w6,w7,w8]⟩,⟨32246341762,bn44,[v17,w1,w2,w3,w4,w7,w8,w9]⟩,⟨32246341762,bn112,[v17,w6,w1,w2,w3,w4,w7,w8,w9]⟩,⟨32348602888,bn44,[v18,w1,w2,w3,w4,w6,w7,w9]⟩,⟨32348602888,bn111,[v18,w8,w1,w2,w3,w4,w6,w7,w9]⟩,⟨6544712070,bn112,[v19,w6,w1,w2,w3,w4,w5,w8,w9]⟩,⟨6544712070,bn110,[v19,w7,w1,w2,w3,w4,w5,w8,w9]⟩,⟨10907853450,bn112,[v20,w6,w1,w2,w3,w4,w5,w7,w9]⟩,⟨10907853450,bn111,[v20,w8,w1,w2,w3,w4,w5,w7,w9]⟩,⟨19634136210,bn112,[v26,w6,w1,w2,w3,w4,w5,w7,w8]⟩,⟨19634136210,bn115,[v26,w9,w1,w2,w3,w4,w5,w7,w8]⟩,⟨13089424140,bn110,[v21,w7,w1,w2,w3,w4,w5,w6,w9]⟩,⟨13089424140,bn111,[v21,w8,w1,w2,w3,w4,w5,w6,w9]⟩,⟨21815706900,bn110,[v27,w7,w1,w2,w3,w4,w5,w6,w8]⟩,⟨21815706900,bn115,[v27,w9,w1,w2,w3,w4,w5,w6,w8]⟩,⟨26178848280,bn111,[v28,w8,w1,w2,w3,w4,w5,w6,w7]⟩,⟨26178848280,bn115,[v28,w9,w1,w2,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB4 : ([s4] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B4 := rfl
def fB4 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB4a0 : Ck B4 0 8 fB4 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB4a1 : Ck B4 8 24 fB4 := by decide +kernel
lemma hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply an _ _ 0 8 cB4a0
  apply an _ _ 8 24 cB4a1
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 32 by decide +kernel)]
  rfl
def v29 : W := mW 15270994830 bn122 bn123 0 bn39
def U4 : List St := [⟨30541989660,bn112,[v22,w1,w2,w3,w4,w5,w7,w8,w9]⟩,⟨28360418970,bn110,[v23,w1,w2,w3,w4,w5,w6,w8,w9]⟩,⟨23997277590,bn111,[v24,w1,w2,w3,w4,w5,w6,w7,w9]⟩,⟨15270994830,bn115,[v29,w1,w2,w3,w4,w5,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU4 : ([s4] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U4 := rfl
def fU4 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU4a0 : Ck U4 0 4 fU4 := by decide +kernel
lemma hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply an _ _ 0 4 cU4a0
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 4 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h4 : Rj job s4 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s4] (by decide +kernel) (eqB4.symm ▸ hB4) (eqU4.symm ▸ hU4)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v30 : W := mW 4363141406 bn124 bn125 0 0
def v31 : W := mW 8726282782 bn127 bn35 0 0
def v32 : W := mW 17452622864 bn129 bn38 bn130 0
def v33 : W := mW 17456235536 bn132 bn133 0 0
def v34 : W := mW 32484951056 bn134 bn135 0 0
def B5 : List St := [⟨4363141406,bn45,[v30,w2,w3,w4,w5,w8,w9]⟩,⟨4363141406,bn126,[v30,w7,w2,w3,w4,w5,w8,w9]⟩,⟨8726282782,bn128,[v31,w8,w2,w3,w4,w5,w7,w9]⟩,⟨4363247876,bn45,[v13,w0,w3,w4,w5,w8,w9]⟩,⟨4363247876,bn126,[v13,w7,w0,w3,w4,w5,w8,w9]⟩,⟨17452622864,bn131,[v32,w9,w0,w3,w4,w5,w7,w8]⟩,⟨17456235536,bn131,[v33,w9,w0,w2,w4,w5,w7,w8]⟩,⟨4799348996,bn126,[v15,w7,w0,w2,w3,w5,w8,w9]⟩,⟨9095381512,bn45,[v16,w0,w2,w3,w5,w7,w9]⟩,⟨9095381512,bn128,[v16,w8,w0,w2,w3,w5,w7,w9]⟩,⟨32348602888,bn128,[v18,w8,w0,w2,w3,w4,w7,w9]⟩,⟨32484951056,bn131,[v34,w9,w0,w2,w3,w4,w7,w8]⟩,⟨13089424140,bn126,[v21,w7,w0,w2,w3,w4,w5,w9]⟩,⟨13089424140,bn128,[v21,w8,w0,w2,w3,w4,w5,w9]⟩,⟨13089424140,bn136,[v21,w7,w8,w0,w2,w3,w4,w5,w9]⟩,⟨21815706900,bn126,[v27,w7,w0,w2,w3,w4,w5,w8]⟩,⟨21815706900,bn131,[v27,w9,w0,w2,w3,w4,w5,w8]⟩,⟨21815706900,bn137,[v27,w7,w9,w0,w2,w3,w4,w5,w8]⟩,⟨26178848280,bn128,[v28,w8,w0,w2,w3,w4,w5,w7]⟩,⟨26178848280,bn131,[v28,w9,w0,w2,w3,w4,w5,w7]⟩,⟨26178848280,bn138,[v28,w8,w9,w0,w2,w3,w4,w5,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB5 : ([s5] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B5 := rfl
def fB5 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB5a0 : Ck B5 0 5 fB5 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB5a1 : Ck B5 5 16 fB5 := by decide +kernel
lemma hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply an _ _ 0 5 cB5a0
  apply an _ _ 5 16 cB5a1
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 21 by decide +kernel)]
  rfl
def U5 : List St := [⟨28360418970,bn126,[v23,w0,w2,w3,w4,w5,w8,w9]⟩,⟨23997277590,bn128,[v24,w0,w2,w3,w4,w5,w7,w9]⟩,⟨15270994830,bn131,[v29,w0,w2,w3,w4,w5,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU5 : ([s5] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U5 := rfl
def fU5 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU5a0 : Ck U5 0 3 fU5 := by decide +kernel
lemma hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply an _ _ 0 3 cU5a0
  rw [List.drop_eq_nil_of_le (show U5.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h5 : Rj job s5 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s5] (by decide +kernel) (eqB5.symm ▸ hB5) (eqU5.symm ▸ hU5)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h6 : Rj job s6 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h7 : Rj job s7 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h8 : Rj job s8 := by decide +kernel
def v35 : W := mW 2651332738 bn142 bn143 281474976710656 0
def B9 : List St := [⟨4363141406,bn49,[v30,w2,w3,w4,w5,w6,w8,w9]⟩,⟨4363141406,bn139,[v30,w7,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726282782,bn49,[v31,w2,w3,w4,w5,w6,w7,w9]⟩,⟨8726282782,bn140,[v31,w8,w2,w3,w4,w5,w6,w7,w9]⟩,⟨4363247876,bn49,[v13,w0,w3,w4,w5,w6,w8,w9]⟩,⟨4363247876,bn139,[v13,w7,w0,w3,w4,w5,w6,w8,w9]⟩,⟨17452622864,bn49,[v32,w0,w3,w4,w5,w6,w7,w8]⟩,⟨17452622864,bn141,[v32,w9,w0,w3,w4,w5,w6,w7,w8]⟩,⟨17456235536,bn49,[v33,w0,w2,w4,w5,w6,w7,w8]⟩,⟨17456235536,bn141,[v33,w9,w0,w2,w4,w5,w6,w7,w8]⟩,⟨2651332738,bn49,[v35,w0,w2,w3,w5,w7,w8,w9]⟩,⟨2651332738,bn144,[v35,w6,w0,w2,w3,w5,w7,w8,w9]⟩,⟨4799348996,bn49,[v15,w0,w2,w3,w5,w6,w8,w9]⟩,⟨4799348996,bn139,[v15,w7,w0,w2,w3,w5,w6,w8,w9]⟩,⟨9095381512,bn49,[v16,w0,w2,w3,w5,w6,w7,w9]⟩,⟨9095381512,bn140,[v16,w8,w0,w2,w3,w5,w6,w7,w9]⟩,⟨32348602888,bn49,[v18,w0,w2,w3,w4,w6,w7,w9]⟩,⟨32348602888,bn140,[v18,w8,w0,w2,w3,w4,w6,w7,w9]⟩,⟨32484951056,bn49,[v34,w0,w2,w3,w4,w6,w7,w8]⟩,⟨32484951056,bn141,[v34,w9,w0,w2,w3,w4,w6,w7,w8]⟩,⟨6544712070,bn144,[v19,w6,w0,w2,w3,w4,w5,w8,w9]⟩,⟨6544712070,bn139,[v19,w7,w0,w2,w3,w4,w5,w8,w9]⟩,⟨10907853450,bn144,[v20,w6,w0,w2,w3,w4,w5,w7,w9]⟩,⟨10907853450,bn140,[v20,w8,w0,w2,w3,w4,w5,w7,w9]⟩,⟨19634136210,bn144,[v26,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨19634136210,bn141,[v26,w9,w0,w2,w3,w4,w5,w7,w8]⟩,⟨13089424140,bn139,[v21,w7,w0,w2,w3,w4,w5,w6,w9]⟩,⟨13089424140,bn140,[v21,w8,w0,w2,w3,w4,w5,w6,w9]⟩,⟨21815706900,bn139,[v27,w7,w0,w2,w3,w4,w5,w6,w8]⟩,⟨21815706900,bn141,[v27,w9,w0,w2,w3,w4,w5,w6,w8]⟩,⟨26178848280,bn140,[v28,w8,w0,w2,w3,w4,w5,w6,w7]⟩,⟨26178848280,bn141,[v28,w9,w0,w2,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB9 : ([s9] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B9 := rfl
def fB9 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB9a0 : Ck B9 0 10 fB9 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB9a1 : Ck B9 10 22 fB9 := by decide +kernel
lemma hB9 : B9.all fB9 = true := by
  change (B9.drop 0).all fB9 = true
  apply an _ _ 0 10 cB9a0
  apply an _ _ 10 22 cB9a1
  rw [List.drop_eq_nil_of_le (show B9.length ≤ 32 by decide +kernel)]
  rfl
def U9 : List St := [⟨30541989660,bn144,[v22,w0,w2,w3,w4,w5,w7,w8,w9]⟩,⟨28360418970,bn139,[v23,w0,w2,w3,w4,w5,w6,w8,w9]⟩,⟨23997277590,bn140,[v24,w0,w2,w3,w4,w5,w6,w7,w9]⟩,⟨15270994830,bn141,[v29,w0,w2,w3,w4,w5,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU9 : ([s9] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U9 := rfl
def fU9 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU9a0 : Ck U9 0 4 fU9 := by decide +kernel
lemma hU9 : U9.all fU9 = true := by
  change (U9.drop 0).all fU9 = true
  apply an _ _ 0 4 cU9a0
  rw [List.drop_eq_nil_of_le (show U9.length ≤ 4 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h9 : Rj job s9 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s9] (by decide +kernel) (eqB9.symm ▸ hB9) (eqU9.symm ▸ hU9)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def v36 : W := mW 17452566416 bn146 bn147 bn148 0
def v37 : W := mW 8732049928 bn150 bn151 18014398509481984 0
def B10 : List St := [⟨4363141406,bn50,[v30,w1,w3,w4,w5,w8,w9]⟩,⟨4363141406,bn145,[v30,w7,w1,w3,w4,w5,w8,w9]⟩,⟨4363143044,bn145,[v10,w7,w0,w3,w4,w5,w8,w9]⟩,⟨17452566416,bn50,[v36,w0,w3,w4,w5,w7,w8]⟩,⟨17452566416,bn149,[v36,w9,w0,w3,w4,w5,w7,w8]⟩,⟨8732049928,bn50,[v37,w0,w1,w4,w5,w7,w9]⟩,⟨8732049928,bn152,[v37,w8,w0,w1,w4,w5,w7,w9]⟩,⟨17456235536,bn149,[v33,w9,w0,w1,w4,w5,w7,w8]⟩,⟨4799348996,bn145,[v15,w7,w0,w1,w3,w5,w8,w9]⟩,⟨32484951056,bn149,[v34,w9,w0,w1,w3,w4,w7,w8]⟩,⟨13089424140,bn145,[v21,w7,w0,w1,w3,w4,w5,w9]⟩,⟨13089424140,bn152,[v21,w8,w0,w1,w3,w4,w5,w9]⟩,⟨13089424140,bn153,[v21,w7,w8,w0,w1,w3,w4,w5,w9]⟩,⟨21815706900,bn145,[v27,w7,w0,w1,w3,w4,w5,w8]⟩,⟨21815706900,bn149,[v27,w9,w0,w1,w3,w4,w5,w8]⟩,⟨21815706900,bn154,[v27,w7,w9,w0,w1,w3,w4,w5,w8]⟩,⟨26178848280,bn152,[v28,w8,w0,w1,w3,w4,w5,w7]⟩,⟨26178848280,bn149,[v28,w9,w0,w1,w3,w4,w5,w7]⟩,⟨26178848280,bn155,[v28,w8,w9,w0,w1,w3,w4,w5,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB10 : ([s10] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B10 := rfl
def fB10 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB10a0 : Ck B10 0 2 fB10 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB10a1 : Ck B10 2 17 fB10 := by decide +kernel
lemma hB10 : B10.all fB10 = true := by
  change (B10.drop 0).all fB10 = true
  apply an _ _ 0 2 cB10a0
  apply an _ _ 2 17 cB10a1
  rw [List.drop_eq_nil_of_le (show B10.length ≤ 19 by decide +kernel)]
  rfl
def U10 : List St := [⟨28360418970,bn145,[v23,w0,w1,w3,w4,w5,w8,w9]⟩,⟨23997277590,bn152,[v24,w0,w1,w3,w4,w5,w7,w9]⟩,⟨15270994830,bn149,[v29,w0,w1,w3,w4,w5,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU10 : ([s10] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U10 := rfl
def fU10 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU10a0 : Ck U10 0 3 fU10 := by decide +kernel
lemma hU10 : U10.all fU10 = true := by
  change (U10.drop 0).all fU10 = true
  apply an _ _ 0 3 cU10a0
  rw [List.drop_eq_nil_of_le (show U10.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h10 : Rj job s10 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s10] (by decide +kernel) (eqB10.symm ▸ hB10) (eqU10.symm ▸ hU10)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h11 : Rj job s11 := by decide +kernel
def v38 : W := mW 2181570718 bn156 bn157 0 0
def B12 : List St := [⟨2181570718,bn158,[v38,w6,w1,w3,w4,w5,w7,w9]⟩,⟨4363141406,bn159,[v30,w7,w1,w3,w4,w5,w6,w9]⟩,⟨4363143044,bn159,[v10,w7,w0,w3,w4,w5,w6,w9]⟩,⟨17452566416,bn52,[v36,w0,w3,w4,w5,w6,w7]⟩,⟨17452566416,bn160,[v36,w9,w0,w3,w4,w5,w6,w7]⟩,⟨2188910722,bn52,[v14,w0,w1,w4,w5,w7,w9]⟩,⟨2188910722,bn158,[v14,w6,w0,w1,w4,w5,w7,w9]⟩,⟨17456235536,bn160,[v33,w9,w0,w1,w4,w5,w6,w7]⟩,⟨4799348996,bn159,[v15,w7,w0,w1,w3,w5,w6,w9]⟩,⟨32246341762,bn158,[v17,w6,w0,w1,w3,w4,w7,w9]⟩,⟨32484951056,bn52,[v34,w0,w1,w3,w4,w6,w7]⟩,⟨32484951056,bn160,[v34,w9,w0,w1,w3,w4,w6,w7]⟩,⟨6544712070,bn158,[v19,w6,w0,w1,w3,w4,w5,w9]⟩,⟨6544712070,bn159,[v19,w7,w0,w1,w3,w4,w5,w9]⟩,⟨6544712070,bn161,[v19,w6,w7,w0,w1,w3,w4,w5,w9]⟩,⟨19634136210,bn158,[v26,w6,w0,w1,w3,w4,w5,w7]⟩,⟨19634136210,bn160,[v26,w9,w0,w1,w3,w4,w5,w7]⟩,⟨19634136210,bn162,[v26,w6,w9,w0,w1,w3,w4,w5,w7]⟩,⟨21815706900,bn159,[v27,w7,w0,w1,w3,w4,w5,w6]⟩,⟨21815706900,bn160,[v27,w9,w0,w1,w3,w4,w5,w6]⟩,⟨21815706900,bn163,[v27,w7,w9,w0,w1,w3,w4,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB12 : ([s12] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B12 := rfl
def fB12 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB12a0 : Ck B12 0 5 fB12 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB12a1 : Ck B12 5 16 fB12 := by decide +kernel
lemma hB12 : B12.all fB12 = true := by
  change (B12.drop 0).all fB12 = true
  apply an _ _ 0 5 cB12a0
  apply an _ _ 5 16 cB12a1
  rw [List.drop_eq_nil_of_le (show B12.length ≤ 21 by decide +kernel)]
  rfl
def U12 : List St := [⟨30541989660,bn158,[v22,w0,w1,w3,w4,w5,w7,w9]⟩,⟨28360418970,bn159,[v23,w0,w1,w3,w4,w5,w6,w9]⟩,⟨15270994830,bn160,[v29,w0,w1,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU12 : ([s12] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U12 := rfl
def fU12 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU12a0 : Ck U12 0 3 fU12 := by decide +kernel
lemma hU12 : U12.all fU12 = true := by
  change (U12.drop 0).all fU12 = true
  apply an _ _ 0 3 cU12a0
  rw [List.drop_eq_nil_of_le (show U12.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h12 : Rj job s12 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s12] (by decide +kernel) (eqB12.symm ▸ hB12) (eqU12.symm ▸ hU12)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h13 : Rj job s13 := by decide +kernel
def B14 : List St := [⟨2181570718,bn54,[v38,w1,w3,w4,w5,w7,w8,w9]⟩,⟨2181570718,bn164,[v38,w6,w1,w3,w4,w5,w7,w8,w9]⟩,⟨4363141406,bn54,[v30,w1,w3,w4,w5,w6,w8,w9]⟩,⟨4363141406,bn165,[v30,w7,w1,w3,w4,w5,w6,w8,w9]⟩,⟨4363143044,bn54,[v10,w0,w3,w4,w5,w6,w8,w9]⟩,⟨4363143044,bn165,[v10,w7,w0,w3,w4,w5,w6,w8,w9]⟩,⟨17452566416,bn54,[v36,w0,w3,w4,w5,w6,w7,w8]⟩,⟨17452566416,bn166,[v36,w9,w0,w3,w4,w5,w6,w7,w8]⟩,⟨2188910722,bn54,[v14,w0,w1,w4,w5,w7,w8,w9]⟩,⟨2188910722,bn164,[v14,w6,w0,w1,w4,w5,w7,w8,w9]⟩,⟨8732049928,bn54,[v37,w0,w1,w4,w5,w6,w7,w9]⟩,⟨8732049928,bn167,[v37,w8,w0,w1,w4,w5,w6,w7,w9]⟩,⟨17456235536,bn54,[v33,w0,w1,w4,w5,w6,w7,w8]⟩,⟨17456235536,bn166,[v33,w9,w0,w1,w4,w5,w6,w7,w8]⟩,⟨4799348996,bn54,[v15,w0,w1,w3,w5,w6,w8,w9]⟩,⟨4799348996,bn165,[v15,w7,w0,w1,w3,w5,w6,w8,w9]⟩,⟨32246341762,bn54,[v17,w0,w1,w3,w4,w7,w8,w9]⟩,⟨32246341762,bn164,[v17,w6,w0,w1,w3,w4,w7,w8,w9]⟩,⟨32484951056,bn54,[v34,w0,w1,w3,w4,w6,w7,w8]⟩,⟨32484951056,bn166,[v34,w9,w0,w1,w3,w4,w6,w7,w8]⟩,⟨6544712070,bn164,[v19,w6,w0,w1,w3,w4,w5,w8,w9]⟩,⟨6544712070,bn165,[v19,w7,w0,w1,w3,w4,w5,w8,w9]⟩,⟨10907853450,bn164,[v20,w6,w0,w1,w3,w4,w5,w7,w9]⟩,⟨10907853450,bn167,[v20,w8,w0,w1,w3,w4,w5,w7,w9]⟩,⟨19634136210,bn164,[v26,w6,w0,w1,w3,w4,w5,w7,w8]⟩,⟨19634136210,bn166,[v26,w9,w0,w1,w3,w4,w5,w7,w8]⟩,⟨13089424140,bn165,[v21,w7,w0,w1,w3,w4,w5,w6,w9]⟩,⟨13089424140,bn167,[v21,w8,w0,w1,w3,w4,w5,w6,w9]⟩,⟨21815706900,bn165,[v27,w7,w0,w1,w3,w4,w5,w6,w8]⟩,⟨21815706900,bn166,[v27,w9,w0,w1,w3,w4,w5,w6,w8]⟩,⟨26178848280,bn167,[v28,w8,w0,w1,w3,w4,w5,w6,w7]⟩,⟨26178848280,bn166,[v28,w9,w0,w1,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB14 : ([s14] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B14 := rfl
def fB14 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB14a0 : Ck B14 0 10 fB14 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB14a1 : Ck B14 10 22 fB14 := by decide +kernel
lemma hB14 : B14.all fB14 = true := by
  change (B14.drop 0).all fB14 = true
  apply an _ _ 0 10 cB14a0
  apply an _ _ 10 22 cB14a1
  rw [List.drop_eq_nil_of_le (show B14.length ≤ 32 by decide +kernel)]
  rfl
def U14 : List St := [⟨30541989660,bn164,[v22,w0,w1,w3,w4,w5,w7,w8,w9]⟩,⟨28360418970,bn165,[v23,w0,w1,w3,w4,w5,w6,w8,w9]⟩,⟨23997277590,bn167,[v24,w0,w1,w3,w4,w5,w6,w7,w9]⟩,⟨15270994830,bn166,[v29,w0,w1,w3,w4,w5,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU14 : ([s14] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U14 := rfl
def fU14 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU14a0 : Ck U14 0 4 fU14 := by decide +kernel
lemma hU14 : U14.all fU14 = true := by
  change (U14.drop 0).all fU14 = true
  apply an _ _ 0 4 cU14a0
  rw [List.drop_eq_nil_of_le (show U14.length ≤ 4 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h14 : Rj job s14 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s14] (by decide +kernel) (eqB14.symm ▸ hB14) (eqU14.symm ▸ hU14)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h15 : Rj job s15 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h16 : Rj job s16 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h17 : Rj job s17 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h18 : Rj job s18 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h19 : Rj job s19 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h20 : Rj job s20 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h21 : Rj job s21 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h22 : Rj job s22 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h23 : Rj job s23 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h24 : Rj job s24 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h25 : Rj job s25 := by decide +kernel
def B26 : List St := [⟨2181570718,bn66,[v38,w1,w2,w3,w4,w8,w9]⟩,⟨2181570718,bn168,[v38,w6,w1,w2,w3,w4,w8,w9]⟩,⟨8726282782,bn169,[v31,w8,w1,w2,w3,w4,w6,w9]⟩,⟨8726284168,bn169,[v11,w8,w0,w2,w3,w4,w6,w9]⟩,⟨17452566416,bn170,[v36,w9,w0,w2,w3,w4,w6,w8]⟩,⟨2181685378,bn66,[v12,w0,w1,w3,w4,w8,w9]⟩,⟨2181685378,bn168,[v12,w6,w0,w1,w3,w4,w8,w9]⟩,⟨17452622864,bn170,[v32,w9,w0,w1,w3,w4,w6,w8]⟩,⟨2188910722,bn168,[v14,w6,w0,w1,w2,w4,w8,w9]⟩,⟨17456235536,bn66,[v33,w0,w1,w2,w4,w6,w8]⟩,⟨17456235536,bn170,[v33,w9,w0,w1,w2,w4,w6,w8]⟩,⟨9095381512,bn169,[v16,w8,w0,w1,w2,w3,w6,w9]⟩,⟨10907853450,bn168,[v20,w6,w0,w1,w2,w3,w4,w9]⟩,⟨10907853450,bn169,[v20,w8,w0,w1,w2,w3,w4,w9]⟩,⟨10907853450,bn171,[v20,w6,w8,w0,w1,w2,w3,w4,w9]⟩,⟨19634136210,bn168,[v26,w6,w0,w1,w2,w3,w4,w8]⟩,⟨19634136210,bn170,[v26,w9,w0,w1,w2,w3,w4,w8]⟩,⟨19634136210,bn172,[v26,w6,w9,w0,w1,w2,w3,w4,w8]⟩,⟨26178848280,bn169,[v28,w8,w0,w1,w2,w3,w4,w6]⟩,⟨26178848280,bn170,[v28,w9,w0,w1,w2,w3,w4,w6]⟩,⟨26178848280,bn173,[v28,w8,w9,w0,w1,w2,w3,w4,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB26 : ([s26] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B26 := rfl
def fB26 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB26a0 : Ck B26 0 5 fB26 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB26a1 : Ck B26 5 16 fB26 := by decide +kernel
lemma hB26 : B26.all fB26 = true := by
  change (B26.drop 0).all fB26 = true
  apply an _ _ 0 5 cB26a0
  apply an _ _ 5 16 cB26a1
  rw [List.drop_eq_nil_of_le (show B26.length ≤ 21 by decide +kernel)]
  rfl
def U26 : List St := [⟨30541989660,bn168,[v22,w0,w1,w2,w3,w4,w8,w9]⟩,⟨23997277590,bn169,[v24,w0,w1,w2,w3,w4,w6,w9]⟩,⟨15270994830,bn170,[v29,w0,w1,w2,w3,w4,w6,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU26 : ([s26] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U26 := rfl
def fU26 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU26a0 : Ck U26 0 3 fU26 := by decide +kernel
lemma hU26 : U26.all fU26 = true := by
  change (U26.drop 0).all fU26 = true
  apply an _ _ 0 3 cU26a0
  rw [List.drop_eq_nil_of_le (show U26.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h26 : Rj job s26 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s26] (by decide +kernel) (eqB26.symm ▸ hB26) (eqU26.symm ▸ hU26)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h27 : Rj job s27 := by decide +kernel
def v39 : W := mW 4369957124 bn176 bn177 0x1000000000000000 0
def B28 : List St := [⟨2181570718,bn68,[v38,w1,w2,w3,w4,w7,w8]⟩,⟨2181570718,bn174,[v38,w6,w1,w2,w3,w4,w7,w8]⟩,⟨8726282782,bn175,[v31,w8,w1,w2,w3,w4,w6,w7]⟩,⟨8726284168,bn68,[v11,w0,w2,w3,w4,w6,w7]⟩,⟨8726284168,bn175,[v11,w8,w0,w2,w3,w4,w6,w7]⟩,⟨2181685378,bn174,[v12,w6,w0,w1,w3,w4,w7,w8]⟩,⟨2188910722,bn174,[v14,w6,w0,w1,w2,w4,w7,w8]⟩,⟨4369957124,bn68,[v39,w0,w1,w2,w4,w6,w8]⟩,⟨4369957124,bn178,[v39,w7,w0,w1,w2,w4,w6,w8]⟩,⟨9095381512,bn175,[v16,w8,w0,w1,w2,w3,w6,w7]⟩,⟨6544712070,bn174,[v19,w6,w0,w1,w2,w3,w4,w8]⟩,⟨6544712070,bn178,[v19,w7,w0,w1,w2,w3,w4,w8]⟩,⟨6544712070,bn179,[v19,w6,w7,w0,w1,w2,w3,w4,w8]⟩,⟨10907853450,bn174,[v20,w6,w0,w1,w2,w3,w4,w7]⟩,⟨10907853450,bn175,[v20,w8,w0,w1,w2,w3,w4,w7]⟩,⟨10907853450,bn180,[v20,w6,w8,w0,w1,w2,w3,w4,w7]⟩,⟨13089424140,bn178,[v21,w7,w0,w1,w2,w3,w4,w6]⟩,⟨13089424140,bn175,[v21,w8,w0,w1,w2,w3,w4,w6]⟩,⟨13089424140,bn181,[v21,w7,w8,w0,w1,w2,w3,w4,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB28 : ([s28] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B28 := rfl
def fB28 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB28a0 : Ck B28 0 4 fB28 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB28a1 : Ck B28 4 15 fB28 := by decide +kernel
lemma hB28 : B28.all fB28 = true := by
  change (B28.drop 0).all fB28 = true
  apply an _ _ 0 4 cB28a0
  apply an _ _ 4 15 cB28a1
  rw [List.drop_eq_nil_of_le (show B28.length ≤ 19 by decide +kernel)]
  rfl
def U28 : List St := [⟨30541989660,bn174,[v22,w0,w1,w2,w3,w4,w7,w8]⟩,⟨28360418970,bn178,[v23,w0,w1,w2,w3,w4,w6,w8]⟩,⟨23997277590,bn175,[v24,w0,w1,w2,w3,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU28 : ([s28] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U28 := rfl
def fU28 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU28a0 : Ck U28 0 3 fU28 := by decide +kernel
lemma hU28 : U28.all fU28 = true := by
  change (U28.drop 0).all fU28 = true
  apply an _ _ 0 3 cU28a0
  rw [List.drop_eq_nil_of_le (show U28.length ≤ 3 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h28 : Rj job s28 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s28] (by decide +kernel) (eqB28.symm ▸ hB28) (eqU28.symm ▸ hU28)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
def B29 : List St := [⟨2181570718,bn69,[v38,w1,w2,w3,w4,w7,w8,w9]⟩,⟨2181570718,bn182,[v38,w6,w1,w2,w3,w4,w7,w8,w9]⟩,⟨8726282782,bn69,[v31,w1,w2,w3,w4,w6,w7,w9]⟩,⟨8726282782,bn183,[v31,w8,w1,w2,w3,w4,w6,w7,w9]⟩,⟨8726284168,bn69,[v11,w0,w2,w3,w4,w6,w7,w9]⟩,⟨8726284168,bn183,[v11,w8,w0,w2,w3,w4,w6,w7,w9]⟩,⟨17452566416,bn69,[v36,w0,w2,w3,w4,w6,w7,w8]⟩,⟨17452566416,bn184,[v36,w9,w0,w2,w3,w4,w6,w7,w8]⟩,⟨2181685378,bn69,[v12,w0,w1,w3,w4,w7,w8,w9]⟩,⟨2181685378,bn182,[v12,w6,w0,w1,w3,w4,w7,w8,w9]⟩,⟨17452622864,bn69,[v32,w0,w1,w3,w4,w6,w7,w8]⟩,⟨17452622864,bn184,[v32,w9,w0,w1,w3,w4,w6,w7,w8]⟩,⟨2188910722,bn69,[v14,w0,w1,w2,w4,w7,w8,w9]⟩,⟨2188910722,bn182,[v14,w6,w0,w1,w2,w4,w7,w8,w9]⟩,⟨4369957124,bn69,[v39,w0,w1,w2,w4,w6,w8,w9]⟩,⟨4369957124,bn185,[v39,w7,w0,w1,w2,w4,w6,w8,w9]⟩,⟨17456235536,bn69,[v33,w0,w1,w2,w4,w6,w7,w8]⟩,⟨17456235536,bn184,[v33,w9,w0,w1,w2,w4,w6,w7,w8]⟩,⟨9095381512,bn69,[v16,w0,w1,w2,w3,w6,w7,w9]⟩,⟨9095381512,bn183,[v16,w8,w0,w1,w2,w3,w6,w7,w9]⟩,⟨6544712070,bn182,[v19,w6,w0,w1,w2,w3,w4,w8,w9]⟩,⟨6544712070,bn185,[v19,w7,w0,w1,w2,w3,w4,w8,w9]⟩,⟨10907853450,bn182,[v20,w6,w0,w1,w2,w3,w4,w7,w9]⟩,⟨10907853450,bn183,[v20,w8,w0,w1,w2,w3,w4,w7,w9]⟩,⟨19634136210,bn182,[v26,w6,w0,w1,w2,w3,w4,w7,w8]⟩,⟨19634136210,bn184,[v26,w9,w0,w1,w2,w3,w4,w7,w8]⟩,⟨13089424140,bn185,[v21,w7,w0,w1,w2,w3,w4,w6,w9]⟩,⟨13089424140,bn183,[v21,w8,w0,w1,w2,w3,w4,w6,w9]⟩,⟨21815706900,bn185,[v27,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨21815706900,bn184,[v27,w9,w0,w1,w2,w3,w4,w6,w8]⟩,⟨26178848280,bn183,[v28,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨26178848280,bn184,[v28,w9,w0,w1,w2,w3,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB29 : ([s29] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B29 := rfl
def fB29 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB29a0 : Ck B29 0 9 fB29 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB29a1 : Ck B29 9 11 fB29 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB29a2 : Ck B29 20 12 fB29 := by decide +kernel
lemma hB29 : B29.all fB29 = true := by
  change (B29.drop 0).all fB29 = true
  apply an _ _ 0 9 cB29a0
  apply an _ _ 9 11 cB29a1
  apply an _ _ 20 12 cB29a2
  rw [List.drop_eq_nil_of_le (show B29.length ≤ 32 by decide +kernel)]
  rfl
def U29 : List St := [⟨30541989660,bn182,[v22,w0,w1,w2,w3,w4,w7,w8,w9]⟩,⟨28360418970,bn185,[v23,w0,w1,w2,w3,w4,w6,w8,w9]⟩,⟨23997277590,bn183,[v24,w0,w1,w2,w3,w4,w6,w7,w9]⟩,⟨15270994830,bn184,[v29,w0,w1,w2,w3,w4,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU29 : ([s29] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U29 := rfl
def fU29 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU29a0 : Ck U29 0 4 fU29 := by decide +kernel
lemma hU29 : U29.all fU29 = true := by
  change (U29.drop 0).all fU29 = true
  apply an _ _ 0 4 cU29a0
  rw [List.drop_eq_nil_of_le (show U29.length ≤ 4 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h29 : Rj job s29 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s29] (by decide +kernel) (eqB29.symm ▸ hB29) (eqU29.symm ▸ hU29)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxHeartbeats 0 in
theorem h30 : Rj job s30 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h31 : Rj job s31 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h32 : Rj job s32 := by decide +kernel
set_option maxHeartbeats 0 in
theorem h33 : Rj job s33 := by decide +kernel
def v40 : W := mW 17452565534 bn189 bn190 0 0
def v41 : W := mW 2181572482 bn192 bn193 0 0
def v42 : W := mW 8726372872 bn194 bn195 bn196 0
def v43 : W := mW 32280428804 bn197 bn198 1073741824 0
def B34 : List St := [⟨2181570718,bn74,[v38,w1,w2,w3,w4,w5,w7,w8,w9]⟩,⟨2181570718,bn186,[v38,w6,w1,w2,w3,w4,w5,w7,w8,w9]⟩,⟨4363141406,bn74,[v30,w1,w2,w3,w4,w5,w6,w8,w9]⟩,⟨4363141406,bn187,[v30,w7,w1,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726282782,bn74,[v31,w1,w2,w3,w4,w5,w6,w7,w9]⟩,⟨8726282782,bn188,[v31,w8,w1,w2,w3,w4,w5,w6,w7,w9]⟩,⟨17452565534,bn74,[v40,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨17452565534,bn191,[v40,w9,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨2181572482,bn74,[v41,w0,w2,w3,w4,w5,w7,w8,w9]⟩,⟨2181572482,bn186,[v41,w6,w0,w2,w3,w4,w5,w7,w8,w9]⟩,⟨4363143044,bn74,[v10,w0,w2,w3,w4,w5,w6,w8,w9]⟩,⟨4363143044,bn187,[v10,w7,w0,w2,w3,w4,w5,w6,w8,w9]⟩,⟨8726284168,bn74,[v11,w0,w2,w3,w4,w5,w6,w7,w9]⟩,⟨8726284168,bn188,[v11,w8,w0,w2,w3,w4,w5,w6,w7,w9]⟩,⟨17452566416,bn74,[v36,w0,w2,w3,w4,w5,w6,w7,w8]⟩,⟨17452566416,bn191,[v36,w9,w0,w2,w3,w4,w5,w6,w7,w8]⟩,⟨2181685378,bn74,[v12,w0,w1,w3,w4,w5,w7,w8,w9]⟩,⟨2181685378,bn186,[v12,w6,w0,w1,w3,w4,w5,w7,w8,w9]⟩,⟨4363247876,bn74,[v13,w0,w1,w3,w4,w5,w6,w8,w9]⟩,⟨4363247876,bn187,[v13,w7,w0,w1,w3,w4,w5,w6,w8,w9]⟩,⟨8726372872,bn74,[v42,w0,w1,w3,w4,w5,w6,w7,w9]⟩,⟨8726372872,bn188,[v42,w8,w0,w1,w3,w4,w5,w6,w7,w9]⟩,⟨17452622864,bn74,[v32,w0,w1,w3,w4,w5,w6,w7,w8]⟩,⟨17452622864,bn191,[v32,w9,w0,w1,w3,w4,w5,w6,w7,w8]⟩,⟨2188910722,bn74,[v14,w0,w1,w2,w4,w5,w7,w8,w9]⟩,⟨2188910722,bn186,[v14,w6,w0,w1,w2,w4,w5,w7,w8,w9]⟩,⟨4369957124,bn74,[v39,w0,w1,w2,w4,w5,w6,w8,w9]⟩,⟨4369957124,bn187,[v39,w7,w0,w1,w2,w4,w5,w6,w8,w9]⟩,⟨8732049928,bn74,[v37,w0,w1,w2,w4,w5,w6,w7,w9]⟩,⟨8732049928,bn188,[v37,w8,w0,w1,w2,w4,w5,w6,w7,w9]⟩,⟨17456235536,bn74,[v33,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨17456235536,bn191,[v33,w9,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨2651332738,bn74,[v35,w0,w1,w2,w3,w5,w7,w8,w9]⟩,⟨2651332738,bn186,[v35,w6,w0,w1,w2,w3,w5,w7,w8,w9]⟩,⟨4799348996,bn74,[v15,w0,w1,w2,w3,w5,w6,w8,w9]⟩,⟨4799348996,bn187,[v15,w7,w0,w1,w2,w3,w5,w6,w8,w9]⟩,⟨9095381512,bn74,[v16,w0,w1,w2,w3,w5,w6,w7,w9]⟩,⟨9095381512,bn188,[v16,w8,w0,w1,w2,w3,w5,w6,w7,w9]⟩,⟨17687446544,bn74,[v25,w0,w1,w2,w3,w5,w6,w7,w8]⟩,⟨17687446544,bn191,[v25,w9,w0,w1,w2,w3,w5,w6,w7,w8]⟩,⟨32246341762,bn74,[v17,w0,w1,w2,w3,w4,w7,w8,w9]⟩,⟨32246341762,bn186,[v17,w6,w0,w1,w2,w3,w4,w7,w8,w9]⟩,⟨32280428804,bn74,[v43,w0,w1,w2,w3,w4,w6,w8,w9]⟩,⟨32280428804,bn187,[v43,w7,w0,w1,w2,w3,w4,w6,w8,w9]⟩,⟨32348602888,bn74,[v18,w0,w1,w2,w3,w4,w6,w7,w9]⟩,⟨32348602888,bn188,[v18,w8,w0,w1,w2,w3,w4,w6,w7,w9]⟩,⟨32484951056,bn74,[v34,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨32484951056,bn191,[v34,w9,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨6544712070,bn199,[v19,w6,w7,w0,w1,w2,w3,w4,w5,w8,w9]⟩,⟨10907853450,bn186,[v20,w6,w0,w1,w2,w3,w4,w5,w7,w9]⟩,⟨10907853450,bn188,[v20,w8,w0,w1,w2,w3,w4,w5,w7,w9]⟩,⟨10907853450,bn200,[v20,w6,w8,w0,w1,w2,w3,w4,w5,w7,w9]⟩,⟨19634136210,bn201,[v26,w6,w9,w0,w1,w2,w3,w4,w5,w7,w8]⟩,⟨13089424140,bn202,[v21,w7,w8,w0,w1,w2,w3,w4,w5,w6,w9]⟩,⟨21815706900,bn187,[v27,w7,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨21815706900,bn191,[v27,w9,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨21815706900,bn203,[v27,w7,w9,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨26178848280,bn204,[v28,w8,w9,w0,w1,w2,w3,w4,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB34 : ([s34] : List St).flatMap (kidsLB 32723560350 bn14 bn15 10) = B34 := rfl
def fB34 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 1 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cB34a0 : Ck B34 0 10 fB34 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB34a1 : Ck B34 10 16 fB34 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB34a2 : Ck B34 26 6 fB34 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB34a3 : Ck B34 32 6 fB34 := by decide +kernel
set_option maxHeartbeats 0 in
lemma cB34a4 : Ck B34 38 20 fB34 := by decide +kernel
lemma hB34 : B34.all fB34 = true := by
  change (B34.drop 0).all fB34 = true
  apply an _ _ 0 10 cB34a0
  apply an _ _ 10 16 cB34a1
  apply an _ _ 26 6 cB34a2
  apply an _ _ 32 6 cB34a3
  apply an _ _ 38 20 cB34a4
  rw [List.drop_eq_nil_of_le (show B34.length ≤ 58 by decide +kernel)]
  rfl
def U34 : List St := [⟨30541989660,bn186,[v22,w0,w1,w2,w3,w4,w5,w7,w8,w9]⟩,⟨28360418970,bn187,[v23,w0,w1,w2,w3,w4,w5,w6,w8,w9]⟩,⟨23997277590,bn188,[v24,w0,w1,w2,w3,w4,w5,w6,w7,w9]⟩,⟨15270994830,bn191,[v29,w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eqU34 : ([s34] : List St).flatMap (kidsLU 32723560350 bn14 bn15 10) = U34 := rfl
def fU34 (c : St) : Bool := !noptF 32723560350 2485707030 30237853320 bn14 bn15 10 0 c.ls c.pz c.ws
set_option maxHeartbeats 0 in
lemma cU34a0 : Ck U34 0 4 fU34 := by decide +kernel
lemma hU34 : U34.all fU34 = true := by
  change (U34.drop 0).all fU34 = true
  apply an _ _ 0 4 cU34a0
  rw [List.drop_eq_nil_of_le (show U34.length ≤ 4 by decide +kernel)]
  rfl
set_option maxHeartbeats 0 in
theorem h34 : Rj job s34 := by
  have e := expand_refute 32723560350 2485707030 30237853320 bn14 bn15 8 1 [s34] (by decide +kernel) (eqB34.symm ▸ hB34) (eqU34.symm ▸ hU34)
  simpa only [Rj, Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 (cell h25 (cell h26 (cell h27 (cell h28 (cell h29 (cell h30 (cell h31 (cell h32 (cell h33 (cell h34 rfl)))))))))))))))))))))))))))))))))))
end N82
theorem g82 : SubRefute 32723560350 11 1 := N82.job.cert N82.valid (bc g24 (bc g55 (bc g56 (bc g69 (bc g70 (bc g73 (bc g76 (bc g29 (bc g33 (bc g77 (bc g78 (bc g80 (bc g59 (bc g60 (bc g81 (bc g54 (bc g68 bnil))))))))))))))))) N82.result
def j83 : Job := ⟨68719476735,2502750519,66216726216,bn205,32,31,11,1,[(32723560350,12)]⟩
set_option maxHeartbeats 0 in
theorem g83 : SubRefute 68719476735 11 1 := j83.cert (by decide +kernel) (bc g82 bnil) (by decide +kernel)
end PEqualNP.Outside.L_meta_130748.PorTransfer.Grid605

open PEqualNP.Outside.L_meta_130748.PorTransfer in
open PEqualNP.Outside.L_meta_130748.PorTransfer.Grid605 in
theorem PEqualNP.Outside.L_meta_130748 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C →
  12 ≤ C.size) := finish_from_certificate g83
