import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3275_aux

section

namespace SpanningPathGadget

def sgB : Bool → Bool → Bool → List ℕ
  | false, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 10, 5, 7, 12]
  | false, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 11, 46, 47, 13]
  | false, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 11, 46, 47, 13]
  | false, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 10, 5, 7, 12]
  | true, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 8, 17, 1, 2, 9, 11, 46, 47, 13]
  | true, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 9, 2, 1, 17, 8, 11, 46, 47, 13]


abbrev Slot := Bool × Fin 24

def node (x y j : Bool) (p : ℕ) : ℕ :=
  if p = 0 then 48+j.toNat else (sgB x y j).getD (p-1) 50

def edge (x y : Bool) (z : Slot) : ℕ × ℕ :=
  let a := node x y z.1 z.2.val
  let b := node x y z.1 (z.2.val+1)
  if z.2.val % 2 = 0 then (a,b) else (b,a)

def inSquare (e : ℕ × ℕ) : Bool :=
  decide (e.1 < 12 ∧ e.2 < 12 ∧ e.1 / 4 = e.2 / 4 ∧ e.1 % 4 < 2 ∧ 2 ≤ e.2 % 4)

def baseKey (e : ℕ × ℕ) : ℕ × ℕ :=
  if inSquare e then (e.1,4*(e.1/4)+2+e.1 % 2) else e

theorem exact_sockets : ∀ (x y : Bool) (z : Slot), ∃ j : Slot, baseKey (edge x y z) = edge false false j := by
  decide +kernel

theorem keys_injective : ∀ (x y : Bool) (a b : Slot),
    baseKey (edge x y a) = baseKey (edge x y b) → a = b := by decide +kernel

theorem traversal : ∀ (x y b : Bool), node x y b 0 = 48+b.toNat ∧
    node x y b 24 = 12+(xor b (!x && y)).toNat := by decide

theorem base_key_fixed : ∀ z : Slot, baseKey (edge false false z) = edge false false z := by decide +kernel

theorem edge_inj {x y : Bool} : Function.Injective (edge x y) := fun _ _ h =>
  keys_injective x y _ _ (congrArg baseKey h)

noncomputable def socket (x y : Bool) : Equiv.Perm Slot := by
  let f := fun z => Classical.choose (exact_sockets x y z)
  have hf (z : Slot) : baseKey (edge x y z) = edge false false (f z) := Classical.choose_spec (exact_sockets x y z)
  have hi : Function.Injective f := by
    intro a b eq
    exact keys_injective x y a b ((hf a).trans ((congrArg (edge false false) eq).trans (hf b).symm))
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hi)

theorem socket_spec (x y : Bool) (z : Slot) :
    baseKey (edge x y z) = edge false false (socket x y z) := Classical.choose_spec (exact_sockets x y z)

end SpanningPathGadget

namespace SpanningPathGadget

def port : Fin 3 → Bool → Slot
  | 0,false => (true,18)
  | 0,true => (false,17)
  | 1,false => (true,13)
  | 1,true => (false,22)
  | 2,false => (false,20)
  | 2,true => (true,20)

def phase (a : Fin 3 → Bool) (z : Slot) : Slot :=
  if z = port 0 false then port 0 (a 0)
  else if z = port 0 true then port 0 (!(a 0))
  else if z = port 1 false then port 1 (a 1)
  else if z = port 1 true then port 1 (!(a 1))
  else if z = port 2 false then port 2 (a 2)
  else if z = port 2 true then port 2 (!(a 2))
  else z

theorem phase_port : ∀ (a : Fin 3 → Bool) (i : Fin 3) (j : Bool),
    phase a (port i j) = port i (xor j (a i)) := by decide +kernel

theorem phase_comp : ∀ (a b : Fin 3 → Bool) (z : Slot),
    phase b (phase a z) = phase (fun i => xor (a i) (b i)) z := by decide +kernel

theorem phase_zero : ∀ z, phase (fun _ => false) z = z := by decide +kernel

def phaseEquiv (a : Fin 3 → Bool) : Equiv.Perm Slot where
  toFun := phase a
  invFun := phase a
  left_inv := fun z => by rw [phase_comp]; simpa using phase_zero z
  right_inv := fun z => by rw [phase_comp]; simpa using phase_zero z

def controls (x y : Bool) (i : Fin 3) := if i = 2 then y else x

theorem socket_formula : ∀ (x y : Bool) (z t : Slot), baseKey (edge x y z) = edge false false t →
    edge x y z = ((edge false false t).1,(edge false false (phase (controls x y) t)).2) := by
  decide +kernel

theorem socket_endpoints (x y : Bool) (z : Slot) :
    edge x y z = ((edge false false (socket x y z)).1,
      (edge false false (phase (controls x y) (socket x y z))).2) :=
  socket_formula x y z _ (socket_spec x y z)

theorem read_ports : ∀ (g : Fin 3) (a : Bool),
    edge false false (port g a) = (4*g.val+a.toNat,4*g.val+2+a.toNat) := by decide +kernel

theorem static_phase {z : Slot} (h : ∀ g a, z ≠ port g a) (v : Fin 3 → Bool) : phase v z = z := by
  simp [phase,h]

end SpanningPathGadget

namespace SpanningPathShares
open Finset

abbrev Bit := ZMod 2

end SpanningPathShares

namespace SpanningPathStretch
open Finset
open SpanningPathShares

def partialParity {n : ℕ} (w : Fin n → Bit) (t : ℕ) := ∑ j : Fin n with j.val < t, w j

theorem prefix_step {n : ℕ} (w : Fin n → Bit) (t : Fin n) :
    partialParity w (t.val+1) = partialParity w t.val + w t := by
  have hi : (univ.filter fun j : Fin n => j.val < t.val+1) =
      insert t (univ.filter fun j : Fin n => j.val < t.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  simp only [partialParity,hi]
  rw [sum_insert (by simp)]
  abel

theorem prefix_zero {n : ℕ} (w : Fin n → Bit) : partialParity w 0 = 0 := by simp [partialParity]
theorem prefix_all {n : ℕ} (w : Fin n → Bit) : partialParity w n = ∑ j, w j := by simp [partialParity]

end SpanningPathStretch

namespace SpanningPathBlock
open SpanningPathGadget SpanningPathShares SpanningPathStretch

private theorem node_lt : ∀ (x y : Bool) (z : Slot), node x y z.1 (z.2.val+1) < 48 := by decide +kernel
private theorem node_inj : ∀ (x y : Bool) (a b : Slot),
    node x y a.1 (a.2.val+1) = node x y b.1 (b.2.val+1) → a = b := by decide +kernel

noncomputable def baseNodes (x y : Bool) : Slot ≃ Fin 48 := by
  let f (z : Slot) : Fin 48 := ⟨node x y z.1 (z.2.val+1), node_lt x y z⟩
  have hf : Function.Injective f := fun a b h => node_inj x y a b (congrArg Fin.val h)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf,by decide⟩)

def bit (a : Bit) : Bool := decide (a ≠ 0)

private theorem bit_add : ∀ a b : Bit, bit (a+b) = xor (bit a) (bit b) := by decide

abbrev Word (t : ℕ) := Fin 3 → Fin (t+1) → Bit

def phaseAt {t : ℕ} (w : Word t) (i : ℕ) := fun g => bit (partialParity (w g) i)
def shareAt {t : ℕ} (w : Word t) (i : Fin (t+1)) := fun g => bit (w g i)

theorem phase_step {t : ℕ} (w : Word t) (i : Fin (t+1)) (z : Slot) :
    phase (phaseAt w (i.val+1)) z = phase (shareAt w i) (phase (phaseAt w i.val) z) := by
  rw [phase_comp]
  congr 1
  funext g
  exact (congrArg bit (prefix_step (w g) i)).trans (bit_add _ _)

theorem phase_start {t : ℕ} (w : Word t) (z : Slot) : phase (phaseAt w 0) z = z := by
  have h : phaseAt w 0 = fun _ => false := by funext; simp [phaseAt,bit,prefix_zero]
  rw [h,phase_zero]

def reflect {t : ℕ} (z : Slot) (r : Fin t) := if z.2.val % 2 = 0 then r else r.rev

theorem reflect_twice {t : ℕ} (z : Slot) (r : Fin t) : reflect z (reflect z r) = r := by
  by_cases h : z.2.val % 2 = 0 <;> simp [reflect,h]

abbrev Vert (t : ℕ) := Fin 48 ⊕ (Fin (2*t) × Slot)
abbrev Loc (t : ℕ) := Slot × Option (Fin (2*t))

noncomputable def visit {t : ℕ} (x y : Bool) (w : Word t) : Loc t ≃ Vert t where
  toFun := fun u => match u.2 with
    | none => Sum.inl (baseNodes x y u.1)
    | some r =>
      let q := reflect u.1 r
      Sum.inr (q,phase (phaseAt w (q.val/2+1)) (socket x y u.1))
  invFun := fun h => match h with
    | Sum.inl v => ((baseNodes x y).symm v, none)
    | Sum.inr (q,s) =>
      let z := (socket x y).symm ((phaseEquiv (phaseAt w (q.val/2+1))).symm s)
      (z,some (reflect z q))
  left_inv := by
    rintro ⟨z,_|r⟩
    · simp
    · dsimp only
      let q := reflect z r
      have h (p : Fin (2*t)) : (phaseEquiv (phaseAt w (p.val/2+1))).symm
          (phase (phaseAt w (p.val/2+1)) (socket x y z)) = socket x y z :=
        Equiv.symm_apply_apply _ _
      rw [h,Equiv.symm_apply_apply,reflect_twice]
  right_inv := by
    rintro (v|⟨q,s⟩)
    · simp
    · dsimp only
      rw [reflect_twice,Equiv.apply_symm_apply]
      exact congrArg (fun a => Sum.inr (q,a)) ((phaseEquiv _).apply_symm_apply s)

end SpanningPathBlock

namespace SpanningPathBlock
open Finset SpanningPathGadget SpanningPathShares SpanningPathStretch

abbrev Raw (t : ℕ) := ℕ ⊕ (Fin (2*t) × Slot)
abbrev Arc (t : ℕ) := Raw t × Raw t

def leftAt {t : ℕ} (i : Fin (t+1)) (z : Slot) : Raw t :=
  if h : i.val = 0 then .inl (edge false false z).1
  else .inr (⟨2*i.val-1,by have := i.isLt; omega⟩,z)

def rightAt {t : ℕ} (i : Fin (t+1)) (z : Slot) : Raw t :=
  if h : i.val = t then .inl (edge false false z).2
  else .inr (⟨2*i.val,by have := i.isLt; omega⟩,z)

def matchLayer {t : ℕ} (w : Word t) (i : Fin (t+1)) : Finset (Arc t) :=
  univ.image fun z => (leftAt i z,rightAt i (phase (shareAt w i) z))

def connectorLayer {t : ℕ} (i : Fin t) : Finset (Arc t) :=
  univ.image fun z => (leftAt i.succ z,rightAt i.castSucc z)

def localEdges {t : ℕ} (w : Word t) : Finset (Arc t) :=
  univ.biUnion (matchLayer w) ∪ univ.biUnion (connectorLayer (t := t))

def along {t : ℕ} (w : Word t) (z : Slot) (p : Fin (2*t+2)) : Raw t :=
  if h0 : p.val = 0 then .inl (edge false false z).1
  else if h1 : p.val = 2*t+1 then .inl (edge false false (phase (phaseAt w (t+1)) z)).2
  else .inr (⟨p.val-1,by have := p.isLt; omega⟩,phase (phaseAt w ((p.val-1)/2+1)) z)

theorem along_even {t : ℕ} (w : Word t) (z : Slot) (i : Fin (t+1)) :
    along w z ⟨2*i.val,by have := i.isLt; omega⟩ = leftAt i (phase (phaseAt w i.val) z) := by
  by_cases h : i.val=0
  · simp [along,leftAt,h,phase_start]
  · have hn : 2*i.val ≠ 0 := by omega
    have he : 2*i.val ≠ 2*t+1 := by omega
    have hq : (2*i.val-1)/2+1 = i.val := by omega
    simp [along,leftAt,h,hn,he,hq]

theorem along_odd {t : ℕ} (w : Word t) (z : Slot) (i : Fin (t+1)) :
    along w z ⟨2*i.val+1,by have := i.isLt; omega⟩ = rightAt i (phase (phaseAt w (i.val+1)) z) := by
  by_cases h : i.val=t
  · simp [along,rightAt,h]
  · simp [along,rightAt,h]

theorem along_edge {t : ℕ} (w : Word t) (z : Slot) (i : Fin (2*t+1)) :
    (along w z i.castSucc,along w z i.succ) ∈ localEdges w ∨
      (along w z i.succ,along w z i.castSucc) ∈ localEdges w := by
  by_cases he : i.val % 2 = 0
  · let j : Fin (t+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have h0 : i.castSucc = (⟨2*j.val,by have := j.isLt; omega⟩ : Fin (2*t+2)) := Fin.ext (by dsimp [j]; omega)
    have h1 : i.succ = (⟨2*j.val+1,by have := j.isLt; omega⟩ : Fin (2*t+2)) := Fin.ext (by dsimp [j]; omega)
    rw [h0,h1,along_even,along_odd,phase_step]
    exact Or.inl (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image_of_mem _ (mem_univ (phase (phaseAt w j.val) z))⟩))
  · let j : Fin t := ⟨i.val/2,by have := i.isLt; omega⟩
    have h0 : i.castSucc = (⟨2*j.castSucc.val+1,by have := j.isLt; dsimp; omega⟩ : Fin (2*t+2)) :=
      Fin.ext (by dsimp [j]; omega)
    have h1 : i.succ = (⟨2*j.succ.val,by have := j.isLt; dsimp; omega⟩ : Fin (2*t+2)) :=
      Fin.ext (by dsimp [j]; omega)
    rw [h0,h1,along_even,along_odd]
    exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image_of_mem _ (mem_univ (phase (phaseAt w (j.val+1)) z))⟩))

theorem along_ports {t : ℕ} (w : Word t) (z : Slot) :
    along w z 0 = .inl (edge false false z).1 ∧
    along w z (Fin.last (2*t+1)) = .inl (edge false false (phase (phaseAt w (t+1)) z)).2 := by
  simp [along]

theorem routing_ports {t : ℕ} (w : Word t) (x y : Bool) (h : phaseAt w (t+1) = controls x y)
    (z : Slot) : along w (socket x y z) 0 = .inl (edge x y z).1 ∧
      along w (socket x y z) (Fin.last (2*t+1)) = .inl (edge x y z).2 := by
  obtain ⟨a,b⟩ := along_ports w (socket x y z)
  rw [h] at b
  have e := socket_endpoints x y z
  exact ⟨a.trans (congrArg (fun q : ℕ × ℕ => Sum.inl q.1) e).symm,
    b.trans (congrArg (fun q : ℕ × ℕ => Sum.inl q.2) e).symm⟩

end SpanningPathBlock

namespace SpanningPathBlock
open SpanningPathGadget

def raw {t : ℕ} : Vert t → Raw t := Sum.map Fin.val id

def tailLoc {t : ℕ} (r : Fin (2*t+1)) : Option (Fin (2*t)) :=
  if h : r.val < 2*t then some ⟨r.val,h⟩ else none

def tailEquiv (t : ℕ) : Fin (2*t+1) ≃ Option (Fin (2*t)) where
  toFun := tailLoc
  invFun := fun x => x.elim (Fin.last (2*t)) Fin.castSucc
  left_inv := by
    intro x
    unfold tailLoc
    split
    · rfl
    · apply Fin.ext
      change 2*t = x.val
      have := x.isLt
      omega
  right_inv := by
    rintro (_|x) <;> simp [tailLoc]

noncomputable def cell {t : ℕ} (w : Word t) (x y : Bool) (z : Slot) (d : Fin (2*t+2)) : Raw t :=
  along w (socket x y z) (if z.2.val % 2 = 0 then d else d.rev)

theorem cell_ports {t : ℕ} (w : Word t) (x y : Bool) (h : phaseAt w (t+1) = controls x y)
    (z : Slot) : cell w x y z 0 = .inl (node x y z.1 z.2.val) ∧
      cell w x y z (Fin.last (2*t+1)) = .inl (node x y z.1 (z.2.val+1)) := by
  obtain ⟨a,b⟩ := routing_ports w x y h z
  by_cases hz : z.2.val % 2 = 0
  · simpa only [cell,hz,ite_true,Fin.rev_zero,Fin.rev_last,edge] using And.intro a b
  · simpa only [cell,hz,ite_false,Fin.rev_zero,Fin.rev_last,edge] using And.intro b a

theorem cell_edge {t : ℕ} (w : Word t) (x y : Bool) (z : Slot) (i : Fin (2*t+1)) :
    (cell w x y z i.castSucc,cell w x y z i.succ) ∈ localEdges w ∨
    (cell w x y z i.succ,cell w x y z i.castSucc) ∈ localEdges w := by
  by_cases hz : z.2.val % 2 = 0
  · simpa only [cell,hz,ite_true] using along_edge w (socket x y z) i
  · have h := (along_edge w (socket x y z) i.rev).symm
    simpa only [cell,hz,ite_false,Fin.rev_castSucc,Fin.rev_succ] using h

theorem cell_visit {t : ℕ} (w : Word t) (x y : Bool) (hp : phaseAt w (t+1) = controls x y)
    (z : Slot) (r : Fin (2*t+1)) :
    cell w x y z r.succ = raw (visit x y w (z,tailLoc r)) := by
  by_cases hr : r.val < 2*t
  · let d : Fin (2*t) := ⟨r.val,hr⟩
    have htail : tailLoc r = some d := by simp [tailLoc,hr,d]
    rw [htail]
    change cell w x y z r.succ = .inr (reflect z d,phase (phaseAt w ((reflect z d).val/2+1)) (socket x y z))
    by_cases hz : z.2.val % 2 = 0
    · have hn : r.val ≠ 2*t := by omega
      simp [cell,hz,reflect,along,d,hn]
    · have hr0 : (r.succ.rev).val ≠ 0 := by simp [Fin.rev]; omega
      have hr1 : (r.succ.rev).val ≠ 2*t+1 := by simp [Fin.rev]; omega
      have eq : (r.succ.rev).val - 1 = d.rev.val := by simp [Fin.rev,d]; omega
      simp only [cell,hz,ite_false,along,hr0,hr1,reflect,eq,dite_false]
  · have hlast : r.succ = Fin.last (2*t+1) := by apply Fin.ext; have := r.isLt; change r.val+1 = 2*t+1; omega
    rw [hlast,(cell_ports w x y hp z).2]
    simp only [tailLoc,hr,dite_false]
    rfl

def FullLoc (t : ℕ) := Bool × Fin (24*(2*t+1))

noncomputable def fullVisit {t : ℕ} (w : Word t) (x y : Bool) : FullLoc t ≃ Vert t :=
  ((Equiv.refl Bool).prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc Bool (Fin 24) (Fin (2*t+1))).symm.trans
      (((Equiv.refl Slot).prodCongr (tailEquiv t)).trans (visit x y w)))

theorem visit_index {t : ℕ} (w : Word t) (x y : Bool) (hp : phaseAt w (t+1) = controls x y)
    (j : Bool) (q : Fin 24) (r : Fin (2*t+1)) :
    raw (fullVisit w x y (j,finProdFinEquiv (q,r))) = cell w x y (j,q) r.succ := by
  change raw (visit x y w ((j,(finProdFinEquiv.symm (finProdFinEquiv (q,r))).1),
    tailLoc ((finProdFinEquiv.symm (finProdFinEquiv (q,r))).2))) = _
  rw [Equiv.symm_apply_apply]
  exact (cell_visit w x y hp (j,q) r).symm

end SpanningPathBlock

namespace SpanningPathWhole
open SpanningPathBlock SpanningPathGadget

abbrev width (t : ℕ) := 24*(2*t+1)
abbrev Length (k t pad : ℕ) := k*width t + pad
abbrev Time (k t pad : ℕ) := Option ((Fin k × Fin (width t)) ⊕ Fin pad)
abbrev Site (k t pad : ℕ) := Bool ⊕ ((Fin k × Vert t) ⊕ (Bool × Fin pad))

def times (k t pad : ℕ) : Fin (Length k t pad+1) ≃ Time k t pad :=
  (finSuccEquiv _).trans ((finSumFinEquiv.symm.trans
    (finProdFinEquiv.symm.sumCongr (Equiv.refl _))).optionCongr)

def within {k t pad : ℕ} (i : Fin k) (q : Fin (width t)) : Fin (Length k t pad+1) :=
  ((finProdFinEquiv (i,q)).castAdd pad).succ
def padding {k t pad : ℕ} (q : Fin pad) : Fin (Length k t pad+1) :=
  (q.natAdd (k*width t)).succ

theorem time_start {k t pad : ℕ} : times k t pad 0 = none := by simp [times]
theorem time_within {k t pad : ℕ} (i : Fin k) (q : Fin (width t)) :
    times k t pad (within i q) = some (.inl (i,q)) := by
  change Option.map _ (finSuccEquiv _ ((finProdFinEquiv (i,q)).castAdd pad).succ) = _
  rw [finSuccEquiv_succ,Option.map_some]
  change some (Sum.map finProdFinEquiv.symm id (finSumFinEquiv.symm ((finProdFinEquiv (i,q)).castAdd pad))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  change some (Sum.inl (finProdFinEquiv.symm (finProdFinEquiv (i,q))) : (Fin k × Fin (width t)) ⊕ Fin pad) = _
  rw [Equiv.symm_apply_apply]
theorem time_padding {k t pad : ℕ} (q : Fin pad) :
    times k t pad (padding q) = some (.inr q) := by
  change Option.map _ (finSuccEquiv _ (q.natAdd (k*width t)).succ) = _
  rw [finSuccEquiv_succ,Option.map_some]
  change some (Sum.map finProdFinEquiv.symm id (finSumFinEquiv.symm (q.natAdd (k*width t)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

def carry {k : ℕ} (x y : Fin k → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => xor (carry x y i) (if h : i<k then !(x ⟨i,h⟩) && y ⟨i,h⟩ else false)

theorem carry_step {k : ℕ} (x y : Fin k → Bool) (i : Fin k) :
    carry x y (i.val+1) = xor (carry x y i.val) (!(x i) && y i) := by simp [carry,i.isLt]

def swapRail (s : Bool) : Equiv.Perm Bool where
  toFun := fun b => xor b s
  invFun := fun b => xor b s
  left_inv := by cases s <;> decide
  right_inv := by cases s <;> decide

noncomputable def visits {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) :
    Bool × Time k t pad ≃ Site k t pad where
  toFun := fun a => match a.2 with
    | none => .inl a.1
    | some (.inl (i,q)) => .inr (.inl (i,fullVisit (w i) (x i) (y i) (swapRail (carry x y i.val) a.1,q)))
    | some (.inr q) => .inr (.inr (swapRail (carry x y k) a.1,q))
  invFun := fun a => match a with
    | .inl b => (b,none)
    | .inr (.inl (i,v)) =>
      let z := (fullVisit (w i) (x i) (y i)).symm v
      ((swapRail (carry x y i.val)).symm z.1,some (.inl (i,z.2)))
    | .inr (.inr (b,q)) => ((swapRail (carry x y k)).symm b,some (.inr q))
  left_inv := by
    rintro ⟨b,_|(⟨i,q⟩|q)⟩ <;> simp
    have e := (fullVisit (w i) (x i) (y i)).symm_apply_apply ((swapRail (carry x y i.val) b,q) : FullLoc t)
    rw [e]
    simp
  right_inv := by
    rintro (b | (⟨i,v⟩ | ⟨b,q⟩)) <;> simp
    exact (fullVisit (w i) (x i) (y i)).apply_symm_apply v

noncomputable def walk {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) :
    Bool × Fin (Length k t pad+1) ≃ Site k t pad :=
  ((Equiv.refl Bool).prodCongr (times k t pad)).trans (visits x y w)

theorem start {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool) :
    walk (pad := pad) x y w (b,0) = .inl b := by
  change visits x y w (b,times k t pad 0) = _
  rw [time_start]; rfl

theorem inside {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool)
    (i : Fin k) (q : Fin (width t)) :
    walk (pad := pad) x y w (b,within i q) =
      .inr (.inl (i,fullVisit (w i) (x i) (y i) (xor b (carry x y i.val),q))) := by
  change visits x y w (b,times k t pad (within i q)) = _
  rw [time_within]; rfl

theorem padded {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t) (b : Bool)
    (q : Fin pad) : walk x y w (b,padding q) = .inr (.inr (xor b (carry x y k),q)) := by
  change visits x y w (b,times k t pad (padding q)) = _
  rw [time_padding]; rfl

def exitSite {k t pad : ℕ} (i : Fin k) (b : Bool) : Site k t pad :=
  .inr (.inl (i,.inl ⟨12+b.toNat,by cases b <;> decide⟩))

def boundary {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) : Site k t pad :=
  if h : i.val=0 then .inl b else exitSite ⟨i.val-1,by have := i.isLt; omega⟩ b

def mount {k t pad : ℕ} (i : Fin k) : Raw t → Site k t pad :=
  Sum.elim (fun a => if h : a < 48 then .inr (.inl (i,.inl ⟨a,h⟩)) else
    boundary i.castSucc (decide (a=49))) (fun z => .inr (.inl (i,.inr z)))

theorem mount_vert {k t pad : ℕ} (i : Fin k) (v : Vert t) :
    mount (pad := pad) i (raw v) = .inr (.inl (i,v)) := by
  rcases v with a | z
  · simp [mount,raw,a.isLt]
  · rfl

theorem mount_entry {k t pad : ℕ} (i : Fin k) (b : Bool) :
    mount (t := t) (pad := pad) i (.inl (48+b.toNat)) = boundary i.castSucc b := by
  cases b <;> simp [mount]

theorem mount_exit {k t pad : ℕ} (i : Fin k) (b : Bool) :
    mount (t := t) (pad := pad) i (.inl (12+b.toNat)) = boundary i.succ b := by
  cases b <;> simp [mount,boundary,exitSite]

end SpanningPathWhole

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget

def sdB : List Bool := [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false]

def siteLeft {k t pad : ℕ} : Site k t pad → Bool
  | .inl _ => true
  | .inr (.inl (_, .inl v)) => sdB.getD v.val false
  | .inr (.inl (_, .inr (q,_))) => decide (q.val % 2 = 1)
  | .inr (.inr (_,q)) => decide (q.val % 2 = 1)

def rawLeft {t : ℕ} : Raw t → Bool
  | .inl v => if v < 48 then sdB.getD v false else true
  | .inr (q,_) => decide (q.val % 2 = 1)

theorem left_exit (b : Bool) : sdB.getD (12+b.toNat) false = true := by cases b <;> decide

theorem boundary_left {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) :
    siteLeft (boundary (t := t) (pad := pad) i b) = true := by
  unfold boundary
  split
  · rfl
  · exact left_exit b

theorem side_mount {k t pad : ℕ} (i : Fin k) (p : Raw t) :
    siteLeft (mount (pad := pad) i p) = rawLeft p := by
  rcases p with v | ⟨q,s⟩
  · by_cases h : v<48
    · simp [mount,rawLeft,h,siteLeft]
    · simp [mount,rawLeft,h,boundary_left]
  · rfl

theorem baseline_sides : ∀ z : Slot,
    (if (edge false false z).1 < 48 then sdB.getD (edge false false z).1 false else true) = true ∧
    (if (edge false false z).2 < 48 then sdB.getD (edge false false z).2 false else true) = false := by
  decide +kernel

theorem layer_sides {t : ℕ} (i : Fin (t+1)) (a b : Slot) :
    rawLeft (leftAt i a) = true ∧ rawLeft (rightAt i b) = false := by
  constructor
  · unfold leftAt
    split
    · exact (baseline_sides a).1
    · change decide ((2*i.val-1) % 2 = 1) = true
      simp only [decide_eq_true_eq]
      omega
  · unfold rightAt
    split
    · exact (baseline_sides b).2
    · simp [rawLeft]

theorem edges_sides {t : ℕ} (w : Word t) {e : Arc t} (he : e ∈ localEdges w) :
    rawLeft e.1 = true ∧ rawLeft e.2 = false := by
  rcases mem_union.mp he with hm | hj
  · obtain ⟨i,_,h⟩ := mem_biUnion.mp hm
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact layer_sides _ _ _
  · obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ⟨(layer_sides i.succ z z).1,(layer_sides i.castSucc z z).2⟩

end SpanningPathWhole

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget

variable {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))

include hp in
theorem post_at (b : Bool) (i : Fin k) (q : Fin 24) (r : Fin (2*t+1))
    (p : Fin (Length k t pad+1)) (h : p.val = width t*i.val + (2*t+1)*q.val + r.val+1) :
    walk x y w (b,p) = mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q) r.succ) := by
  have e : p = within i (finProdFinEquiv (q,r)) := by
    apply Fin.ext
    rw [h]
    change _ = r.val+(2*t+1)*q.val+width t*i.val+1
    omega
  rw [e,inside,← visit_index _ _ _ (hp i),mount_vert]

include hp in
theorem at_boundary (b : Bool) (i : Fin (k+1)) (p : Fin (Length k t pad+1))
    (h : p.val = width t * i.val) :
    walk x y w (b,p) = boundary i (xor b (carry x y i.val)) := by
  refine Fin.cases ?_ (fun j => ?_) i p h
  · intro p h
    have he : p = 0 := Fin.ext (by simpa using h)
    rw [he,start]
    simp [boundary,carry]
  · intro p h
    have hz : p.val = width t*j.val + (2*t+1)*(Fin.last 23).val + (Fin.last (2*t)).val + 1 := by
      rw [h]
      change width t*(j.val+1) = width t*j.val + (2*t+1)*23 + 2*t+1
      unfold width
      ring
    rw [post_at x y w hp b j (Fin.last 23) (Fin.last (2*t)) p hz]
    change mount j (cell (w j) (x j) (y j) (xor b (carry x y j.val),Fin.last 23)
      (Fin.last (2*t+1))) = _
    rw [(cell_ports _ _ _ (hp j) _).2]
    change mount j (.inl (node (x j) (y j) (xor b (carry x y j.val)) 24)) = _
    rw [(traversal _ _ _).2,mount_exit]
    change boundary j.succ _ = boundary j.succ (xor b (carry x y (j.val+1)))
    rw [carry_step,Bool.xor_assoc]

include hp in
theorem at_cell (b : Bool) (i : Fin k) (q : Fin 24) (d : Fin (2*t+2))
    (p : Fin (Length k t pad+1)) (h : p.val = width t*i.val + (2*t+1)*q.val + d.val) :
    walk x y w (b,p) = mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q) d) := by
  revert p
  refine Fin.cases ?_ (fun r p h => post_at x y w hp b i q r p (by simpa [Nat.add_assoc] using h)) d
  intro p h
  rw [(cell_ports _ _ _ (hp i) _).1]
  by_cases hq : q.val=0
  · have h' : p.val = width t*i.castSucc.val := by simpa [hq] using h
    rw [at_boundary x y w hp b i.castSucc p h']
    simp [node,hq,mount_entry]
  · let q' : Fin 24 := ⟨q.val-1,by have := q.isLt; omega⟩
    have qq : q'.val+1=q.val := by dsimp [q']; omega
    have hz : p.val = width t*i.val+(2*t+1)*q'.val+(Fin.last (2*t)).val+1 := by
      simpa [← qq, Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    rw [post_at x y w hp b i q' (Fin.last (2*t)) p hz]
    change mount i (cell (w i) (x i) (y i) (xor b (carry x y i.val),q') (Fin.last (2*t+1))) = _
    rw [(cell_ports _ _ _ (hp i) _).2]
    simp only [qq]

def padStart (k t pad : ℕ) (b : Bool) := boundary (t := t) (pad := pad) (Fin.last k) b

def padFrom {k t pad : ℕ} (q : Fin pad) (b : Bool) : Site k t pad :=
  if h : q.val = 0 then padStart k t pad b else .inr (.inr (b,⟨q.val-1,by have := q.isLt; omega⟩))

def padTo {k t pad : ℕ} (q : Fin pad) (b : Bool) : Site k t pad := .inr (.inr (b,q))

include hp in
theorem at_pad_source (b : Bool) (q : Fin pad) :
    walk x y w (b,(q.natAdd (k*width t)).castSucc) = padFrom q (xor b (carry x y k)) := by
  by_cases h : q.val=0
  · rw [at_boundary x y w hp b (Fin.last k) _ (by change k*width t + q.val = width t*k; rw [h]; ring)]
    simp [padFrom,h,padStart]
  · let q' : Fin pad := ⟨q.val-1,by have := q.isLt; omega⟩
    have pq : (q.natAdd (k*width t)).castSucc = padding q' := by
      apply Fin.ext
      change k*width t+q.val = k*width t + (q.val-1)+1
      omega
    rw [pq,padded]
    simp [padFrom,h,q']

def imageArc {α β : Type} (g : α → β) (e : α × α) := (g e.1,g e.2)

open Classical in
noncomputable def rawEdges (k t pad : ℕ) (w : Fin k → Word t) : Finset (Site k t pad × Site k t pad) :=
  (univ.biUnion fun i => (localEdges (w i)).image (imageArc (mount i))) ∪
    univ.image (fun z : Bool × Fin pad =>
      if z.2.val % 2 = 0 then (padFrom z.2 z.1,padTo z.2 z.1) else (padTo z.2 z.1,padFrom z.2 z.1))

include hp in
theorem traces (b : Bool) (p : Fin (Length k t pad)) :
    (walk x y w (b,p.castSucc),walk x y w (b,p.succ)) ∈ rawEdges k t pad w ∨
    (walk x y w (b,p.succ),walk x y w (b,p.castSucc)) ∈ rawEdges k t pad w := by
  classical
  obtain ⟨sl,rfl⟩ := finSumFinEquiv.surjective p
  rcases sl with v | v
  · obtain ⟨⟨i,z⟩,rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨⟨q,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    rw [at_cell x y w hp b i q r.castSucc _ (by
      change (r.val+(2*t+1)*q.val)+width t*i.val = width t*i.val+(2*t+1)*q.val+r.val; omega),
      at_cell x y w hp b i q r.succ _ (by
      change (r.val+(2*t+1)*q.val)+width t*i.val+1 = width t*i.val+(2*t+1)*q.val+(r.val+1); omega)]
    have h := cell_edge (w i) (x i) (y i) (xor b (carry x y i.val),q) r
    rcases h with h | h
    · exact Or.inl (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩))
    · exact Or.inr (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩))
  · rw [finSumFinEquiv_apply_right,at_pad_source x y w hp b v]
    change (_,walk x y w (b,padding v)) ∈ _ ∨ (walk x y w (b,padding v),_) ∈ _
    rw [padded]
    let a := xor b (carry x y k)
    have h := mem_image_of_mem (fun z : Bool × Fin pad =>
      if z.2.val % 2 = 0 then (padFrom (k := k) (t := t) z.2 z.1,padTo (k := k) (t := t) z.2 z.1)
      else (padTo z.2 z.1,padFrom z.2 z.1)) (mem_univ (a,v))
    by_cases hv : v.val % 2 = 0
    · exact Or.inl (mem_union_right _ (by simpa [hv,a,padTo] using h))
    · exact Or.inr (mem_union_right _ (by simpa [hv,a,padTo] using h))

end SpanningPathWhole

namespace SpanningPathFrame
open Finset

abbrev Pos (len : ℕ) := Fin 2 × Fin (len+1)
abbrev Step (len : ℕ) := Fin 2 × Fin len
abbrev E (n : ℕ) := Fin n × Fin n
abbrev Node (n : ℕ) := Fin n ⊕ Fin n

def before {len : ℕ} (p : Step len) : Pos len := (p.1,p.2.castSucc)
def after {len : ℕ} (p : Step len) : Pos len := (p.1,p.2.succ)

def Adj {len : ℕ} (a b : Pos len) : Prop :=
  a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

theorem adj_comm {len : ℕ} {a b : Pos len} : Adj a b ↔ Adj b a := by
  unfold Adj
  grind

theorem adj_step {len : ℕ} (z : Step len) : Adj (before z) (after z) := ⟨rfl,Or.inl rfl⟩

def Joins {n : ℕ} (e : E n) (a b : Node n) : Prop :=
  (a = Sum.inl e.1 ∧ b = Sum.inr e.2) ∨ (a = Sum.inr e.2 ∧ b = Sum.inl e.1)

theorem joins_compare {n : ℕ} {e : E n} {a b c d : Node n}
    (h : Joins e a b) (h' : Joins e c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective {n len : ℕ} (f : Pos len ≃ Node n) (edge : Step len → E n)
    (he : ∀ p, Joins (edge p) (f (before p)) (f (after p))) : Function.Injective edge := by
  intro x y h
  have h' := he x
  rw [h] at h'
  rcases joins_compare h' (he y) with ⟨a,_⟩ | ⟨a,b⟩
  · have a := f.injective a
    exact Prod.ext (congrArg (fun t : Pos len => t.1) a) (Fin.ext (congrArg (fun t : Pos len => t.2.val) a))
  · have a := congrArg (fun t : Pos len => t.2.val) (f.injective a)
    have b := congrArg (fun t : Pos len => t.2.val) (f.injective b)
    change x.2.val = y.2.val + 1 at a
    change x.2.val + 1 = y.2.val at b
    omega

def Traverses {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n) : Prop :=
  ∀ z, ∃ e ∈ D, Joins e (f (before z)) (f (after z))

theorem all_edges {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) :
    ∀ e ∈ D, Adj (f.symm (Sum.inl e.1)) (f.symm (Sum.inr e.2)) := by
  classical
  choose edge hmem he using hf
  have subs : univ.image edge ⊆ D := by
    intro e he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact hmem z
  have cr : (univ.image edge).card = D.card := by
    rw [card_image_of_injective _ (step_injective f edge he), card_univ, hc]
    simp [Step, Fintype.card_prod]
  have eqD := eq_of_subset_of_card_le subs cr.ge
  intro e h
  obtain ⟨z,_,rfl⟩ := mem_image.1 (eqD ▸ h : e ∈ univ.image edge)
  rcases he z with ⟨a,b⟩ | ⟨a,b⟩
  · rw [← a, ← b, f.symm_apply_apply, f.symm_apply_apply]
    exact adj_step _
  · rw [← b, ← a, f.symm_apply_apply, f.symm_apply_apply]
    exact adj_comm.1 (adj_step _)

end SpanningPathFrame

namespace SpanningPathFrame
open Finset

abbrev Label {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) := {f : α ≃ β // ∀ i, f (a i) = b i}

noncomputable def labelCompl {ι α β : Type} (a : ι ↪ α) (b : ι ↪ β) :
    Label a b ≃ (↥((Set.range a)ᶜ : Set α) ≃ ↥((Set.range b)ᶜ : Set β)) := by
  classical
  let ea := Equiv.ofInjective a a.injective
  let eb := Equiv.ofInjective b b.injective
  let e := ea.symm.trans eb
  refine (Equiv.subtypeEquivRight (fun f => ?_)).trans (Equiv.Set.compl e)
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := x.property
    have ex : x = ea i := Subtype.ext hi.symm
    rw [ex]
    change f (a i) = b (ea.symm (ea i))
    rw [ea.symm_apply_apply, h]
  · intro h i
    have hi := h (ea i)
    change f (a i) = b (ea.symm (ea i)) at hi
    simpa using hi

theorem label_card {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : ι ↪ α) (b : ι ↪ β) (hab : Fintype.card α = Fintype.card β) :
    Nat.card (Label a b) = (Fintype.card α - Fintype.card ι).factorial := by
  classical
  let s := (Set.range a)ᶜ
  let t := (Set.range b)ᶜ
  have hs : Fintype.card s = Fintype.card α - Fintype.card ι := by
    exact (Fintype.card_compl_set (Set.range a)).trans (by rw [Fintype.card_range a])
  have ht : Fintype.card t = Fintype.card β - Fintype.card ι := by
    exact (Fintype.card_compl_set (Set.range b)).trans (by rw [Fintype.card_range b])
  let e := Fintype.equivOfCardEq (α := s) (β := t) (by rw [hs,ht,hab])
  rw [Nat.card_congr (labelCompl a b), Nat.card_eq_fintype_card,
    Fintype.card_equiv e, hs]

abbrev Row (m : ℕ) := Fin 2 × Fin (m+1)

def startRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,0), fun _ _ h => congrArg Prod.fst h⟩
def endRow (m : ℕ) : Fin 2 ↪ Row m := ⟨fun j => (j,Fin.last m), fun _ _ h => congrArg Prod.fst h⟩

def terminals {n : ℕ} (s l : Fin n) (h : s ≠ l) : Fin 2 ↪ Fin n :=
  ⟨fun j => if j = 0 then s else l, by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all⟩

abbrev Labels {m : ℕ} (s l t r : Fin (2*m+1+1)) (hsl : s ≠ l) (htr : t ≠ r) :=
  Bool × Label (startRow m) (terminals s l hsl) × Label (endRow m) (terminals t r htr)

def splitPos (m : ℕ) : Row m ⊕ Row m ≃ Pos (2*m+1) where
  toFun := Sum.elim (fun z => (z.1,⟨2*z.2.val,by have := z.2.isLt; omega⟩))
    (fun z => (z.1,⟨2*z.2.val+1,by have := z.2.isLt; omega⟩))
  invFun := fun p =>
    let z : Row m := (p.1,⟨p.2.val/2,by have := p.2.isLt; omega⟩)
    if p.2.val % 2 = 0 then Sum.inl z else Sum.inr z
  left_inv := by
    rintro (⟨j,q⟩ | ⟨j,q⟩) <;> simp
    apply Fin.ext
    simp
    omega
  right_inv := by
    rintro ⟨j,q⟩
    dsimp only
    split <;> simp only [Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,true_and] <;> apply Fin.ext <;> simp <;> omega

end SpanningPathFrame

namespace SpanningPathFrame
open Finset

abbrev Walk (m : ℕ) := Pos (2*m+1) ≃ Node (2*m+1+1)

def turn (b : Bool) : Equiv.Perm (Fin 2) := if b then Equiv.swap 0 1 else Equiv.refl _

@[simp] theorem turn_twice (b : Bool) (j : Fin 2) : turn b (turn b j) = j := by
  cases b <;> simp [turn]

def walk {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Walk m :=
  (splitPos m).symm.trans
    (w.2.1.1.sumCongr (((turn w.1).prodCongr (Equiv.refl _)).trans w.2.2.1))

@[simp] theorem walk_left {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (z : Row m) :
    walk w (splitPos m (.inl z)) = Sum.inl (w.2.1.1 z) := by simp [walk]
@[simp] theorem walk_right {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) (q : Fin (m+1)) :
    walk w (splitPos m (.inr (j,q))) = Sum.inr (w.2.2.1 (turn w.1 j,q)) := by simp [walk]
theorem walk_start {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) :
    walk w (j,0) = Sum.inl (terminals s l hsl j) := by
  change walk w (splitPos m (.inl (startRow m j))) = _
  rw [walk_left,w.2.1.2]
theorem walk_end {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) (j : Fin 2) :
    walk w (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn w.1 j)) := by
  change walk w (splitPos m (.inr (j,Fin.last m))) = _
  rw [walk_right]
  exact congrArg Sum.inr (w.2.2.2 _)

def Sides {m : ℕ} (f : Walk m) : Prop :=
  ∀ p, (f p).isLeft = decide (p.2.val % 2 = 0)

theorem walk_sides {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Sides (walk w) := by
  intro p
  obtain ⟨z,rfl⟩ := (splitPos m).surjective p
  rcases z with z | ⟨j,q⟩
  · rw [walk_left]
    change true = decide (2*z.2.val % 2 = 0)
    simp
  · rw [walk_right]
    change false = decide ((2*q.val+1) % 2 = 0)
    simp

def value {n : ℕ} : Node n → Fin n := Sum.elim id id
def stepEdge {n len : ℕ} (f : Pos len ≃ Node n) (z : Step len) : E n :=
  let a := f (before z)
  let b := f (after z)
  if a.isLeft then (value a,value b) else (value b,value a)

theorem step_joins {m : ℕ} (f : Walk m) (hf : Sides f) (z : Step (2*m+1)) :
    Joins (stepEdge f z) (f (before z)) (f (after z)) := by
  have ha := hf (before z)
  have hb := hf (after z)
  change _ = decide (z.2.val % 2 = 0) at ha
  change _ = decide ((z.2.val + 1) % 2 = 0) at hb
  generalize hx : f (before z) = x at ha ⊢
  generalize hy : f (after z) = y at hb ⊢
  cases x <;> cases y <;> simp [stepEdge,hx,hy,Joins,value] at * <;> omega

def graph {n len : ℕ} (f : Pos len ≃ Node n) := univ.image (stepEdge f)

theorem graph_spec {m : ℕ} (f : Walk m) (hf : Sides f) :
    (graph f).card = 2*(2*m+1) ∧ Traverses (graph f) f := by
  constructor
  · rw [graph, card_image_of_injective _ (step_injective f _ (step_joins f hf))]
    simp [Step,Fintype.card_prod]
  · intro z
    exact ⟨stepEdge f z, mem_image_of_mem _ (mem_univ z), step_joins f hf z⟩

theorem graph_eq {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n)
    (hf : Traverses D f) (hc : D.card = 2*len) : graph f = D := by
  choose e hem hj using hf
  have ident z : stepEdge f z = e z := by
    rcases hj z with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [stepEdge,a,b,value]
  have sub : graph f ⊆ D := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rw [ident]
    exact hem z
  apply eq_of_subset_of_card_le sub
  have hi : Function.Injective (stepEdge f) := by
    simpa only [funext ident] using step_injective f e hj
  rw [graph,card_image_of_injective _ hi,hc]
  simp [Step,Fintype.card_prod]

end SpanningPathFrame

namespace SpanningPathFrame
open Finset

def PairPaths {m : ℕ} (s l t r : Fin (2*m+1+1)) (D : Finset (E (2*m+1+1))) : Prop :=
  D.card = 2*(2*m+1) ∧ ∃ f : Walk m,
    f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
    ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
     (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
    Traverses D f

theorem graph_pair {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : PairPaths s l t r (graph (walk w)) := by
  obtain ⟨hc,hf⟩ := graph_spec (walk w) (walk_sides w)
  refine ⟨hc,walk w,walk_start w 0,walk_start w 1,?_,hf⟩
  have h0 := walk_end w 0
  have h1 := walk_end w 1
  cases hh : w.1 <;> simp [hh,turn,terminals] at h0 h1 <;> tauto

end SpanningPathFrame

namespace SpanningPathFrame
open Finset

def Good {n : ℕ} (s t : Fin n) (D : Finset (E n)) : Prop :=
  ∃ (c p : Fin 3) (left right : Fin n → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

private theorem alternate : ∀ c p a b : Fin 3, c ≠ p → a ≠ c → b ≠ c → a ≠ b →
    (b = p ↔ a ≠ p) := by decide

theorem good_walk {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r}
    (w : Labels s l t r hsl htr) : Good s t (graph (walk w)) ↔ w.1 = true := by
  let f := walk w
  let D := graph f
  have hs : f (0,0) = Sum.inl s := walk_start w 0
  obtain ⟨hc,hf⟩ := graph_spec f (walk_sides w)
  constructor
  · rintro ⟨c,p,L,R,cp,hL,hR,hn,he⟩
    by_contra hh
    have h : w.1 = false := by cases e : w.1 <;> simp_all
    have ht : f (0,Fin.last (2*m+1)) = Sum.inr t := by
      rw [show f = walk w from rfl,walk_end,h]
      rfl
    let C : Node (2*m+1+1) → Fin 3 := Sum.elim L R
    have nc (x : Node (2*m+1+1)) : C x ≠ c := by
      cases x with
      | inl i => exact (hn i).1
      | inr i => exact (hn i).2
    have alt (z : Step (2*m+1)) :
        C (f (after z)) = p ↔ C (f (before z)) ≠ p := by
      apply alternate c p _ _ cp (nc _) (nc _)
      obtain ⟨e,hem,⟨a,b⟩ | ⟨a,b⟩⟩ := hf z
      · rw [a,b]
        exact he e hem
      · rw [a,b]
        exact (he e hem).symm
    have prop : ∀ q (hq : q ≤ 2*m+1), (C (f (0,⟨q,by omega⟩)) = p ↔ q % 2 = 1) := by
      intro q
      induction q with
      | zero => intro _; rw [show (⟨0,_⟩ : Fin (2*m+1+1)) = 0 from rfl,hs]; simpa [C] using hL
      | succ q ih =>
        intro hq
        let z : Step (2*m+1) := (0,⟨q,by omega⟩)
        have hprev : C (f (before z)) = p ↔ q % 2 = 1 := ih (by omega)
        change C (f (after z)) = p ↔ (q+1) % 2 = 1
        rw [alt,ne_eq,hprev]
        omega
    have contradiction := (prop (2*m+1) le_rfl).2 (by omega)
    change C (f (0,Fin.last (2*m+1))) = p at contradiction
    rw [ht] at contradiction
    exact hR contradiction
  · intro hh
    have ht : f (1,Fin.last (2*m+1)) = Sum.inr t := by
      rw [show f = walk w from rfl,walk_end,hh]
      rfl
    let L := fun i => if (f.symm (Sum.inl i)).1 = 0 then (0 : Fin 3) else 1
    let R := fun i => if (f.symm (Sum.inr i)).1 = 0 then (1 : Fin 3) else 0
    refine ⟨2,1,L,R,by decide,?_,?_,?_,?_⟩
    · simp [L,← hs]
    · simp [R,← ht]
    · intro i
      dsimp only [L,R]
      split <;> split <;> decide
    · intro e he
      have h := (all_edges D f hc hf e he).1
      simp only [L,R,h]
      split <;> decide

end SpanningPathFrame

namespace SpanningPathWhole
open Finset SpanningPathGadget SpanningPathBlock SpanningPathFrame
open Classical

abbrev LeftSite (k t pad : ℕ) := {v : Site k t pad // siteLeft v = true}
abbrev RightSite (k t pad : ℕ) := {v : Site k t pad // siteLeft v = false}

theorem local_card {t : ℕ} (w : Word t) : (localEdges w).card ≤ 2*width t := by
  have p (i : Fin (t+1)) : (matchLayer w i).card ≤ 48 := calc
    _ ≤ (univ : Finset Slot).card := card_image_le
    _ = _ := by decide
  have q (i : Fin t) : (connectorLayer i).card ≤ 48 := calc
    _ ≤ (univ : Finset Slot).card := card_image_le
    _ = _ := by decide
  have h1 := (card_biUnion_le (s := univ) (t := matchLayer w)).trans
    (sum_le_sum fun i _ => p i)
  have h2 := (card_biUnion_le (s := univ) (t := connectorLayer (t := t))).trans
    (sum_le_sum fun i _ => q i)
  have hu := card_union_le (univ.biUnion (matchLayer w)) (univ.biUnion (connectorLayer (t := t)))
  change _ ≤ 2*(24*(2*t+1))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  change (univ.biUnion (matchLayer w) ∪ univ.biUnion (connectorLayer (t := t))).card ≤ _
  change (univ.biUnion (matchLayer w)).card ≤ (t+1)*48 at h1
  change (univ.biUnion (connectorLayer (t := t))).card ≤ t*48 at h2
  omega

theorem raw_card {k t pad : ℕ} (w : Fin k → Word t) : (rawEdges k t pad w).card ≤ 2*Length k t pad := by
  let blocks (i : Fin k) := (localEdges (w i)).image (imageArc (mount (pad := pad) i))
  let tails (z : Bool × Fin pad) := if z.2.val % 2 = 0 then
    (padFrom (k := k) (t := t) z.2 z.1,padTo (k := k) (t := t) z.2 z.1) else
    (padTo z.2 z.1,padFrom z.2 z.1)
  have blk (i : Fin k) : (blocks i).card ≤ 2*width t := card_image_le.trans (local_card (w i))
  have h := (card_biUnion_le (s := univ) (t := blocks)).trans (sum_le_sum fun i _ => blk i)
  have ht : (univ.image tails).card ≤ (univ : Finset (Bool × Fin pad)).card := card_image_le
  have hu := card_union_le (univ.biUnion blocks) (univ.image tails)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ht
  change (univ.biUnion blocks ∪ univ.image tails).card ≤ 2*(k*width t+pad)
  nlinarith

theorem pad_sides {k t pad : ℕ} (q : Fin pad) (b : Bool) :
    (siteLeft (padFrom (k := k) (t := t) q b) = decide (q.val % 2 = 0)) ∧
    (siteLeft (padTo (k := k) (t := t) q b) = decide (q.val % 2 = 1)) := by
  refine ⟨?_,rfl⟩
  unfold padFrom
  split
  · rename_i h; simp [padStart,boundary_left,h]
  · change decide ((q.val-1) % 2=1) = decide (q.val % 2=0)
    rw [decide_eq_decide]
    omega

theorem raw_sides {k t pad : ℕ} (w : Fin k → Word t) {e : Site k t pad × Site k t pad}
    (he : e ∈ rawEdges k t pad w) : siteLeft e.1 = true ∧ siteLeft e.2 = false := by
  rcases mem_union.mp he with hc | ht
  · obtain ⟨i,_,hm⟩ := mem_biUnion.mp hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    simpa only [imageArc,side_mount] using edges_sides _ hz
  · obtain ⟨⟨b,q⟩,_,rfl⟩ := mem_image.mp ht
    have hp := pad_sides (k := k) (t := t) q b
    by_cases h : q.val % 2 = 0
    · simp [h,hp]
    · have h' : q.val % 2 = 1 := by omega
      simp [h',hp]

theorem sides_at {k t pad : ℕ} (x y : Fin k → Bool) (w : Fin k → Word t)
    (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i)) (b : Bool) (p : Fin (Length k t pad+1)) :
    siteLeft (walk x y w (b,p)) = decide (p.val % 2=0) := by
  refine Fin.induction ?_ (fun i ih => ?_) p
  · rw [start]; rfl
  · rcases traces x y w hp b i with h | h
    · obtain ⟨a,c⟩ := raw_sides w h
      change siteLeft (walk x y w (b,i.castSucc)) = true at a
      change siteLeft (walk x y w (b,i.succ)) = false at c
      rw [a] at ih
      rw [c]
      have he : i.val % 2 = 0 := of_decide_eq_true ih.symm
      exact (decide_eq_false (by change ¬((i.val+1) % 2=0); omega)).symm
    · obtain ⟨a,c⟩ := raw_sides w h
      change siteLeft (walk x y w (b,i.castSucc)) = false at c
      change siteLeft (walk x y w (b,i.succ)) = true at a
      rw [c] at ih
      rw [a]
      have he : i.val % 2 ≠ 0 := of_decide_eq_false ih.symm
      exact (decide_eq_true (by change (i.val+1) % 2=0; omega)).symm

def sideEquiv {k t pad : ℕ} : Site k t pad ≃ LeftSite k t pad ⊕ RightSite k t pad where
  toFun v := if h : siteLeft v = true then .inl ⟨v,h⟩ else .inr ⟨v,Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp only; split <;> rfl
  right_inv := by
    rintro (⟨v,h⟩ | ⟨v,h⟩) <;> simp [h]

def newLabels {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n) :
    Site k t pad ≃ SpanningPathFrame.Node n := sideEquiv.trans (L.sumCongr R)

theorem relabel_left {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (v : Site k t pad) (h : siteLeft v = true) : newLabels L R v = Sum.inl (L ⟨v,h⟩) := by
  simp [newLabels,sideEquiv,h]
theorem relabel_right {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (v : Site k t pad) (h : siteLeft v = false) : newLabels L R v = Sum.inr (R ⟨v,h⟩) := by
  simp [newLabels,sideEquiv,h]

end SpanningPathWhole

namespace SpanningPathWhole
open Finset SpanningPathBlock SpanningPathGadget SpanningPathFrame

def firstPin (k t h : ℕ) : Fin 2 ↪ LeftSite k t (2*h+1) :=
  ⟨fun j => ⟨.inl (finTwoEquiv j),rfl⟩, fun _ _ e =>
    finTwoEquiv.injective (Sum.inl.inj (congrArg Subtype.val e))⟩

def lastPin (k t h : ℕ) : Fin 2 ↪ RightSite k t (2*h+1) :=
  ⟨fun j => ⟨.inr (.inr (finTwoEquiv j,Fin.last (2*h))),by simp [siteLeft]⟩, by
    intro i j e
    have eq := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val e))
    exact finTwoEquiv.injective (congrArg Prod.fst eq)⟩

def reindex {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1) :
    Pos (2*m+1) ≃ Bool × Fin (Length k t (2*h+1)+1) :=
  finTwoEquiv.prodCongr (finCongr (by omega))

noncomputable def shape {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) : Pos (2*m+1) ≃ Site k t (2*h+1) :=
  (reindex hlen).trans (walk x y w)

theorem shape_sides {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))
    (p : Pos (2*m+1)) : siteLeft (shape hlen x y w p) = decide (p.2.val % 2=0) :=
  sides_at x y w hp _ _

theorem shape_start {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (j : Fin 2) :
    shape hlen x y w (j,0) = (firstPin k t h j).1  := by
  change walk (pad := 2*h+1) x y w (finTwoEquiv j,0) = .inl (finTwoEquiv j)
  exact start x y w _

theorem xor_turn : ∀ j b, xor (finTwoEquiv j) b = finTwoEquiv (turn b j) := by decide

theorem shape_end {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
    (x y : Fin k → Bool) (w : Fin k → Word t) (j : Fin 2) :
    shape hlen x y w (j,Fin.last (2*m+1)) = (lastPin k t h (turn (carry x y k) j)).1 := by
  let p : Fin (Length k t (2*h+1)+1) := (finCongr (by omega : 2*m+1+1 = Length k t (2*h+1)+1)) (Fin.last (2*m+1))
  have e : p = padding (Fin.last (2*h)) := by
    apply Fin.ext
    change 2*m+1 = k*width t+2*h+1
    change k*width t+(2*h+1) = 2*m+1 at hlen
    omega
  change walk x y w (finTwoEquiv j,p) = _
  rw [e,padded,xor_turn]
  rfl

variable {k t h m : ℕ} (f : Pos (2*m+1) ≃ Site k t (2*h+1))
variable (hf : ∀ p, siteLeft (f p) = decide (p.2.val % 2=0))

def leftTraceFun (z : Row m) : LeftSite k t (2*h+1) :=
  ⟨f (splitPos m (.inl z)),by rw [hf]; change decide ((2*z.2.val) % 2=0)=true; simp⟩
def rightTraceFun (z : Row m) : RightSite k t (2*h+1) :=
  ⟨f (splitPos m (.inr z)),by rw [hf]; change decide ((2*z.2.val+1) % 2=0)=false; simp⟩

noncomputable def leftTrace : Row m ≃ LeftSite k t (2*h+1) := Equiv.ofBijective (leftTraceFun f hf) (by
  constructor
  · intro a b e
    exact Sum.inl.inj ((splitPos m).injective (f.injective (congrArg Subtype.val e)))
  · rintro ⟨v,hv⟩
    obtain ⟨p,rfl⟩ := f.surjective v
    obtain ⟨z,rfl⟩ := (splitPos m).surjective p
    rcases z with a | a
    · exact ⟨a,rfl⟩
    · have ha := (rightTraceFun f hf a).2
      exact False.elim (Bool.noConfusion (hv.symm.trans ha)))

noncomputable def rightTrace : Row m ≃ RightSite k t (2*h+1) := Equiv.ofBijective (rightTraceFun f hf) (by
  constructor
  · intro a b e
    exact Sum.inr.inj ((splitPos m).injective (f.injective (congrArg Subtype.val e)))
  · rintro ⟨v,hv⟩
    obtain ⟨p,rfl⟩ := f.surjective v
    obtain ⟨z,rfl⟩ := (splitPos m).surjective p
    rcases z with a | a
    · have ha := (leftTraceFun f hf a).2
      exact False.elim (Bool.noConfusion (ha.symm.trans hv))
    · exact ⟨a,rfl⟩)

include f hf in
theorem site_sizes :
    Nat.card (LeftSite k t (2*h+1)) = 2*m+1+1 ∧ Nat.card (RightSite k t (2*h+1)) = 2*m+1+1 := by
  have r : Nat.card (Row m) = 2*m+1+1 := by simp [Row]; omega
  exact ⟨(Nat.card_congr (leftTrace f hf)).symm.trans r,(Nat.card_congr (rightTrace f hf)).symm.trans r⟩

end SpanningPathWhole

namespace SpanningPathWhole
open Finset SpanningPathFrame SpanningPathBlock SpanningPathGadget
open Classical

def nameArc {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (e : Site k t pad × Site k t pad) : E n :=
  (value (newLabels L R e.1),value (newLabels L R e.2))

noncomputable def namedEdges {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n)
    (R : RightSite k t pad ≃ Fin n) (w : Fin k → Word t) : Finset (E n) :=
  (rawEdges k t pad w).image (nameArc L R)

theorem named_join {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (w : Fin k → Word t) (a b : Site k t pad) (e : (a,b) ∈ rawEdges k t pad w) :
    Joins (nameArc L R (a,b)) (newLabels L R a) (newLabels L R b) := by
  obtain ⟨ha,hb⟩ := raw_sides w e
  have la := relabel_left L R a ha
  have rb := relabel_right L R b hb
  exact Or.inl (by simp [nameArc,la,rb,value])

variable {k t h m : ℕ} (hlen : Length k t (2*h+1) = 2*m+1)
variable (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))
variable (L : LeftSite k t (2*h+1) ≃ Fin (2*m+1+1)) (R : RightSite k t (2*h+1) ≃ Fin (2*m+1+1))

include hp in
theorem named_traversal :
    Traverses (namedEdges L R w) ((shape hlen x y w).trans (newLabels L R)) := by
  intro z
  let i : Fin (Length k t (2*h+1)) := (finCongr hlen.symm) z.2
  let b := finTwoEquiv z.1
  let p := walk x y w (b,i.castSucc)
  let q := walk x y w (b,i.succ)
  change ∃ e ∈ namedEdges L R w, Joins e (newLabels L R p) (newLabels L R q)
  rcases traces x y w hp b i with he | he
  · exact ⟨_,mem_image_of_mem (nameArc L R) he,named_join L R w p q he⟩
  · obtain ⟨a,b⟩ | ⟨a,b⟩ := named_join L R w q p he
    · exact ⟨_,mem_image_of_mem (nameArc L R) he,Or.inr ⟨b,a⟩⟩
    · exact ⟨_,mem_image_of_mem (nameArc L R) he,Or.inl ⟨b,a⟩⟩

include hp in
theorem named_graph :
    namedEdges L R w = graph ((shape hlen x y w).trans (newLabels L R)) := by
  let f := (shape hlen x y w).trans (newLabels L R)
  let D := namedEdges L R w
  have tr : Traverses D f := named_traversal hlen x y w hp L R
  choose e hem hj using tr
  have hi := step_injective f e hj
  have sub : univ.image e ⊆ D := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact hem z
  have lo := card_le_card sub
  rw [card_image_of_injective _ hi,card_univ] at lo
  have upper : D.card ≤ 2*(2*m+1) := card_image_le.trans ((raw_card w).trans (by rw [hlen]))
  exact (graph_eq D f (named_traversal hlen x y w hp L R) (le_antisymm upper (by simpa [Step,Fintype.card_prod] using lo))).symm

theorem named_label_walk {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
    (f : Pos (2*m+1) ≃ Site k t (2*h+1)) (hf : ∀ p, siteLeft (f p) = decide (p.2.val % 2=0))
    (z : Labels s l u r hs ht)
    (hL : ∀ a, z.2.1.1 a = L (leftTrace f hf a))
    (hR : ∀ j q, z.2.2.1 (turn z.1 j,q) = R (rightTrace f hf (j,q))) :
    f.trans (newLabels L R) = SpanningPathFrame.walk z := by
  apply Equiv.ext
  intro p
  obtain ⟨v,rfl⟩ := (splitPos m).surjective p
  rcases v with a | ⟨j,q⟩
  · rw [walk_left,hL]
    exact relabel_left L R _ (leftTraceFun f hf a).2
  · rw [walk_right,hR]
    exact relabel_right L R _ (rightTraceFun f hf (j,q)).2

end SpanningPathWhole

namespace LabelTransport

open SpanningPathFrame

def relabel {Index OldIndex Site OldSite V : Type}
    (a : OldIndex ↪ OldSite) (b : OldIndex ↪ V)
    (a' : Index ↪ Site) (b' : Index ↪ V)
    (τ : Site ≃ OldSite) (θ : Index ≃ OldIndex)
    (on_input : ∀ i, τ (a' i) = a (θ i))
    (on_output : ∀ i, b' i = b (θ i)) :
    Label a b ≃ Label a' b' where
  toFun f := ⟨τ.trans f.val, fun i => by
    change f.val (τ (a' i)) = b' i
    rw [on_input, on_output]
    exact f.property _⟩
  invFun f := ⟨τ.symm.trans f.val, fun i => by
    change f.val (τ.symm (a i)) = b i
    have hleft : τ.symm (a i) = a' (θ.symm i) := by
      apply τ.injective
      simp [on_input]
    have hright : b' (θ.symm i) = b i := by simp [on_output]
    rw [hleft, ← hright]
    exact f.property _⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp

end LabelTransport

namespace SpanningPathWhole
open SpanningPathFrame SpanningPathBlock SpanningPathGadget
open Classical

abbrev RawLabels (k t h : ℕ) {n : ℕ} (s l u r : Fin n) (hs : s ≠ l) (ht : u ≠ r) :=
  Bool × Label (firstPin k t h) (terminals s l hs) × Label (lastPin k t h) (terminals u r ht)

noncomputable def endSwap (k t h : ℕ) (b : Bool) : Equiv.Perm (RightSite k t (2*h+1)) :=
  if b then Equiv.swap (lastPin k t h 0) (lastPin k t h 1) else Equiv.refl _

theorem swap_pin (k t h : ℕ) (b : Bool) (j : Fin 2) :
    endSwap k t h b (lastPin k t h j) = lastPin k t h (turn b j) := by
  cases b <;> fin_cases j <;> simp [endSwap,turn]

theorem turn_cancel : ∀ (p c : Bool) (j : Fin 2), turn p (turn c (turn (xor p c) j)) = j := by decide

def flagged {A A' B B' : Type} (p : Equiv.Perm Bool) (q : A ≃ A') (r : Bool → B ≃ B') :
    Bool × A × B ≃ Bool × A' × B' where
  toFun z := (p z.1,q z.2.1,r z.1 z.2.2)
  invFun z := (p.symm z.1,q.symm z.2.1,(r (p.symm z.1)).symm z.2.2)
  left_inv := by rintro ⟨b,a,z⟩; simp
  right_inv := by rintro ⟨b,a,z⟩; simp

variable {k t h m : ℕ} {s l u r : Fin (2*m+1+1)} (hs : s ≠ l) (ht : u ≠ r)
variable (hlen : Length k t (2*h+1) = 2*m+1) (x y : Fin k → Bool) (w : Fin k → Word t)
variable (hp : ∀ i, phaseAt (w i) (t+1) = controls (x i) (y i))

noncomputable def leftLabels :
    Label (firstPin k t h) (terminals s l hs) ≃ Label (startRow m) (terminals s l hs) :=
  LabelTransport.relabel _ _ _ _ (leftTrace _ (shape_sides hlen x y w hp)) (Equiv.refl _) (fun j =>
    Subtype.ext (shape_start hlen x y w j)) (fun _ => rfl)

noncomputable def rightTransport (b : Bool) :
    Row m ≃ RightSite k t (2*h+1) :=
  (((turn (xor b (carry x y k))).prodCongr (Equiv.refl _)).trans
    (rightTrace _ (shape_sides hlen x y w hp))).trans (endSwap k t h b)

theorem right_pins (b : Bool) (j : Fin 2) :
    rightTransport hlen x y w hp b (endRow m j) = lastPin k t h j := by
  have hj : rightTrace _ (shape_sides hlen x y w hp)
      (turn (xor b (carry x y k)) j,Fin.last m) =
      lastPin k t h (turn (carry x y k) (turn (xor b (carry x y k)) j)) :=
    Subtype.ext (shape_end hlen x y w _)
  change endSwap k t h b (rightTrace _ (shape_sides hlen x y w hp) (turn (xor b (carry x y k)) j,Fin.last m)) = _
  rw [hj,swap_pin,turn_cancel]

noncomputable def rightLabels (b : Bool) :
    Label (lastPin k t h) (terminals u r ht) ≃ Label (endRow m) (terminals u r ht) :=
  LabelTransport.relabel _ _ _ _ (rightTransport hlen x y w hp b) (Equiv.refl _)
    (right_pins hlen x y w hp b) (fun _ => rfl)

noncomputable def frameLabels : RawLabels k t h s l u r hs ht ≃ Labels s l u r hs ht :=
  flagged (swapRail (carry x y k)) (leftLabels hs hlen x y w hp)
    (rightLabels ht hlen x y w hp)

noncomputable def realized (a : RawLabels k t h s l u r hs ht) :=
  namedEdges a.2.1.1 ((endSwap k t h a.1).trans a.2.2.1) w

theorem frame_realized (a : RawLabels k t h s l u r hs ht) :
    realized hs ht w a = graph (SpanningPathFrame.walk (frameLabels hs ht hlen x y w hp a)) := by
  rw [realized,named_graph hlen x y w hp]
  apply congrArg graph
  apply named_label_walk _ _ _ (shape_sides hlen x y w hp)
  · intro z; rfl
  · intro j q
    change a.2.2.1 (endSwap k t h a.1 (rightTrace _ (shape_sides hlen x y w hp) (turn (xor a.1 (carry x y k))
      (turn (xor a.1 (carry x y k)) j),q))) = _
    rw [turn_twice]
    rfl

include hlen hp in
theorem fixed_good (a : RawLabels k t h s l u r hs ht) :
    Good s u (realized hs ht w a) ↔ xor a.1 (carry x y k) = true := by
  rw [frame_realized hs ht hlen x y w hp]
  exact good_walk _

end SpanningPathWhole

namespace SpanningPathWhole

open SpanningPathBlock SpanningPathGadget

abbrev QueryIndex (k t : ℕ) := Fin k × Fin 3 × Fin (t+1)

def pivotLeft {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) : Site k t pad :=
  mount i (leftAt j (port g b))

def pivotRight {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) : Site k t pad :=
  mount i (rightAt j (port g b))

theorem pivot_port_inj : Function.Injective (fun z : Fin 3 × Bool => port z.1 z.2) := by decide +kernel

private theorem port_label_inj {g h : Fin 3} {b c : Bool}
    (e : 4*g.val+b.toNat = 4*h.val+c.toNat) : g = h ∧ b = c := by
  cases b <;> cases c <;> simp at e
  all_goals first | exact ⟨Fin.ext (by omega), rfl⟩ | omega

private theorem left_base {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool)
    (hj : j.val = 0) : pivotLeft (pad := pad) i g j b =
      .inr (.inl (i, .inl ⟨4*g.val+b.toNat, by
        have hg := g.isLt; cases b <;> simp <;> omega⟩)) := by
  have hv : 4*g.val+b.toNat < 48 := by have hg := g.isLt; cases b <;> simp <;> omega
  simp [pivotLeft, leftAt, hj, read_ports, mount, hv]

private theorem right_base {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool)
    (hj : j.val = t) : pivotRight (pad := pad) i g j b =
      .inr (.inl (i, .inl ⟨4*g.val+2+b.toNat, by
        have hg := g.isLt; cases b <;> simp <;> omega⟩)) := by
  have hv : 4*g.val+2+b.toNat < 48 := by have hg := g.isLt; cases b <;> simp <;> omega
  simp [pivotRight, rightAt, hj, read_ports, mount, hv]

def interior {k t pad : ℕ} : Site k t pad → Option (Fin k × Fin (2*t) × Slot)
  | .inr (.inl (i, .inr (j,z))) => some (i,j,z)
  | _ => none

theorem interior_boundary {k t pad : ℕ} (i : Fin (k+1)) (b : Bool) :
    interior (boundary (t := t) (pad := pad) i b) = none := by
  by_cases h : i.val = 0 <;> simp [boundary, h, exitSite, interior]

theorem interior_left_base {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val = 0) : interior (mount (pad := pad) i (leftAt j z)) = none := by
  by_cases h : (edge false false z).1 < 48
  · simp [leftAt, hj, mount, h, interior]
  · simp [leftAt, hj, mount, h, interior_boundary]

theorem interior_right_base {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val = t) : interior (mount (pad := pad) i (rightAt j z)) = none := by
  by_cases h : (edge false false z).2 < 48
  · simp [rightAt, hj, mount, h, interior]
  · simp [rightAt, hj, mount, h, interior_boundary]

theorem interior_left {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val ≠ 0) : interior (mount (pad := pad) i (leftAt j z)) =
      some (i, ⟨2*j.val-1, by have := j.isLt; omega⟩, z) := by
  simp [leftAt, hj, mount, interior]

theorem interior_right {k t pad : ℕ} (i : Fin k) (j : Fin (t+1)) (z : Slot)
    (hj : j.val ≠ t) : interior (mount (pad := pad) i (rightAt j z)) =
      some (i, ⟨2*j.val, by have := j.isLt; omega⟩, z) := by
  simp [rightAt, hj, mount, interior]

theorem left_recover {k t pad : ℕ} {i i' : Fin k} {j j' : Fin (t+1)} {z z' : Slot}
    (hj' : j'.val ≠ 0) (he : mount (pad := pad) i (leftAt j z) = mount i' (leftAt j' z')) :
    i = i' ∧ j = j' ∧ z = z' := by
  have h := congrArg interior he
  rw [interior_left _ _ _ hj'] at h
  by_cases hj : j.val = 0
  · rw [interior_left_base _ _ _ hj] at h
    cases h
  · rw [interior_left _ _ _ hj] at h
    have hh := Option.some.inj h
    refine ⟨congrArg Prod.fst hh, Fin.ext ?_, congrArg (fun z => z.2.2) hh⟩
    have hd := congrArg (fun z => z.2.1.val) hh
    dsimp at hd
    omega

theorem right_recover {k t pad : ℕ} {i i' : Fin k} {j j' : Fin (t+1)} {z z' : Slot}
    (hj' : j'.val ≠ t) (he : mount (pad := pad) i (rightAt j z) = mount i' (rightAt j' z')) :
    i = i' ∧ j = j' ∧ z = z' := by
  have h := congrArg interior he
  rw [interior_right _ _ _ hj'] at h
  by_cases hj : j.val = t
  · rw [interior_right_base _ _ _ hj] at h
    cases h
  · rw [interior_right _ _ _ hj] at h
    have hh := Option.some.inj h
    refine ⟨congrArg Prod.fst hh, Fin.ext ?_, congrArg (fun z => z.2.2) hh⟩
    have hd := congrArg (fun z => z.2.1.val) hh
    dsimp at hd
    omega

theorem pivotLeft_inj {k t pad : ℕ} : Function.Injective
    (fun z : QueryIndex k t × Bool => pivotLeft (pad := pad) z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  rintro ⟨⟨i,g,j⟩,b⟩ ⟨⟨i',g',j'⟩,b'⟩ h
  change pivotLeft i g j b = pivotLeft i' g' j' b' at h
  have finish (e₁ : i = i') (e₂ : j = j') (e₃ : g = g') (e₄ : b = b') :
      ((i,g,j),b) = ((i',g',j'),b') := by rw [e₁,e₂,e₃,e₄]
  by_cases hj' : j'.val = 0
  · by_cases hj : j.val = 0
    · rw [left_base _ _ _ _ hj, left_base _ _ _ _ hj'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have he := port_label_inj (congrArg Fin.val h.2)
      exact finish h.1 (Fin.ext (hj.trans hj'.symm)) he.1 he.2
    · obtain ⟨_,he,_⟩ := left_recover hj h.symm
      exact False.elim (hj (he ▸ hj'))
  · obtain ⟨hi,hj,hz⟩ := left_recover hj' h
    have he : (g,b) = (g',b') := pivot_port_inj hz
    exact finish hi hj (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem pivotRight_inj {k t pad : ℕ} : Function.Injective
    (fun z : QueryIndex k t × Bool => pivotRight (pad := pad) z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  rintro ⟨⟨i,g,j⟩,b⟩ ⟨⟨i',g',j'⟩,b'⟩ h
  change pivotRight i g j b = pivotRight i' g' j' b' at h
  have finish (e₁ : i = i') (e₂ : j = j') (e₃ : g = g') (e₄ : b = b') :
      ((i,g,j),b) = ((i',g',j'),b') := by rw [e₁,e₂,e₃,e₄]
  by_cases hj' : j'.val = t
  · by_cases hj : j.val = t
    · rw [right_base _ _ _ _ hj, right_base _ _ _ _ hj'] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have he := congrArg Fin.val h.2
      have hn : 4*g.val+b.toNat = 4*g'.val+b'.toNat := by dsimp at he; omega
      obtain ⟨hg,hb⟩ := port_label_inj hn
      exact finish h.1 (Fin.ext (hj.trans hj'.symm)) hg hb
    · obtain ⟨_,he,_⟩ := right_recover hj h.symm
      exact False.elim (hj (he ▸ hj'))
  · obtain ⟨hi,hj,hz⟩ := right_recover hj' h
    have he : (g,b) = (g',b') := pivot_port_inj hz
    exact finish hi hj (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem left_ne_padding {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool)
    (q : Fin pad) : pivotLeft i g j a ≠ .inr (.inr (b,q)) := by
  by_cases hj : j.val = 0
  · rw [left_base _ _ _ _ hj]; simp
  · simp [pivotLeft, leftAt, hj, mount]

theorem right_ne_padding {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool)
    (q : Fin pad) : pivotRight i g j a ≠ .inr (.inr (b,q)) := by
  by_cases hj : j.val = t
  · rw [right_base _ _ _ _ hj]; simp
  · simp [pivotRight, rightAt, hj, mount]

theorem pivot_left_side {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) :
    siteLeft (pivotLeft (pad := pad) i g j b) = true := by
  rw [pivotLeft, side_mount]
  exact (layer_sides j (port g b) (port g b)).1

theorem pivot_right_side {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (b : Bool) :
    siteLeft (pivotRight (pad := pad) i g j b) = false := by
  rw [pivotRight, side_mount]
  exact (layer_sides j (port g b) (port g b)).2

end SpanningPathWhole

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathGadget SpanningPathShares
open Classical

abbrev WholeArc (k t pad : ℕ) := Site k t pad × Site k t pad

def pivotArc {k t pad : ℕ} (i : Fin k) (g : Fin 3) (j : Fin (t+1)) (a b : Bool) : WholeArc k t pad :=
  (pivotLeft i g j a, pivotRight i g j b)

def matchArc {k t pad : ℕ} (w : Fin k → Word t) (i : Fin k) (j : Fin (t+1)) (z : Slot) :
    WholeArc k t pad :=
  (mount i (leftAt j z), mount i (rightAt j (phase (shareAt (w i) j) z)))

def connectorArc {k t pad : ℕ} (i : Fin k) (j : Fin t) (z : Slot) : WholeArc k t pad :=
  (mount i (leftAt j.succ z), mount i (rightAt j.castSucc z))

def extraArc {k t pad : ℕ} (z : Bool × Fin pad) : WholeArc k t pad :=
  if z.2.val % 2 = 0 then (padFrom z.2 z.1, padTo z.2 z.1) else (padTo z.2 z.1, padFrom z.2 z.1)

def pivotSlot {k t : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (i : Fin k) (j : Fin (t+1)) (z : Slot) : Prop :=
  i ∈ J ∧ ∃ g b, j = piv i g ∧ z = port g b

noncomputable def fixedRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base : Fin k → Word t) : Finset (WholeArc k t pad) := by
  classical
  exact (univ.biUnion fun i => ((univ : Finset (Fin (t+1) × Slot)).filter
    (fun z => ¬pivotSlot J piv i z.1 z.2)).image (fun z => matchArc base i z.1 z.2)) ∪
      (univ.biUnion fun i => (univ : Finset (Fin t × Slot)).image (fun z => connectorArc i z.1 z.2)) ∪
      univ.image extraArc

noncomputable def pivotRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (banks : Finset (Fin 3)) (value : Fin k → Fin 3 → Bit) : Finset (WholeArc k t pad) :=
  ((J ×ˢ banks) ×ˢ (univ : Finset Bool)).image (fun z =>
    pivotArc z.1.1 z.1.2 (piv z.1.1 z.1.2) z.2 (xor z.2 (bit (value z.1.1 z.1.2))))

theorem mem_pivotRaw {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (banks : Finset (Fin 3)) (value : Fin k → Fin 3 → Bit) (e : WholeArc k t pad) :
    e ∈ pivotRaw J piv banks value ↔ ∃ i ∈ J, ∃ g ∈ banks, ∃ a : Bool,
      pivotArc i g (piv i g) a (xor a (bit (value i g))) = e := by
  constructor
  · intro he
    obtain ⟨⟨⟨i,g⟩,a⟩,hi,eq⟩ := mem_image.mp he
    obtain ⟨hm,hn⟩ := mem_product.mp (mem_product.mp hi).1
    exact ⟨i,hm,g,hn,a,eq⟩
  · rintro ⟨i,hi,g,hg,a,e⟩
    exact mem_image.mpr ⟨((i,g),a), mem_product.mpr ⟨mem_product.mpr ⟨hi,hg⟩,mem_univ _⟩,e⟩

theorem mem_fixed {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base : Fin k → Word t) (e : WholeArc k t pad) : e ∈ fixedRaw J piv base ↔
      ((∃ i j z, ¬pivotSlot J piv i j z ∧ matchArc base i j z = e) ∨
      (∃ i j z, connectorArc i j z = e)) ∨ ∃ z, extraArc z = e := by
  simp [fixedRaw, Prod.exists, or_assoc]

private theorem raw_mem {k t pad : ℕ} (w : Fin k → Word t) (e : WholeArc k t pad) :
    e ∈ rawEdges k t pad w ↔ ((∃ i j z, matchArc w i j z = e) ∨
      (∃ i j z, connectorArc i j z = e)) ∨ ∃ z, extraArc z = e := by
  constructor
  · intro he
    rcases mem_union.mp he with hl | hr
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      rcases mem_union.mp hq with h | h
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
        obtain ⟨z,_,rfl⟩ := mem_image.mp hj
        exact Or.inl (Or.inl ⟨i,j,z,rfl⟩)
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
        obtain ⟨z,_,rfl⟩ := mem_image.mp hj
        exact Or.inl (Or.inr ⟨i,j,z,rfl⟩)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hr
      exact Or.inr ⟨z,rfl⟩
  · rintro ((⟨i,j,z,rfl⟩ | ⟨i,j,z,rfl⟩) | ⟨z,rfl⟩)
    · have h : (leftAt j z, rightAt j (phase (shareAt (w i) j) z)) ∈ localEdges (w i) :=
        mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ z)⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩)
    · have h : (leftAt j.succ z, rightAt j.castSucc z) ∈ localEdges (w i) :=
        mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ z)⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem (imageArc (mount i)) h⟩)
    · exact mem_union_right _ (mem_image_of_mem extraArc (mem_univ z))

private theorem match_at_port {k t pad : ℕ} (w : Fin k → Word t) (i : Fin k) (g : Fin 3)
    (j : Fin (t+1)) (a : Bool) : matchArc (pad := pad) w i j (port g a) =
      pivotArc i g j a (xor a (bit (w i g j))) := by
  simp only [matchArc, pivotArc, pivotLeft, pivotRight, phase_port, shareAt]

private theorem match_off_pivot {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j)
    (i : Fin k) (j : Fin (t+1)) (z : Slot) (h : ¬pivotSlot J piv i j z) :
    matchArc (pad := pad) w i j z = matchArc base i j z := by
  by_cases hp : ∃ g a, z = port g a
  · obtain ⟨g,a,rfl⟩ := hp
    have outside : i ∉ J ∨ j ≠ piv i g := by
      by_cases hi : i ∈ J
      · exact Or.inr (fun hj => h ⟨hi,g,a,hj,rfl⟩)
      · exact Or.inl hi
    rw [match_at_port, match_at_port, off i g j outside]
  · have not_port (g : Fin 3) (a : Bool) : z ≠ port g a := fun eq => hp ⟨g,a,eq⟩
    simp only [matchArc, static_phase not_port]

theorem raw_partition {k t pad : ℕ} (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (banksA banksB : Finset (Fin 3))
    (cover : ∀ g, g ∈ banksA ∨ g ∈ banksB)
    (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j) :
    rawEdges k t pad w = fixedRaw J piv base ∪
      pivotRaw J piv banksA (fun i g => w i g (piv i g)) ∪ pivotRaw J piv banksB (fun i g => w i g (piv i g)) := by
  classical
  ext e
  simp only [raw_mem, mem_union, mem_fixed, mem_pivotRaw]
  constructor
  · rintro ((⟨i,j,z,rfl⟩ | hj) | hp)
    · by_cases active : pivotSlot J piv i j z
      · obtain ⟨hi,g,a,rfl,rfl⟩ := active
        rcases cover g with ha | hb
        · exact Or.inl (Or.inr ⟨i,hi,g,ha,a,(match_at_port _ _ _ _ _).symm⟩)
        · exact Or.inr ⟨i,hi,g,hb,a,(match_at_port _ _ _ _ _).symm⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i,j,z,active,
          (match_off_pivot J piv base w off i j z active).symm⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hj)))
    · exact Or.inl (Or.inl (Or.inr hp))
  · rintro ((((⟨i,j,z,hn,rfl⟩ | hj) | hp) | ⟨i,_,g,_,a,rfl⟩) | ⟨i,_,g,_,a,rfl⟩)
    · exact Or.inl (Or.inl ⟨i,j,z,match_off_pivot J piv base w off i j z hn⟩)
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hp
    · exact Or.inl (Or.inl ⟨i,piv i g,port g a,match_at_port _ _ _ _ _⟩)
    · exact Or.inl (Or.inl ⟨i,piv i g,port g a,match_at_port _ _ _ _ _⟩)

theorem extra_ne_pivot {k t pad : ℕ} (p : Bool × Fin pad) (i : Fin k) (g : Fin 3)
    (j : Fin (t+1)) (a b : Bool) : extraArc p ≠ pivotArc i g j a b := by
  unfold extraArc
  split
  · intro e
    exact right_ne_padding i g j b p.1 p.2 (congrArg Prod.snd e.symm)
  · intro e
    exact left_ne_padding i g j a p.1 p.2 (congrArg Prod.fst e.symm)

end SpanningPathWhole

namespace SpanningPathMoment
open Finset

def misses {k : ℕ} (J : Finset (Fin k)) (t : ℕ) : ℕ :=
  (univ.filter fun j => j.val < t ∧ j ∉ J).card

theorem misses_step {k : ℕ} (J : Finset (Fin k)) (i : Fin k) :
    misses J (i.val+1) = if i ∈ J then misses J i.val else misses J i.val + 1 := by
  unfold misses
  by_cases hi : i ∈ J
  · simp only [hi,ite_true]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : j = i
    · simp_all
    · have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
      have ha : j.val < i.val+1 ↔ j.val < i.val := by omega
      rw [ha]
  · simp only [hi,ite_false]
    let T := univ.filter fun j : Fin k => j.val < i.val ∧ j ∉ J
    have hni : i ∉ T := by simp [T]
    rw [← card_insert_of_notMem hni]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,T]
    by_cases h : j = i
    · subst j; simp [hi]
    · have hv : j.val ≠ i.val := fun he => h (Fin.ext he)
      simp only [h,false_or]
      have ha : j.val < i.val+1 ↔ j.val < i.val := by omega
      rw [ha]

end SpanningPathMoment

namespace SpanningPathWhole
open Finset SpanningPathMoment

def parity (a : ℕ) : Bool := decide (a % 2 = 1)

theorem parity_succ (a : ℕ) : parity (a+1) = !parity a := by
  by_cases e : a % 2 = 1
  · have h : (a+1) % 2 ≠ 1 := by omega
    simp [parity,e,h]
  · have h : (a+1) % 2 = 1 := by omega
    simp [parity,e,h]

theorem carry_count {k : ℕ} (x y : Fin k → Bool) :
    carry x y k = parity (univ.filter fun i => !(x i) && y i).card := by
  let J := univ.filter fun i => (!(x i) && y i) = false
  have hp : ∀ q ≤ k, carry x y q = parity (misses J q) := by
    intro q
    induction q with
    | zero => simp [carry,misses,parity]
    | succ q ih =>
      intro hq
      let j : Fin k := ⟨q,by omega⟩
      rw [show q+1=j.val+1 from rfl,carry_step,misses_step,ih (by omega)]
      by_cases hh : !(x j) && y j
      · have hj : j ∉ J := fun h => by have e := (mem_filter.mp h).2; rw [hh] at e; contradiction
        simp only [hj,ite_false,parity_succ,hh]
        cases parity (misses J j.val) <;> rfl
      · have hc : (!(x j) && y j) = false := Bool.eq_false_iff.mpr hh
        have hj : j ∈ J := mem_filter.mpr ⟨mem_univ _,hc⟩
        simp [hj,hc,j]
  rw [hp k le_rfl]
  have eq : (univ.filter fun j : Fin k => j.val < k ∧ j ∉ J) =
      (univ.filter fun i => !(x i) && y i) := by ext i; simp [J]
  rw [misses,eq]

end SpanningPathWhole

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathFrame SpanningPathShares
open Classical
theorem name_of_sides {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (e : WholeArc k t pad) (hl : siteLeft e.1 = true) (hr : siteLeft e.2 = false) :
    nameArc L R e = (L ⟨e.1,hl⟩, R ⟨e.2,hr⟩) := by
  simp [nameArc, relabel_left L R _ hl, relabel_right L R _ hr, value]

theorem named_partition {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n)
    (J : Finset (Fin k)) (piv : Fin k → Fin 3 → Fin (t+1))
    (base w : Fin k → Word t) (banksA banksB : Finset (Fin 3))
    (cover : ∀ g, g ∈ banksA ∨ g ∈ banksB)
    (off : ∀ i g j, i ∉ J ∨ j ≠ piv i g → w i g j = base i g j) :
    namedEdges L R w = (fixedRaw J piv base).image (nameArc L R) ∪
      (pivotRaw J piv banksA (fun i g => w i g (piv i g))).image (nameArc L R) ∪
      (pivotRaw J piv banksB (fun i g => w i g (piv i g))).image (nameArc L R) := by
  rw [namedEdges, raw_partition J piv base w banksA banksB cover off, image_union, image_union]

theorem nameArc_injOn_sides {k t pad n : ℕ} (L : LeftSite k t pad ≃ Fin n) (R : RightSite k t pad ≃ Fin n) :
    Set.InjOn (nameArc L R) {e | siteLeft e.1 = true ∧ siteLeft e.2 = false} := by
  intro e he f hf eq
  rw [name_of_sides L R e he.1 he.2, name_of_sides L R f hf.1 hf.2] at eq
  exact Prod.ext (congrArg Subtype.val (L.injective (congrArg Prod.fst eq)))
    (congrArg Subtype.val (R.injective (congrArg Prod.snd eq)))

end SpanningPathWhole

namespace SpanningPathSetup
open Finset SpanningPathWhole SpanningPathFrame SpanningPathBlock SpanningPathGadget
open Classical

abbrev LabelPair (k t h : ℕ) {n : ℕ} (s l u r : Fin n) (hs : s ≠ l) (ht : u ≠ r) :=
  Label (firstPin k t h) (terminals s l hs) × Label (lastPin k t h) (terminals u r ht)
variable {k t h d m : ℕ} {s l u r : Fin (2*m+1+1)} {hs : s ≠ l} {ht : u ≠ r}
theorem physical_sizes (hlen : Length k t (2*h+1) = 2*m+1) :
    Nat.card (LeftSite k t (2*h+1)) = 2*m+1+1 ∧ Nat.card (RightSite k t (2*h+1)) = 2*m+1+1 := by
  let x : Fin k → Bool := fun _ => false
  let w : Fin k → Word t := fun _ _ _ => 0
  have hp (i : Fin k) : phaseAt (w i) (t+1) = controls (x i) (x i) := by
    funext j
    simp [phaseAt,SpanningPathStretch.partialParity,w,bit,controls,x]
  exact site_sizes (shape hlen x x w) (shape_sides hlen x x w hp)

theorem label_inhabited (hlen : Length k t (2*h+1) = 2*m+1) :
    Nonempty (LabelPair k t h s l u r hs ht) := by
  classical
  obtain ⟨cL,cR⟩ := physical_sizes hlen
  have L := label_card (firstPin k t h) (terminals s l hs) (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cL)
  have R := label_card (lastPin k t h) (terminals u r ht) (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using cR)
  have hl := Nat.card_pos_iff.mp (L.symm ▸ Nat.factorial_pos _)
  have hr := Nat.card_pos_iff.mp (R.symm ▸ Nat.factorial_pos _)
  exact ⟨(Classical.choice hl.1,Classical.choice hr.1)⟩

end SpanningPathSetup

end

section

namespace SwitchFamily
open Finset SpanningPathWhole SpanningPathFrame SpanningPathShares SpanningPathBlock SpanningPathGadget

abbrev Key (k : ℕ) := Fin k × Fin 3 × Bool × Bool
abbrev Symbol (k : ℕ) := Fin k → Bool × Bool

def control (p : Bool × Bool) (g : Fin 3) : Bool := if g=2 then p.2 else !p.1

def bankWord (p : Bool × Bool) : Word 0 := fun g _ => if control p g then 1 else 0

theorem word_controls (p : Bool × Bool) : phaseAt (bankWord p) 1 = controls (!p.1) p.2 := by
  funext g
  rw [phaseAt, SpanningPathStretch.prefix_all]
  change bit (∑ j : Fin 1, bankWord p g j) = _
  rw [Fin.sum_univ_one]
  by_cases h : control p g <;> simp [bankWord,h,bit]
  all_goals simpa [controls,control] using h

def code {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n) (z : Key k) :=
  nameArc L R (pivotArc (t:=0) z.1 z.2.1 0 z.2.2.1 z.2.2.2)

theorem code_inj {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n) :
    Function.Injective (code L R) := by
  rintro ⟨i,g,a,b⟩ ⟨j,h,c,d⟩ e
  have raw := nameArc_injOn_sides L R
    (show siteLeft (pivotLeft i g 0 a) = true ∧ siteLeft (pivotRight i g 0 b) = false from
      ⟨pivot_left_side ..,pivot_right_side ..⟩)
    (show siteLeft (pivotLeft j h 0 c) = true ∧ siteLeft (pivotRight j h 0 d) = false from
      ⟨pivot_left_side ..,pivot_right_side ..⟩) e
  have xl := (pivotLeft_inj (k:=k) (t:=0) (pad:=pad)) (a₁:=((i,g,0),a)) (a₂:=((j,h,0),c)) (congrArg Prod.fst raw)
  have xr := (pivotRight_inj (k:=k) (t:=0) (pad:=pad)) (a₁:=((i,g,0),b)) (a₂:=((j,h,0),d)) (congrArg Prod.snd raw)
  simp only [Prod.mk.injEq] at xl xr ⊢
  exact ⟨xl.1.1,xl.1.2.1,xl.2,xr.2⟩

def liveKey {k : ℕ} (s : Symbol k) (z : Fin k × Fin 3 × Bool) : Key k :=
  (z.1,z.2.1,z.2.2,z.2.2 ^^ control (s z.1) z.2.1)

noncomputable def static {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n) :=
  (fixedRaw (pad:=pad) univ (fun _ _ => (0:Fin 1)) (fun _ _ _ => (0:Bit))).image (nameArc L R)

theorem split_graph {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)
    (v : Symbol k) :
    namedEdges L R (fun i => bankWord (v i)) = static L R ∪ univ.image (fun z => code L R (liveKey v z)) := by
  classical
  let p := fun (_ : Fin k) (_ : Fin 3) => (0:Fin 1)
  let w := fun i => bankWord (v i)
  have part := named_partition L R univ p (fun _ _ _ => (0:Bit)) w univ ∅
    (fun g => Or.inl (mem_univ _)) (fun i g j h => False.elim (h.elim (fun z => z (mem_univ _)) (fun z => z (Fin.ext (by have := j.isLt; change j.val = 0; omega)))))
  rw [show namedEdges L R (fun i => bankWord (v i)) = namedEdges L R w from rfl,part]
  simp only [pivotRaw, product_empty, empty_product,image_empty,union_empty,image_image]
  apply congrArg (fun A => static L R ∪ A)
  ext e
  simp only [mem_image,mem_product,mem_univ,true_and,and_self,Prod.exists]
  constructor
  · rintro ⟨i,g,a,eq⟩
    refine ⟨i,g,a,?_⟩
    convert eq using 1
    unfold code liveKey
    change nameArc L R (pivotArc i g 0 a (a ^^ control (v i) g)) = _
    by_cases h : control (v i) g <;> simp [w,bankWord,h,bit,p]
  · rintro ⟨i,g,a,eq⟩
    refine ⟨i,g,a,?_⟩
    convert eq using 1
    unfold code liveKey
    by_cases h : control (v i) g <;> simp [w,bankWord,h,bit,p]

end SwitchFamily

end

section

namespace SpanningPathWhole

open Finset SpanningPathBlock SpanningPathGadget SpanningPathShares

private def baseLocation {k pad : ℕ} : Site k 0 pad → Option (Fin k × ℕ)
  | .inr (.inl (i,.inl a)) => some (i,a.val)
  | _ => none

private theorem mount_small_label {k pad : ℕ} (i i' : Fin k) (a b : ℕ) (small : b < 12)
    (same : mount (t := 0) (pad := pad) i (.inl a) = mount i' (.inl b)) : i = i' ∧ a = b := by
  have hb : b < 48 := by omega
  have decoded := congrArg baseLocation same
  by_cases ha : a < 48
  · simpa [mount, ha, hb, baseLocation] using decoded
  · by_cases hi : i.val = 0
    · simp [mount, ha, hb, boundary, hi, baseLocation] at decoded
    · simp only [mount, Sum.elim_inl, ha, hb, dite_false, dite_true, boundary, Fin.val_castSucc,
        hi, exitSite, baseLocation, Option.some.injEq, Prod.mk.injEq] at decoded
      omega

private theorem recognize_zero_socket (v : Fin 3 → Bool) (z : Slot) (g : Fin 3) (a b : Bool)
    (left : (edge false false z).1 = 4*g.val+a.toNat)
    (right : (edge false false (phase v z)).2 = 4*g.val+2+b.toNat) : z = port g a := by
  by_cases h : ∃ g' c, z = port g' c
  · obtain ⟨g',c,rfl⟩ := h
    rw [read_ports] at left
    have same : g' = g ∧ c = a := by
      cases c <;> cases a <;> simp at left
      all_goals first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
    rw [same.1, same.2]
  · have stable : phase v z = z := static_phase (fun g' c eq => h ⟨g',c,eq⟩) v
    rw [stable] at right
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hg := g.isLt
    have square : inSquare (edge false false z) = true := by
      simp only [inSquare, decide_eq_true_eq, left, right]
      omega
    have label := congrArg Prod.snd (base_key_fixed z)
    simp only [baseKey, square, ite_true, left] at label
    have equal : (edge false false z).2 = 4*g.val+2+a.toNat := by omega
    apply edge_inj
    rw [read_ports]
    exact Prod.ext left equal

private theorem zero_match_hits_pivot {k pad : ℕ} (w : Fin k → Word 0)
    (i i' : Fin k) (j j' : Fin 1) (z : Slot) (g : Fin 3) (a b : Bool)
    (same : matchArc (pad := pad) w i j z = pivotArc i' g j' a b) :
    i = i' ∧ j = j' ∧ z = port g a := by
  have hj : j = 0 := Subsingleton.elim _ _
  have hj' : j' = 0 := Subsingleton.elim _ _
  subst j
  subst j'
  have l := congrArg Prod.fst same
  have r := congrArg Prod.snd same
  simp [matchArc, pivotArc, pivotLeft, pivotRight, leftAt, rightAt, read_ports] at l r
  have hg := g.isLt
  have la : 4*g.val+a.toNat < 12 := by cases a <;> simp <;> omega
  have rb : 4*g.val+2+b.toNat < 12 := by cases b <;> simp <;> omega
  have hL := mount_small_label i i' _ _ la l
  have hR := mount_small_label i i' _ _ rb r
  exact ⟨hL.1, rfl, recognize_zero_socket _ z g a b hL.2 hR.2⟩

theorem fixed_disjoint_pivot_zero {k pad : ℕ} (J : Finset (Fin k))
    (piv : Fin k → Fin 3 → Fin 1) (base : Fin k → Word 0) (banks : Finset (Fin 3))
    (value : Fin k → Fin 3 → Bit) : Disjoint (fixedRaw (pad := pad) J piv base) (pivotRaw J piv banks value) := by
  refine disjoint_left.mpr fun e he hp => ?_
  obtain ⟨i,hi,g,_,a,rfl⟩ := (mem_pivotRaw _ _ _ _ _).mp hp
  rcases (mem_fixed _ _ _ _).mp he with ((⟨i',j,z,hn,eq⟩ | ⟨_,j,_,_⟩) | ⟨p,eq⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := zero_match_hits_pivot _ _ _ _ _ _ _ _ _ eq
    exact hn ⟨hi,g,a,rfl,rfl⟩
  · exact Fin.elim0 j
  · exact extra_ne_pivot p i g (piv i g) a _ eq

end SpanningPathWhole

end

section

namespace SwitchFamily
open Finset SpanningPathWhole SpanningPathFrame SpanningPathShares SpanningPathBlock SpanningPathGadget

theorem static_clean {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)
    (z : Key k) : code L R z ∉ static L R := by
  classical
  rcases z with ⟨i,g,a,b⟩
  let piv := fun (_:Fin k) (_:Fin 3) => (0:Fin 1)
  let base := fun (_:Fin k) (_:Fin 3) (_:Fin 1) => (0:Bit)
  let v := fun (_:Fin k) (_:Fin 3) => (if a ^^ b then 1 else 0 : Bit)
  have active : pivotArc (pad:=pad) i g (0:Fin 1) a b ∈ pivotRaw univ piv univ v := by
    apply (mem_pivotRaw ..).mpr
    refine ⟨i,mem_univ _,g,mem_univ _,a,?_⟩
    cases a <;> cases b <;> simp [piv,v,bit]
  intro hp
  obtain ⟨p, hfixed, he⟩ := mem_image.mp hp
  have edge : p ∈ rawEdges k 0 pad base := by
    rw [raw_partition univ piv base base univ ∅ (fun _ => Or.inl (mem_univ _)) (fun _ _ _ _ => rfl)]
    exact mem_union_left _ (mem_union_left _ hfixed)
  have eq := nameArc_injOn_sides L R (raw_sides base edge)
    (show siteLeft (pivotLeft i g (0:Fin 1) a) = true ∧ siteLeft (pivotRight i g (0:Fin 1) b) = false from
      ⟨pivot_left_side ..,pivot_right_side ..⟩) he
  exact (disjoint_left.mp (fixed_disjoint_pivot_zero univ piv base univ v)) hfixed (eq.symm ▸ active)

end SwitchFamily

end

section

namespace PermutedPaths
open Finset SpanningPathFrame

def incident {n : ℕ} (v : Node n) (e : E n) : Prop := Sum.inl e.1 = v ∨ Sum.inr e.2 = v

theorem degree_two {m : ℕ} {s l t r : Fin (2*m+1+1)} {D : Finset (E (2*m+1+1))}
    (p : PairPaths s l t r D) (v : Node (2*m+1+1)) [DecidablePred (incident v)] :
    (D.filter (incident v)).card ≤ 2 := by
  classical
  rcases p with ⟨hc,f,_,_,_,hf⟩
  let dir (e : E (2*m+1+1)) := decide ((f.symm (.inl e.1)).2.val < (f.symm (.inr e.2)).2.val)
  have inj : Set.InjOn dir ↑(D.filter (incident v)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' same
    obtain ⟨hD, hi⟩ := mem_filter.mp h
    obtain ⟨hD', hi'⟩ := mem_filter.mp h'
    have p := all_edges D f hc hf (a,b) hD
    have q := all_edges D f hc hf (c,d) hD'
    change decide ((f.symm (.inl a)).2.val < (f.symm (.inr b)).2.val) =
      decide ((f.symm (.inl c)).2.val < (f.symm (.inr d)).2.val) at same
    rw [decide_eq_decide] at same
    unfold Adj at p q
    dsimp only at p q
    rcases v with u | u
    · simp [incident] at hi hi'
      subst a
      subst c
      have eq : f.symm (.inr b) = f.symm (.inr d) :=
        Prod.ext (p.1.symm.trans q.1) (Fin.ext (by omega))
      exact Prod.ext rfl (Sum.inr.inj (f.symm.injective eq))
    · simp [incident] at hi hi'
      subst b
      subst d
      have eq : f.symm (.inl a) = f.symm (.inl c) :=
        Prod.ext (p.1.trans q.1.symm) (Fin.ext (by omega))
      exact Prod.ext (Sum.inl.inj (f.symm.injective eq)) rfl
  calc
    _ = ((D.filter (incident v)).image dir).card := (card_image_of_injOn inj).symm
    _ ≤ Fintype.card Bool := card_le_univ _
    _ = 2 := by decide

theorem touched {m : ℕ} {s l t r : Fin (2*m+1+1)} {D T : Finset (E (2*m+1+1))}
    (p : PairPaths s l t r D) (S : Finset (Node (2*m+1+1)))
    (sub : T ⊆ D) (meet : ∀ e ∈ T, ∃ v ∈ S, incident v e) : T.card ≤ S.card * 2 := by
  classical
  calc
    _ ≤ (S.biUnion fun v => D.filter (incident v)).card := card_le_card (by
      intro e he
      obtain ⟨v,hv,h⟩ := meet e he
      exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨sub he,h⟩⟩)
    _ ≤ ∑ v ∈ S, (D.filter (incident v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S, 2 := sum_le_sum fun v _ => degree_two p v
    _ = _ := by simp

end PermutedPaths

end

section

namespace PermutedPaths
open Finset SpanningPathWhole SpanningPathFrame SpanningPathShares SpanningPathBlock SpanningPathGadget SwitchFamily

def relocate {k pad : ℕ} (π : Equiv.Perm (Fin k)) : Site k 0 pad → Site k 0 pad
  | .inr (.inl (i,.inl a)) => .inr (.inl ((if a.val / 4 = 2 then π i else i),.inl a))
  | v => v

theorem relocate_side {k pad : ℕ} (π : Equiv.Perm (Fin k)) (v : Site k 0 pad) :
    siteLeft (relocate π v) = siteLeft v := by
  rcases v with v | (⟨i,a | z⟩ | z) <;> rfl

theorem relocate_inv {k pad : ℕ} (π : Equiv.Perm (Fin k)) (v : Site k 0 pad) :
    relocate π.symm (relocate π v) = v := by
  rcases v with v | (⟨i,a | z⟩ | z)
  · rfl
  · by_cases h : a.val / 4 = 2 <;> simp [relocate,h]
  · rfl
  · rfl

theorem relocate_one {k pad : ℕ} (v : Site k 0 pad) : relocate 1 v = v := by
  rcases v with v | (⟨i,a | z⟩ | z) <;> simp [relocate]

def sidePerm {k pad : ℕ} (π : Equiv.Perm (Fin k)) (b : Bool) :
    Equiv.Perm {v : Site k 0 pad // siteLeft v = b} where
  toFun v := ⟨relocate π v, (relocate_side π _).trans v.2⟩
  invFun v := ⟨relocate π.symm v, (relocate_side π.symm _).trans v.2⟩
  left_inv v := Subtype.ext (relocate_inv (pad:=pad) π v.val)
  right_inv v := Subtype.ext (by simpa only [Equiv.symm_symm] using relocate_inv π.symm v.val)

abbrev sideL {k pad n : ℕ} (π : Equiv.Perm (Fin k)) (L : LeftSite k 0 pad ≃ Fin n) :=
  (sidePerm π true).trans L
abbrev sideR {k pad n : ℕ} (π : Equiv.Perm (Fin k)) (R : RightSite k 0 pad ≃ Fin n) :=
  (sidePerm π false).trans R

theorem names_relocate {k pad n : ℕ} (π : Equiv.Perm (Fin k)) (L : LeftSite k 0 pad ≃ Fin n)
    (R : RightSite k 0 pad ≃ Fin n) (v : Site k 0 pad) :
    newLabels (sideL π L) (sideR π R) v = newLabels L R (relocate π v) := by
  cases h : siteLeft v with
  | true => rw [relabel_left _ _ _ h, relabel_left _ _ _ ((relocate_side π _).trans h)]; rfl
  | false => rw [relabel_right _ _ _ h, relabel_right _ _ _ ((relocate_side π _).trans h)]; rfl

theorem rename_pivots {k pad : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) (g : Fin 3) (b : Bool) :
    relocate π (pivotLeft (pad:=pad) i g (0:Fin 1) b) = pivotLeft (if g=2 then π i else i) g 0 b ∧
    relocate π (pivotRight (pad:=pad) i g (0:Fin 1) b) = pivotRight (if g=2 then π i else i) g 0 b := by
  fin_cases g <;> cases b <;> exact ⟨rfl,rfl⟩

theorem code_relocate {k pad n : ℕ} (π : Equiv.Perm (Fin k)) (L : LeftSite k 0 pad ≃ Fin n)
    (R : RightSite k 0 pad ≃ Fin n) (i : Fin k) (g : Fin 3) (a b : Bool) :
    code (sideL π L) (sideR π R) (i,g,a,b) = code L R ((if g=2 then π i else i),g,a,b) := by
  simp only [SwitchFamily.code,nameArc,pivotArc,names_relocate,(rename_pivots π i g a).1,(rename_pivots π i g b).2]

noncomputable def supportSites {k pad : ℕ} (i j : Fin k) : Finset (Site k 0 pad) := by
  classical
  exact (({i,j} : Finset (Fin k)) ×ˢ (univ : Finset (Fin 4))).image fun p =>
    .inr (.inl (p.1,.inl ⟨8+p.2.val,by omega⟩))

theorem support_card {k pad : ℕ} (i j : Fin k) : (supportSites (pad:=pad) i j).card ≤ 8 := by
  classical
  have h := card_insert_le i ({j} : Finset (Fin k))
  rw [card_singleton] at h
  unfold supportSites
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fin]
  omega

theorem moved_mem {k pad : ℕ} (i j : Fin k) (v : Site k 0 pad) (h : relocate (Equiv.swap i j) v ≠ v) :
    v ∈ supportSites i j := by
  classical
  unfold supportSites
  rcases v with v | (⟨a,b | z⟩ | z)
  · exact (h rfl).elim
  · by_cases c : b.val / 4 = 2
    · have ij : a = i ∨ a = j := by
        by_contra! hn
        exact h (by simp [relocate,c,Equiv.swap_apply_of_ne_of_ne hn.1 hn.2])
      let d : Fin 4 := ⟨b.val-8,by omega⟩
      exact mem_image.mpr ⟨(a,d), mem_product.mpr ⟨by simpa using ij,mem_univ _⟩,
        by congr 5; dsimp [d]; omega⟩
    · exact (h (by simp [relocate,c])).elim
  · exact (h rfl).elim
  · exact (h rfl).elim

end PermutedPaths

end

section

namespace PermutedPaths
open Finset SpanningPathWhole SpanningPathFrame SwitchFamily

def keys {k : ℕ} (h : Bool) (w : Fin k → Bool) : Finset (Key k) :=
  univ.filter (fun z => decide (z.2.1 = 2) = h ∧ z.2.2.2 = (z.2.2.1 ^^ (if h then w z.1 else !w z.1)))

def mask {k n : ℕ} (enc : Key k ↪ E n) (h : Bool) (w : Fin k → Bool) := (keys h w).map enc

theorem mask_injective {k n : ℕ} (enc : Key k ↪ E n) (h : Bool) : Function.Injective (mask enc h) := by
  intro w v eq
  have same : keys h w = keys h v := Finset.map_injective enc eq
  funext i
  let g := if h then (2 : Fin 3) else 0
  let b := if h then w i else !w i
  have hit : (i,g,false,b) ∈ keys h w := by cases h <;> simp [keys,g,b]
  rw [same] at hit
  cases h <;> simpa [keys,g,b] using hit

theorem mask_disjoint {k n : ℕ} (enc : Key k ↪ E n) (x y : Fin k → Bool) :
    Disjoint (mask enc false x) (mask enc true y) := by
  apply disjoint_left.mpr
  intro e he hf
  rcases mem_map.mp he with ⟨a,ha,rfl⟩
  rcases mem_map.mp hf with ⟨b,hb,eq⟩
  rcases enc.injective eq with rfl
  simp [keys] at ha hb
  exact ha.1 hb.1

theorem mask_static {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)
    (π : Equiv.Perm (Fin k)) (h : Bool) (w : Fin k → Bool) :
    Disjoint (mask ⟨_,code_inj L R⟩ h w) (static (sideL π L) (sideR π R)) := by
  refine disjoint_left.mpr ?_
  intro e he hc
  obtain ⟨⟨i,g,a,b⟩,_,rfl⟩ := mem_map.mp he
  let j := if g=2 then π.symm i else i
  apply static_clean (sideL π L) (sideR π R) (j,g,a,b)
  rw [code_relocate]
  by_cases H : g=2 <;> simpa [H,j] using hc

theorem masks_live {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)
    (π : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    univ.image (fun z => SwitchFamily.code (sideL π L) (sideR π R) (liveKey (fun i => (x i,y (π i))) z)) =
    mask ⟨_,code_inj L R⟩ false x ∪ mask ⟨_,code_inj L R⟩ true y := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨i,g,a⟩,_,rfl⟩ := mem_image.mp he
    dsimp only [liveKey]
    rw [code_relocate]
    by_cases G : g=2
    · apply mem_union_right
      refine mem_map.mpr ⟨_,?_,rfl⟩
      simp [keys,SwitchFamily.control,G]
    · apply mem_union_left
      refine mem_map.mpr ⟨_,?_,rfl⟩
      simp [keys,SwitchFamily.control,G]
  · intro he
    rcases mem_union.mp he with he | he
    · obtain ⟨⟨i,g,a,b⟩,hk,rfl⟩ := mem_map.mp he
      simp [keys] at hk
      refine mem_image.mpr ⟨(i,g,a),mem_univ _,?_⟩
      dsimp only [liveKey]
      rw [code_relocate]
      simp [hk.1,SwitchFamily.control,hk.2]
    · obtain ⟨⟨i,g,a,b⟩,hk,rfl⟩ := mem_map.mp he
      simp [keys] at hk
      refine mem_image.mpr ⟨(π.symm i,g,a),mem_univ _,?_⟩
      dsimp only [liveKey]
      rw [code_relocate]
      simp [hk.1,SwitchFamily.control,hk.2]

end PermutedPaths

end

section

namespace PermutedPaths
open Finset SpanningPathWhole SpanningPathFrame SpanningPathBlock SpanningPathGadget SwitchFamily

private theorem build {k h m : ℕ} {s l t r : Fin (2*m+1+1)} (sl : s ≠ l) (tr : t ≠ r)
    (hlen : Length k 0 (2*h+1) = 2*m+1)
    (L : Label (firstPin k 0 h) (terminals s l sl)) (R : Label (lastPin k 0 h) (terminals t r tr))
    (π : Equiv.Perm (Fin k)) (x y : Fin k → Bool) :
    let enc := (⟨_,code_inj L.1 R.1⟩ : Key k ↪ E (2*m+1+1))
    let D := mask enc false x ∪ mask enc true y ∪ static (sideL π L.1) (sideR π R.1)
    PairPaths s l t r D ∧ (Good s t D ↔
      decide (((univ.filter (fun i => x i = true ∧ y (π i) = true)).card % 2) = 1) = true) := by
  classical
  let L' : Label (firstPin k 0 h) (terminals s l sl) := ⟨sideL π L.1, L.2⟩
  let R' : Label (lastPin k 0 h) (terminals t r tr) := ⟨sideR π R.1, R.2⟩
  let sx := fun i => !(x i)
  let sy := fun i => y (π i)
  let w := fun i => bankWord (x i,sy i)
  have ctrl (i) : phaseAt (w i) (0+1) = controls (sx i) (sy i) := word_controls _
  let labels : RawLabels k 0 h s l t r sl tr := (false,L',R')
  have real : realized sl tr w labels =
      mask ⟨_,code_inj L.1 R.1⟩ false x ∪ mask ⟨_,code_inj L.1 R.1⟩ true y ∪ static L'.1 R'.1 := by
    change namedEdges L'.1 R'.1 (fun i => bankWord (x i,y (π i))) = _
    rw [split_graph L'.1 R'.1 (fun i => (x i,y (π i))), ← masks_live L.1 R.1 π]
    exact union_comm _ _
  dsimp only
  rw [← real]
  refine ⟨?_,?_⟩
  · rw [frame_realized sl tr hlen sx sy w ctrl labels]
    exact graph_pair _
  rw [fixed_good sl tr hlen sx sy w ctrl,carry_count]
  simp [labels,sx,sy,SpanningPathWhole.parity]

private theorem fixed_sides {k pad : ℕ} {e : WholeArc k 0 pad}
    (he : e ∈ fixedRaw (pad:=pad) univ (fun _ _ => (0:Fin 1)) (fun _ _ _ => (0:SpanningPathShares.Bit))) :
    siteLeft e.1 = true ∧ siteLeft e.2 = false := by
  classical
  let base := fun (_ : Fin k) (_ : Fin 3) (_ : Fin 1) => (0:SpanningPathShares.Bit)
  let p := fun (_ : Fin k) (_ : Fin 3) => (0:Fin 1)
  apply raw_sides base
  rw [raw_partition univ p base base univ ∅ (fun _ => Or.inl (mem_univ _)) (fun _ _ _ _ => rfl)]
  exact mem_union_left _ (mem_union_left _ he)

private theorem static_card {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n) :
    (static L R).card = (fixedRaw (pad:=pad) univ (fun _ _ => (0:Fin 1)) (fun (_:Fin k) _ _ => (0:SpanningPathShares.Bit))).card :=
  card_image_of_injOn (fun _ he _ hf => nameArc_injOn_sides L R (fixed_sides he) (fixed_sides hf))

private theorem base_one {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n) :
    static (sideL 1 L) (sideR 1 R) = static L R := by
  unfold static
  apply image_congr
  intro e _
  simp only [nameArc,names_relocate,relocate_one]

theorem short_swap {k pad m : ℕ} {s l t r : Fin (2*m+1+1)} (L : LeftSite k 0 pad ≃ Fin (2*m+1+1))
    (R : RightSite k 0 pad ≃ Fin (2*m+1+1)) (i j : Fin k) {D : Finset (E (2*m+1+1))}
    (p : PairPaths s l t r D) (sub : static L R ⊆ D) :
    let C := fun π => static (sideL π L) (sideR π R)
    (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64 := by
  classical
  dsimp only
  rw [base_one]
  let π := Equiv.swap i j
  let P := static (sideL π L) (sideR π R)
  let S := (supportSites (pad:=pad) i j).image (newLabels L R)
  have step : (static L R \ P).card ≤ S.card * 2 := by
    apply touched p S (fun _ he => sub (mem_sdiff.mp he).1)
    intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    have side := fixed_sides hd
    have hit : relocate π d.1 ≠ d.1 ∨ relocate π d.2 ≠ d.2 := by
      by_contra! H
      apply hne
      have q := mem_image_of_mem (nameArc (sideL π L) (sideR π R)) hd
      have eq : nameArc (sideL π L) (sideR π R) d = nameArc L R d := by
        simp only [nameArc,names_relocate,H.1,H.2]
      exact eq ▸ q
    rcases hit with h | h
    · exact ⟨newLabels L R d.1,mem_image_of_mem _ (moved_mem i j d.1 h), Or.inl (by
        rw [name_of_sides L R d side.1 side.2,relabel_left L R d.1 side.1])⟩
    · exact ⟨newLabels L R d.2,mem_image_of_mem _ (moved_mem i j d.2 h), Or.inr (by
        rw [name_of_sides L R d side.1 side.2,relabel_right L R d.2 side.2])⟩
  have cap : S.card ≤ 8 := card_image_le.trans (support_card i j)
  have eq : (P \ static L R).card = (static L R \ P).card :=
    card_sdiff_comm ((static_card _ _).trans (static_card L R).symm)
  change (P \ static L R).card + (static L R \ P).card ≤ _
  omega

theorem geometry (m k : ℕ) (fit : 24*k+16 ≤ 2*m+1+1)
    (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (E (2*m+1+1))) (C : Equiv.Perm (Fin k) → Finset (E (2*m+1+1))),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j, (C (Equiv.swap i j) \ C 1).card + (C 1 \ C (Equiv.swap i j)).card ≤ 64) ∧
      ∀ π x y, let D := X x ∪ Y y ∪ C π
               PairPaths s l t r D ∧ (Good s t D ↔
                 decide (((univ.filter (fun i => x i = true ∧ y (π i) = true)).card % 2) = 1) = true) := by
  classical
  let h := m-12*k
  have hlen : Length k 0 (2*h+1) = 2*m+1 := by simp [Length,width,h]; omega
  obtain ⟨L,R⟩ := (SpanningPathSetup.label_inhabited (s:=s) (l:=l) (u:=t) (r:=r) (hs:=sl) (ht:=tr) hlen).some
  let enc : Key k ↪ E (2*m+1+1) := ⟨_,code_inj L.1 R.1⟩
  refine ⟨mask enc false,mask enc true,fun π => static (sideL π L.1) (sideR π R.1),
    mask_injective _ _,mask_injective _ _,fun x y π => ⟨mask_disjoint _ _ _,mask_static _ _ _ _ _,mask_static _ _ _ _ _⟩,
    ?_,build sl tr hlen L R⟩
  intro i j
  have p := (build sl tr hlen L R 1 (fun _ => false) (fun _ => false)).1
  rw [base_one] at p
  exact short_swap L.1 R.1 i j p (subset_union_right)

theorem posted_path {m : ℕ} {s l t r : Fin (2*m+1+1)} {D : Finset (E (2*m+1+1))}
    (p : PairPaths s l t r D) :
    D.card = 2*(2*m+1) ∧ ∃ f : (Fin 2 × Fin (2*m+1+1)) ≃ Node (2*m+1+1),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last (2*m+1)) = Sum.inr t ∧ f (1,Fin.last (2*m+1)) = Sum.inr r) ∨
       (f (0,Fin.last (2*m+1)) = Sum.inr r ∧ f (1,Fin.last (2*m+1)) = Sum.inr t)) ∧
       ∀ (j : Fin 2) (i : Fin (2*m+1)), ∃ e ∈ D,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1) := by
  obtain ⟨hc,f,hs,hl,ht,walk⟩ := p
  exact ⟨hc,f,hs,hl,ht,fun j i => walk (j,i)⟩

end PermutedPaths

end

end PEqualNP.Outside.L_lib_3275_aux

namespace PEqualNP.Outside.L_lib_3275_aux

namespace SwapErrors
noncomputable section
open Finset
variable {A B : Type}
def gap (a b : Bool) : ℕ := if a=b then 0 else 1

def dist (s : Finset A) (u v : A → Bool) : ℕ := ∑ x ∈ s, gap (u x) (v x)
def minor (s : Finset A) (u : A → Bool) : ℕ := min (dist s u (fun _ => false)) (dist s u (fun _ => true))
def center (s : Finset A) (u : A → Bool) : Bool := decide (dist s u (fun _ => true) < dist s u (fun _ => false))

theorem minor_le (s : Finset A) (u : A → Bool) (b : Bool) : minor s u ≤ dist s u (fun _ => b) := by
  cases b
  · exact min_le_left ..
  · exact min_le_right ..

theorem center_opt (s : Finset A) (u : A → Bool) : dist s u (fun _ => center s u) = minor s u := by
  by_cases h : dist s u (fun _ => true) < dist s u (fun _ => false)
  · simp [center,h,minor,min_eq_right h.le]
  · simp [center,h,minor,min_eq_left (le_of_not_gt h)]

theorem sum_by_bit (s : Finset A) (u : A → Bool) (f : Bool → ℕ) :
    ∑ x ∈ s, f (u x) = dist s u (fun _ => true) * f false + dist s u (fun _ => false) * f true := by
  simp only [dist,sum_mul,← sum_add_distrib]
  apply sum_congr rfl; intro x hx; cases u x <;> simp [gap]

def rectError (s : Finset A) (t : Finset B) (u p : A → Bool) (v q : B → Bool) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ t, gap (p x ^^ q y) (u x && v y)

theorem rect_lower (s : Finset A) (t : Finset B) (u p : A → Bool) (v q : B → Bool) :
    minor s u * minor t v ≤ rectError s t u p v q := by
  let cost (a b : Bool) := ∑ y ∈ t, gap (b ^^ q y) (a && v y)
  let best (a : Bool) := decide (cost a true < cost a false)
  have choose (a b : Bool) : cost a (best a) ≤ cost a b := by
    cases b <;> by_cases h : cost a true < cost a false <;> simp [best,h] <;> omega
  have triangle (c d : Bool) : minor t v ≤ cost false c + cost true d := by
    apply (minor_le t v (c ^^ d)).trans
    unfold dist cost; rw [←sum_add_distrib]
    apply sum_le_sum; intro y hy
    cases c <;> cases d <;> cases q y <;> cases v y <;> norm_num [gap]
  calc
    _ ≤ minor s u * (cost false (best false) + cost true (best true)) := Nat.mul_le_mul_left _ (triangle ..)
    _ ≤ dist s u (fun _ => true) * cost false (best false) + dist s u (fun _ => false) * cost true (best true) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (minor_le s u true)) (Nat.mul_le_mul_right _ (minor_le s u false))
    _ = ∑ x ∈ s, cost (u x) (best (u x)) := (sum_by_bit s u (fun a => cost a (best a))).symm
    _ ≤ _ := sum_le_sum fun x _ => choose (u x) (p x)

def decLeft (a : Bool) (v : Bool) := a && v
def decRight (a b v : Bool) := (a && v) ^^ (a && b)

theorem predicted_cost (s : Finset A) (t : Finset B) (u : A → Bool) (v : B → Bool) (a b : Bool) :
    rectError s t u (fun x => decLeft b (u x)) v (fun y => decRight a b (v y)) =
      dist s u (fun _ => a) * dist t v (fun _ => b) := by
  unfold rectError dist; rw [sum_mul]; simp only [mul_sum]
  apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
  cases a <;> cases b <;> cases u x <;> cases v y <;> decide

end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
abbrev Word (j : ℕ) := Fin j → Bool
variable {a b c d : ℕ}

def Q (j h : ℕ) := sInf (Set.range (fun z : (Word j → Word h) × (Word h → Word j) =>
  ∑ x : Word j, (univ.filter (fun i : Fin j => x i ≠ z.2 (z.1 x) i)).card))

def fiber {X M : Type} [Fintype X] [DecidableEq M] (f : X → M) (m : M) := univ.filter (fun x => f x = m)

theorem by_fiber {X M G : Type} [Fintype X] [Fintype M] [DecidableEq M] [AddCommMonoid G]
    (f : X → M) (v : M → X → G) : ∑ m, ∑ x ∈ fiber f m, v m x = ∑ x, v (f x) x := by
  classical
  simp only [fiber,sum_filter]; rw [sum_comm]; simp

def scatter (e : Word a → Word c) : ℕ := ∑ i : Fin a, ∑ m : Word c, minor (fiber e m) (fun x => x i)

def distortion (e : Word a → Word c) (g : Word c → Word a) : ℕ :=
  ∑ x : Word a, (univ.filter (fun i : Fin a => x i ≠ g (e x) i)).card

theorem distortion_split (e : Word a → Word c) (g : Word c → Word a) :
    distortion e g = ∑ i, ∑ m, dist (fiber e m) (fun x => x i) (fun _ => g m i) := by
  classical
  simp only [dist,by_fiber]; rw [sum_comm]
  apply sum_congr rfl; intro x hx
  simp only [card_filter,gap]
  apply sum_congr rfl; intro i hi
  split_ifs <;> simp_all

theorem scatter_le (e : Word a → Word c) (g : Word c → Word a) : scatter e ≤ distortion e g := by
  rw [distortion_split]; exact sum_le_sum fun i _ => sum_le_sum fun m _ => minor_le ..

theorem Q_le_scatter (e : Word a → Word c) : Q a c ≤ scatter e := by
  let g := fun m i => center (fiber e m) (fun x => x i)
  have he : distortion e g = scatter e := by simp only [distortion_split,g,center_opt,scatter]
  exact Nat.sInf_le ⟨(e,g),he⟩

theorem optimal_encoder (a c : ℕ) : ∃ e : Word a → Word c, scatter e = Q a c := by
  have hmem := Nat.sInf_mem (Set.range_nonempty (fun z : (Word a → Word c) × (Word c → Word a) => distortion z.1 z.2))
  obtain ⟨⟨e,g⟩,hg⟩ := hmem
  exact ⟨e,(scatter_le e g).trans_eq hg |>.antisymm (Q_le_scatter e)⟩

end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {a b c d : ℕ}
abbrev LeftOut (a b d : ℕ) := Fin a → Fin b → Word a → Word d → Bool
abbrev RightOut (a b c : ℕ) := Fin a → Fin b → Word b → Word c → Bool

def trial (e : Word a → Word c) (f : Word b → Word d)
    (p : LeftOut a b d) (q : RightOut a b c) : ℕ :=
  ∑ i, ∑ j, ∑ x, ∑ y, gap (p i j x (f y) ^^ q i j y (e x)) (x i && y j)

theorem trial_fibers (e : Word a → Word c) (f : Word b → Word d)
    (p : LeftOut a b d) (q : RightOut a b c) :
    trial e f p q = ∑ i, ∑ j, ∑ v, ∑ w,
      rectError (fiber e v) (fiber f w) (fun x => x i) (fun x => p i j x w) (fun y => y j) (fun y => q i j y v) := by
  unfold trial rectError
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  conv_rhs => arg 2; ext v; rw [sum_comm]
  simp only [by_fiber]

theorem scatter_product (e : Word a → Word c) (f : Word b → Word d) :
    scatter e * scatter f = ∑ i, ∑ j, ∑ v, ∑ w,
      minor (fiber e v) (fun x => x i) * minor (fiber f w) (fun y => y j) := by
  unfold scatter; rw [sum_mul]
  apply sum_congr rfl; intro i hi; rw [mul_sum]
  apply sum_congr rfl; intro j hj; rw [sum_mul]; simp only [mul_sum]

theorem fixed_lower (e : Word a → Word c) (f : Word b → Word d)
    (p : LeftOut a b d) (q : RightOut a b c) : scatter e * scatter f ≤ trial e f p q := by
  rw [trial_fibers,scatter_product]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun v _ => sum_le_sum fun w _ => rect_lower ..

theorem fixed_attain (e : Word a → Word c) (f : Word b → Word d) :
    ∃ (p : LeftOut a b d) (q : RightOut a b c), trial e f p q = scatter e * scatter f := by
  let l := fun v i => center (fiber e v) (fun x => x i)
  let r := fun w j => center (fiber f w) (fun y => y j)
  refine ⟨fun i j x w => decLeft (r w j) (x i),fun i j y v => decRight (l v i) (r (f y) j) (y j),?_⟩
  rw [trial_fibers,scatter_product]
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro v hv; apply sum_congr rfl; intro w hw
  have eq : rectError (fiber e v) (fiber f w) (fun x => x i) (fun x => decLeft (r w j) (x i))
      (fun y => y j) (fun y => decRight (l v i) (r (f y) j) (y j)) =
      rectError (fiber e v) (fiber f w) (fun x => x i) (fun x => decLeft (r w j) (x i))
      (fun y => y j) (fun y => decRight (l v i) (r w j) (y j)) := by
    unfold rectError
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    simp only [(mem_filter.mp hy).2]
  rw [eq,predicted_cost]; simp only [l,r,center_opt]

end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {k : ℕ}

def dot (x y : Word k) := decide (((univ.filter (fun i : Fin k => x i = true ∧ y i=true)).card % 2) = 1)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
def readBit (b : ZMod 2) : Bool := decide (b=1)
theorem bit_read (b : ZMod 2) : bit (readBit b) = b := by change @Eq (Fin 2) _ _; fin_cases b <;> rfl
theorem bit_inj : Function.Injective bit := by intro a b; cases a <;> cases b <;> decide
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by cases a <;> cases b <;> decide
theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by cases a <;> cases b <;> decide

theorem bit_dot (x y : Word k) : bit (dot x y) = ∑ i, bit (x i) * bit (y i) := by
  let s := univ.filter (fun i : Fin k => x i = true ∧ y i=true)
  have val : bit (dot x y) = (s.card : ZMod 2) := by
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast]
    change (bit (decide (s.card % 2 = 1))).val = s.card % 2
    by_cases h : s.card % 2 = 1
    · simp [h,bit]; rfl
    · have hz : s.card % 2 = 0 := by omega
      simp [hz,bit]
  rw [val]
  simp only [s,card_filter,Nat.cast_sum]
  apply sum_congr rfl; intro i hi; cases x i <;> cases y i <;> decide

def front (a : ℕ) (x : Word k) : Word k := fun i => decide (i.val<a) && x i
def back (a : ℕ) (x : Word k) : Word k := fun i => decide (a ≤ i.val) && x i
abbrev Pick (k : ℕ) := Fin k × Fin k
def pubL (a : ℕ) (e : Pick k) (x yhead : Word k) := readBit (∑ i : Fin k,
  if i.val < a then bit (x i) * bit (yhead (Equiv.swap e.1 e.2 i)) else 0)
def pubR (e : Pick k) (y xtail : Word k) := readBit (∑ i : Fin k,
  bit (xtail i) * bit (y (Equiv.swap e.1 e.2 i)))
def residual (a : ℕ) (e : Pick k) (x y : Word k) :=
  if e.1.val < a ∧ a ≤ e.2.val then x e.1 && y e.2 else false

theorem dot_swap (a : ℕ) (e : Pick k) (ordered : e.1 ≤ e.2) (x y : Word k) :
    dot x (fun i => y (Equiv.swap e.1 e.2 i)) =
    (pubL a e x (front a y) ^^ pubR e y (back a x) ^^ residual a e x y) := by
  classical
  let π := Equiv.swap e.1 e.2
  have cross (i : Fin k) : (if i.val<a ∧ a≤(π i).val then bit (x i) * bit (y (π i)) else 0) =
      (if i = e.1 then bit (residual a e x y) else 0) := by
    by_cases hl : i = e.1
    · subst i
      simp only [π,Equiv.swap_apply_left,ite_true,residual]
      split_ifs <;> first | exact (bit_and ..).symm | rfl
    · by_cases hr : i = e.2
      · subst i
        have bad : ¬(e.2.val<a ∧ a≤e.1.val) := by change e.1.val≤e.2.val at ordered; omega
        simp [π,hl,bad]
      · simp [π,Equiv.swap_apply_of_ne_of_ne hl hr,hl]
  apply bit_inj
  rw [bit_dot,bit_xor,bit_xor]
  simp only [pubL,pubR,bit_read]
  rw [← show (∑ i : Fin k, if i=e.1 then bit (residual a e x y) else 0) = bit (residual a e x y) by simp]
  simp only [←sum_add_distrib]
  apply sum_congr rfl; intro i hi
  rw [←cross]
  change bit (x i) * bit (y (π i)) = (if i.val<a then bit (x i) * bit (front a y (π i)) else 0) +
    bit (back a x i) * bit (y (π i)) + _
  by_cases ha : i.val<a <;> by_cases hb : (π i).val<a <;>
    simp [ha,hb,front,back,show (a ≤ i.val) ↔ ¬i.val<a from not_lt.symm,
      show (a ≤ (π i).val) ↔ ¬(π i).val<a from not_lt.symm,bit]

theorem mask_gap (p q l r v : Bool) :
    gap (p ^^ q) (l ^^ r ^^ v) = gap ((p ^^ l) ^^ (q ^^ r)) v := by
  cases p <;> cases q <;> cases l <;> cases r <;> cases v <;> decide
end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {a b k : ℕ}
def headW (x : Word (a+b)) : Word a := fun i => x (i.castAdd b)
def tailW (x : Word (a+b)) : Word b := fun j => x (j.natAdd a)
def blank (n : ℕ) : Word n := fun _ => false

@[simp] theorem head_pair (x : Word a) (v : Word b) : headW (Fin.append x v) = x := by funext i; simp [headW]
@[simp] theorem tail_pair (x : Word a) (v : Word b) : tailW (Fin.append x v) = v := by funext i; simp [tailW]
@[simp] theorem front_pair (x : Word a) (v : Word b) :
    front a (Fin.append x v) = Fin.append x (blank b) := by
  funext i; induction i using Fin.addCases <;> simp [front,blank]
@[simp] theorem back_pair (x : Word a) (v : Word b) :
    back a (Fin.append x v) = Fin.append (blank a) v := by
  funext i; induction i using Fin.addCases <;> simp [back,blank]

def triW (x y z : Word k) : Word k := fun i => x i ^^ y i ^^ z i
theorem tri_pair (x y z : Word a) (u v w : Word b) :
    triW (Fin.append x u) (Fin.append y v) (Fin.append z w) = Fin.append (triW x y z) (triW u v w) := by
  funext i; induction i using Fin.addCases <;> simp [triW]
@[simp] theorem tri_self (x : Word k) : triW x x x=x := by funext i; simp [triW]

def crossPair (i : Fin a) (j : Fin b) : Pick (a+b) := (i.castAdd b,j.natAdd a)
def orderedSum (f : Pick k → ℕ) := ∑ i, ∑ j, if i < j then f (i,j) else 0
theorem ordered_split (f : Pick (a+b) → ℕ) :
    orderedSum f =
    orderedSum (fun e : Pick a => f (e.1.castAdd b,e.2.castAdd b)) +
    (∑ i, ∑ j, f (crossPair i j)) +
    orderedSum (fun e : Pick b => f (e.1.natAdd a,e.2.natAdd a)) := by
  have lr (i : Fin a) (j : Fin b) : i.castAdd b < j.natAdd a := by
    change i.val<a+j.val; omega
  unfold orderedSum
  have row (x : Fin (a+b)) := Fin.sum_univ_add (fun j : Fin (a+b) => if x<j then f (x,j) else 0)
  rw [Fin.sum_univ_add]
  simp_rw [row]
  simp only [(fun (i j : Fin a) => show i.castAdd b < j.castAdd b ↔ i < j from Iff.rfl),Fin.natAdd_lt_natAdd_iff,lr,ite_true,
    fun (i : Fin b) (j : Fin a) => not_lt.mpr (lr j i).le,ite_false,sum_const_zero,zero_add,sum_add_distrib,crossPair]

theorem residual_cross (i : Fin a) (j : Fin b) (x v : Word (a+b)) :
    residual a (crossPair i j) x v = (headW x i && tailW v j) := by simp [residual,crossPair,headW,tailW]
theorem residual_left (e : Pick a) (x v : Word (a+b)) :
    residual a (e.1.castAdd b,e.2.castAdd b) x v = false := by simp [residual]
theorem residual_right (e : Pick b) (x v : Word (a+b)) :
    residual a (e.1.natAdd a,e.2.natAdd a) x v = false := by simp [residual]

theorem words_split (f : Word (a+b) → Word (a+b) → ℕ) :
    ∑ x, ∑ y, f x y = ∑ v : Word b, ∑ u : Word a, ∑ x : Word a, ∑ y : Word b, f (Fin.append x v) (Fin.append u y) := by
  let e := Fin.appendEquiv (α := Bool) a b
  rw [←e.sum_comp (fun x => ∑ y, f x y)]
  simp_rw [←e.sum_comp (fun y => f _ y)]
  simp only [Fintype.sum_prod_type, e]
  rw [sum_comm]; apply sum_congr rfl; intro v hv; rw [sum_comm]; rfl

end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {k a b c d : ℕ}
abbrev Msg (k h : ℕ) := Word k → Word k → Word h
abbrev Out (k h : ℕ) := Pick k → Word k → Word k → Word h → Bool

def admissible (linear : Bool) (e : Word a → Word c) := linear=true → ∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)
def fiberLaw (own other : Word k → Word k) (L : Msg k c) :=
  ∀ w x y z, own x = own y → own y = own z → L (triW x y z) (other w) =
    triW (L x (other w)) (L y (other w)) (L z (other w))
def permitted (linear : Bool) (a : ℕ) (L : Msg k c) (R : Msg k d) :=
  linear=true → fiberLaw (back a) (front a) L ∧ fiberLaw (front a) (back a) R

def result (a : ℕ) (L : Msg k c) (R : Msg k d) (p : Out k d) (q : Out k c) (e : Pick k) (x y : Word k) :=
  p e x (front a y) (R y (back a x)) ^^ q e y (back a x) (L x (front a y))
def losses (tr : Pick k → Word k → Word k → Bool) (a : ℕ) (L : Msg k c) (R : Msg k d)
    (p : Out k d) (q : Out k c) (e : Pick k) := ∑ x, ∑ y, gap (result a L R p q e x y) (tr e x y)
def truth (e : Pick k) (x y : Word k) := dot x (fun i => y (Equiv.swap e.1 e.2 i))
def flipL (a : ℕ) (p : Out k d) : Out k d := fun e x u m => p e x u m ^^ pubL a e x u
def flipR (q : Out k c) : Out k c := fun e y v m => q e y v m ^^ pubR e y v

theorem normalize (a : ℕ) (L : Msg k c) (R : Msg k d) (p : Out k d) (q : Out k c) :
    orderedSum (losses truth a L R p q) = orderedSum (losses (residual a) a L R (flipL a p) (flipR q)) := by
  unfold orderedSum; apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  by_cases h : i < j
  · simp only [h,ite_true,losses]
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    unfold truth; rw [dot_swap a (i,j) h.le]; exact mask_gap ..
  · simp [h]

def sliceL (L : Msg (a+b) c) (v : Word b) (u : Word a) (x : Word a) :=
  L (Fin.append x v) (Fin.append u (blank b))
def sliceR (R : Msg (a+b) d) (v : Word b) (u : Word a) (y : Word b) :=
  R (Fin.append u y) (Fin.append (blank a) v)
def sliceP (p : Out (a+b) d) (v : Word b) (u : Word a) : LeftOut a b d :=
  fun i j x w => p (crossPair i j) (Fin.append x v) (Fin.append u (blank b)) w
def sliceQ (q : Out (a+b) c) (v : Word b) (u : Word a) : RightOut a b c :=
  fun i j y w => q (crossPair i j) (Fin.append u y) (Fin.append (blank a) v) w

theorem slice_law {L : Msg (a+b) c} {R : Msg (a+b) d} {lin : Bool} (h : permitted lin a L R)
    (v : Word b) (u : Word a) : admissible lin (sliceL L v u) ∧ admissible lin (sliceR R v u) := by
  constructor
  · intro hl x y z
    have hh := (h hl).1 (Fin.append u (blank b)) (Fin.append x v) (Fin.append y v) (Fin.append z v)
      (by simp) (by simp)
    simpa [sliceL,tri_pair] using hh
  · intro hl x y z
    have hh := (h hl).2 (Fin.append (blank a) v) (Fin.append u x) (Fin.append u y) (Fin.append u z)
      (by simp) (by simp)
    simpa [sliceR,tri_pair] using hh

theorem cross_slices (L : Msg (a+b) c) (R : Msg (a+b) d) (p : Out (a+b) d) (q : Out (a+b) c) :
    (∑ i, ∑ j, losses (residual a) a L R p q (crossPair i j)) =
      ∑ v : Word b, ∑ u : Word a, trial (sliceL L v u) (sliceR R v u) (sliceP p v u) (sliceQ q v u) := by
  unfold losses; simp_rw [words_split]
  simp only [result,residual_cross,head_pair,tail_pair,front_pair,back_pair,trial,sliceL,sliceR,sliceP,sliceQ]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]; arg 2; ext v; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro v _; rw [sum_comm]

theorem slice_total (e : Word a → Word c) (f : Word b → Word d) (L : Msg (a+b) c) (R : Msg (a+b) d)
    (p : Out (a+b) d) (q : Out (a+b) c) (low : ∀ v u, scatter e ≤ scatter (sliceL L v u) ∧ scatter f ≤ scatter (sliceR R v u)) :
    2^(a+b)*(scatter e*scatter f) ≤ orderedSum (losses (residual a) a L R p q) := by
  rw [ordered_split,cross_slices]
  have hb : (∑ _v : Word b, ∑ _u : Word a, scatter e * scatter f) ≤
      ∑ v : Word b, ∑ u : Word a, trial (sliceL L v u) (sliceR R v u) (sliceP p v u) (sliceQ q v u) :=
    sum_le_sum fun v _ => sum_le_sum fun u _ => (Nat.mul_le_mul (low v u).1 (low v u).2).trans (fixed_lower ..)
  have hc : (∑ _v : Word b, ∑ _u : Word a, scatter e * scatter f) = 2^(a+b) * (scatter e * scatter f) := by
    simp [Word,pow_add,mul_left_comm,mul_assoc]
  rw [hc] at hb; omega

end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {a b c d : ℕ}

def fullL (e : Word a → Word c) : Msg (a+b) c := fun x _ => e (headW x)
def fullR (f : Word b → Word d) : Msg (a+b) d := fun y _ => f (tailW y)
def fullP (p : LeftOut a b d) : Out (a+b) d := fun z x _ w =>
  match finSumFinEquiv.symm z.1,finSumFinEquiv.symm z.2 with
  | Sum.inl i,Sum.inr j => p i j (headW x) w
  | _,_ => false
def fullQ (q : RightOut a b c) : Out (a+b) c := fun z y _ w =>
  match finSumFinEquiv.symm z.1,finSumFinEquiv.symm z.2 with
  | Sum.inl i,Sum.inr j => q i j (tailW y) w
  | _,_ => false

theorem full_law {e : Word a → Word c} {f : Word b → Word d} {lin : Bool}
    (he : admissible lin e) (hf : admissible lin f) : permitted lin a (fullL e) (fullR f) := by
  intro h
  exact ⟨fun _ x y z _ _ => he h (headW x) (headW y) (headW z),
    fun _ x y z _ _ => hf h (tailW x) (tailW y) (tailW z)⟩

theorem realize (e : Word a → Word c) (f : Word b → Word d) (p : LeftOut a b d) (q : RightOut a b c) :
    orderedSum (losses (residual a) a (fullL e) (fullR f) (fullP p) (fullQ q)) = 2^(a+b) * trial e f p q := by
  rw [ordered_split,cross_slices]
  have l0 (z : Pick a) : losses (residual a) a (fullL e) (fullR f) (fullP p) (fullQ q) (z.1.castAdd b,z.2.castAdd b) = 0 := by
    simp [losses,result,residual_left,fullP,fullQ,gap]
  have r0 (z : Pick b) : losses (residual a) a (fullL e) (fullR f) (fullP p) (fullQ q) (z.1.natAdd a,z.2.natAdd a) = 0 := by
    simp [losses,result,residual_right,fullP,fullQ,gap]
  have lsum (n : ℕ) : orderedSum (fun _ : Pick n => 0) = 0 := by simp [orderedSum]
  simp only [l0,r0,lsum,zero_add,add_zero]
  have sl (v : Word b) (u : Word a) : sliceL (fullL e) v u = e := by funext x; simp [sliceL,fullL]
  have sr (v : Word b) (u : Word a) : sliceR (fullR f) v u = f := by funext x; simp [sliceR,fullR]
  have sp (v : Word b) (u : Word a) : sliceP (fullP p) v u = p := by
    funext i j x w; simp [sliceP,fullP,crossPair]
  have sq (v : Word b) (u : Word a) : sliceQ (fullQ q) v u = q := by
    funext i j x w; simp [sliceQ,fullQ,crossPair]
  simp [sl,sr,sp,sq,Word,pow_add,mul_left_comm,mul_assoc]

def optimum (linear : Bool) (a : ℕ) (k c d err : ℕ) : Prop :=
  (∃ (L : Msg k c) (R : Msg k d) (p : Out k d) (q : Out k c), permitted linear a L R ∧
      err = orderedSum (losses truth a L R p q)) ∧
  ∀ (L : Msg k c) (R : Msg k d) (p : Out k d) (q : Out k c), permitted linear a L R →
      err ≤ orderedSum (losses truth a L R p q)

theorem from_codes (lin : Bool) (e : Word a → Word c) (f : Word b → Word d)
    (he : admissible lin e) (hf : admissible lin f)
    (emin : ∀ g : Word a → Word c, admissible lin g → scatter e ≤ scatter g)
    (fmin : ∀ g : Word b → Word d, admissible lin g → scatter f ≤ scatter g) :
    optimum lin a (a+b) c d (2^(a+b)*(scatter e*scatter f)) := by
  constructor
  · obtain ⟨p,q,h⟩ := fixed_attain e f
    refine ⟨fullL e,fullR f,flipL a (fullP p),flipR (fullQ q),full_law he hf,?_⟩
    rw [normalize]
    have pins : flipL a (flipL a (fullP p)) = fullP p := by funext z x u w; simp [flipL]
    have rins : flipR (flipR (fullQ q)) = fullQ q := by funext z x u w; simp [flipR]
    rw [pins,rins,realize,h]
  · intro L R p q h
    rw [normalize]
    apply slice_total
    intro v u
    obtain ⟨hl,hr⟩ := slice_law h v u
    exact ⟨emin _ hl,fmin _ hr⟩

theorem unbounded_optimum (a b c d : ℕ) :
    optimum false a (a+b) c d (2^(a+b)*Q a c*Q b d) := by
  obtain ⟨e,he⟩ := optimal_encoder a c
  obtain ⟨f,hf⟩ := optimal_encoder b d
  have h := from_codes false e f (by intro h; contradiction) (by intro h; contradiction)
    (fun g _ => he.trans_le (Q_le_scatter g)) (fun g _ => hf.trans_le (Q_le_scatter g))
  simpa only [he,hf,Nat.mul_assoc] using h
end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
variable {Z : Type} {k c d : ℕ}
abbrev ExternalMsg (k h : ℕ) (Z : Type) := Z → Word k → Word h
abbrev ExternalOut (k h : ℕ) (Z : Type) := Pick k → Z → Word k → Word h → Bool

def physicalLaw (mask : Word k → Z) (own other : Word k → Word k) (L : ExternalMsg k c Z) :=
  ∀ w x y z : Word k, own x = own y → own y = own z → ∀ t : Fin c,
    L (mask (triW x y z)) (other w) t = triW (L (mask x) (other w)) (L (mask y) (other w)) (L (mask z) (other w)) t

open Classical in
def protocolLoss (res : Pick k → Word k → Word k → Bool) (good : Pick k → Word k → Word k → Prop) : ℕ :=
  ∑ e ∈ (univ.filter (fun e : Pick k => e.1 < e.2)),
    (univ.filter (fun xy : Word k × Word k => ¬(res e xy.1 xy.2 = true ↔ good e xy.1 xy.2))).card

theorem loss_eq {good : Pick k → Word k → Word k → Prop} (hg : ∀ e x y, good e x y ↔ truth e x y=true)
    (res : Pick k → Word k → Word k → Bool) : protocolLoss res good = orderedSum (fun e => ∑ x, ∑ y, gap (res e x y) (truth e x y)) := by
  classical
  unfold protocolLoss orderedSum
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  by_cases h : i<j
  · simp only [h,ite_true,card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    rw [hg]
    cases res (i,j) x y <;> cases truth (i,j) x y <;> simp [gap]
  · simp [h]

def possible (lin : Bool) (a : ℕ) (X Y : Word k → Z) (good : Pick k → Word k → Word k → Prop)
    (c d err : ℕ) :=
  ∃ (L : ExternalMsg k c Z) (R : ExternalMsg k d Z) (p : ExternalOut k d Z) (q : ExternalOut k c Z),
    (lin=true → physicalLaw X (back a) (front a) L ∧ physicalLaw Y (front a) (back a) R) ∧
    err = protocolLoss (fun e x y => p e (X x) (front a y) (R (Y y) (back a x)) ^^
        q e (Y y) (back a x) (L (X x) (front a y))) good

theorem law_iff (mask : Word k → Z) (own other : Word k → Word k) (L : ExternalMsg k c Z) :
    physicalLaw mask own other L ↔ fiberLaw own other (fun x => L (mask x)) := by
  constructor
  · intro h w x y z h1 h2; funext t; exact h w x y z h1 h2 t
  · intro h w x y z h1 h2 t; exact congrFun (h w x y z h1 h2) t

theorem transfer (a : ℕ) {X Y : Word k → Z} (hx : Function.Injective X) (hy : Function.Injective Y)
    {good : Pick k → Word k → Word k → Prop} (hg : ∀ e x y, good e x y ↔ truth e x y=true)
    {lin : Bool} {err : ℕ} (h : optimum lin a k c d err) :
    possible lin a X Y good c d err ∧ ∀ z, possible lin a X Y good c d z → err ≤ z := by
  classical
  obtain ⟨⟨L,R,p,q,hl,hr⟩,lower⟩ := h
  have lx (x : Word k) : Function.invFun X (X x) = x := Function.leftInverse_invFun hx x
  have ly (y : Word k) : Function.invFun Y (Y y) = y := Function.leftInverse_invFun hy y
  constructor
  · refine ⟨fun t => L (Function.invFun X t),fun t => R (Function.invFun Y t),
      fun e t => p e (Function.invFun X t),fun e t => q e (Function.invFun Y t),?_,?_⟩
    · intro hlin; simp only [law_iff]; simpa only [lx,ly] using hl hlin
    · rw [loss_eq hg,hr]
      apply congrArg orderedSum; funext e
      unfold losses; apply sum_congr (by ext; simp); intro x hx'
      apply sum_congr (by ext; simp); intro y hy'
      simp only [result,lx,ly]
  · rintro z ⟨L,R,p,q,allow,eq⟩
    rw [eq,loss_eq hg]
    apply lower (fun x => L (X x)) (fun y => R (Y y)) (fun e x => p e (X x)) (fun e y => q e (Y y))
    intro hlin; simpa only [←law_iff] using allow hlin
end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset

def affineCost (n c : ℕ) := 2^(n-1)*(n-c)
def affineBest (n c : ℕ) := ∃ e : Word n → Word c, admissible true e ∧ scatter e = affineCost n c ∧
    ∀ g : Word n → Word c, admissible true g → scatter e ≤ scatter g

theorem affine_optimum (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (h1 : affineBest a c) (h2 : affineBest b d) :
    optimum true a (a+b) c d (4^(a+b-1)*(a-c)*(b-d)) := by
  obtain ⟨e,he,ce,oe⟩ := h1
  obtain ⟨f,hf,cf,of'⟩ := h2
  have h := from_codes true e f he hf oe of'
  rw [ce,cf] at h
  convert h using 1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [affineCost,Nat.succ_eq_add_one,show a+1+(b+1)-1 = a+b+1 by omega, Nat.add_sub_cancel]
  rw [show 4=(2:ℕ)*2 from rfl,mul_pow]
  simp only [pow_add,pow_one]
  ring
end
end SwapErrors

namespace SwapErrors
noncomputable section
open Finset
theorem suppliedQ (j h : ℕ) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     sInf (Set.range (fun z : (Word j → Word h) × (Word h → Word j) =>
       ∑ x : Word j, (univ.filter (fun i : Fin j => x i ≠ z.2 (z.1 x) i)).card))) = Q j h := by
  apply congrArg sInf
  apply congrArg Set.range
  funext z
  apply sum_congr (by ext; simp); intro x hx
  apply congrArg Finset.card
  ext i; simp

theorem suppliedLimit {k : ℕ} (res : Pick k → Word k → Word k → Bool)
    (G : Pick k → Word k → Word k → Prop) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     ∑ e ∈ univ.filter (fun e : Pick k => e.1<e.2),
       (univ.filter (fun xy : Word k × Word k => ¬(res e xy.1 xy.2=true ↔ G e xy.1 xy.2))).card) =
      protocolLoss res G := by
  classical
  apply sum_congr (by ext; simp); intro e he
  apply congrArg Finset.card
  ext xy; simp

theorem decideSame (p : Prop) (a b : Decidable p) : @decide p a = @decide p b :=
  congrArg (@decide p) (Subsingleton.elim _ _)

end
end SwapErrors

namespace Quantization

open Finset

def weight {j : ℕ} (x : Fin j → Bool) : ℕ := ∑ i, (x i).toNat

theorem weight_filter {j : ℕ} (x : Fin j → Bool) :
    weight x = (univ.filter (fun i => x i = true)).card := by
  calc
    _ = ∑ i, (if x i = true then 1 else 0 : ℕ) :=
      sum_congr rfl (fun i _ => by cases x i <;> rfl)
    _ = _ := by simpa only [Nat.cast_id] using
      (sum_boole (R := ℕ) (fun i => x i = true) univ)

theorem weight_le {j : ℕ} (x : Fin j → Bool) : weight x ≤ j := by
  rw [weight_filter]
  calc
    _ ≤ (univ : Finset (Fin j)).card := card_filter_le _ _
    _ = j := by simp

private noncomputable def bitsFinset (j : ℕ) : (Fin j → Bool) ≃ Finset (Fin j) where
  toFun x := univ.filter (fun i => x i = true)
  invFun s i := decide (i ∈ s)
  left_inv x := by
    funext i
    simp
  right_inv s := by ext i; simp

private theorem count_weight (j w : ℕ) :
    (univ.filter (fun x : Fin j → Bool => weight x = w)).card = Nat.choose j w := by
  classical
  have eq : (univ.filter (fun x : Fin j → Bool => weight x = w)).map
      (bitsFinset j).toEmbedding = (univ : Finset (Fin j)).powersetCard w := by
    ext s
    rw [mem_map, mem_powersetCard]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨subset_univ _, (weight_filter x).symm.trans (mem_filter.mp hx).2⟩
    · rintro ⟨_, hs⟩
      let x := (bitsFinset j).symm s
      have image : bitsFinset j x = s := (bitsFinset j).apply_symm_apply _
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, image⟩
      rw [weight_filter]
      exact (congrArg Finset.card image).trans hs
  rw [← card_map (bitsFinset j).toEmbedding, eq, card_powersetCard, card_univ, Fintype.card_fin]

private def spin (b : Bool) : ℤ := if b then 1 else -1

private def majority (j w : ℕ) : ℤ := if j ≤ 2 * w then 1 else -1

private theorem sum_spin {j : ℕ} (x : Fin j → Bool) :
    (∑ i, spin (x i)) = 2 * (weight x : ℤ) - j := by
  have exact_spin (b : Bool) : spin b = 2 * (b.toNat : ℤ) - 1 := by cases b <;> decide
  simp only [exact_spin, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, weight, Nat.cast_sum]

private theorem distance_gap {j w : ℕ} (hw : w ≤ j) :
    (j : ℤ) - 2 * (min w (j-w) : ℕ) = majority j w * (2 * (w : ℤ) - j) := by
  by_cases h : j ≤ 2*w
  · rw [min_eq_right (show j-w ≤ w by omega), Nat.cast_sub hw, majority, ite_eq_left h]
    ring
  · rw [min_eq_left (show w ≤ j-w by omega), majority, ite_eq_right h]
    ring

private theorem weight_insert {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Fin n → Bool) :
    weight (i.insertNth b x) = b.toNat + weight x := by
  unfold weight
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem majority_step (n w : ℕ) :
    majority (n+1) (1+w) - majority (n+1) w = if w = n/2 then 2 else 0 := by
  unfold majority
  split_ifs <;> omega

private theorem coordinate_gap (n : ℕ) (i : Fin (n+1)) :
    (∑ x : Fin (n+1) → Bool, majority (n+1) (weight x) * spin (x i)) =
      2 * (Nat.choose n (n/2) : ℤ) := by
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) := Fin.insertNthEquiv (fun _ => Bool) i
  calc
    _ = ∑ p : Bool × (Fin n → Bool), majority (n+1) (weight (e p)) * spin (e p i) :=
      (Equiv.sum_comp e _).symm
    _ = ∑ x : Fin n → Bool, (majority (n+1) (1 + weight x) - majority (n+1) (weight x)) := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro x _
      simp [e, Fin.insertNthEquiv_apply, weight_insert, spin, Fintype.univ_bool, sub_eq_add_neg, add_comm]
    _ = ∑ x : Fin n → Bool, if weight x = n/2 then (2 : ℤ) else 0 := by
      exact sum_congr rfl (fun x _ => majority_step n (weight x))
    _ = _ := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, count_weight]
      ring

theorem antipodal_count (j : ℕ) (hj : 0 < j) :
    (∑ x : Fin j → Bool, min (weight x) (j - weight x)) +
      j * Nat.choose (j-1) ((j-1)/2) = j * 2^(j-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let j := n + 1
  have hsum : (∑ x : Fin j → Bool, ((j : ℤ) - 2 * (min (weight x) (j - weight x) : ℕ))) =
      (j : ℤ) * (2 * (Nat.choose n (n/2) : ℤ)) := by
    calc
      _ = ∑ x : Fin j → Bool, ∑ i : Fin j, majority j (weight x) * spin (x i) := by
        apply sum_congr rfl
        intro x _
        rw [distance_gap (weight_le x), ← sum_spin, mul_sum]
      _ = ∑ i : Fin j, ∑ x : Fin j → Bool, majority j (weight x) * spin (x i) := sum_comm
      _ = _ := by simp only [j, coordinate_gap, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bits_card : Fintype.card (Fin j → Bool) = 2^j := by simp
  simp only [sum_sub_distrib, sum_const, card_univ, bits_card, nsmul_eq_mul,
    ← mul_sum, ← Nat.cast_sum, j, pow_succ] at hsum
  change (∑ x : Fin (n+1) → Bool, min (weight x) (n+1 - weight x)) +
    (n+1) * Nat.choose n (n/2) = (n+1) * 2^n
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add, Nat.cast_mul] at hsum ⊢
  norm_num only [Nat.cast_ofNat] at hsum ⊢
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination -hsum

end Quantization

namespace Quantization

open Finset

abbrev Cube (j : ℕ) := Fin j → Bool

def cost {j : ℕ} (u v : Cube j) : ℕ :=
  ∑ x : Cube j, min (hammingDist x u) (hammingDist x v)

private def mismatch (a b : Bool) : ℕ := if a = b then 0 else 1

private def offDist {j : ℕ} (i : Fin j) (x y : Cube j) : ℕ :=
  ∑ p ∈ univ.erase i, mismatch (x p) (y p)

private theorem dist_split {j : ℕ} (i : Fin j) (x y : Cube j) :
    hammingDist x y = offDist i x y + mismatch (x i) (y i) := by
  calc
    _ = ∑ p, mismatch (x p) (y p) := by
      simpa only [hammingDist, mismatch, ite_not, Nat.cast_id] using
        (sum_boole (R := ℕ) (fun p => x p ≠ y p) univ).symm
    _ = _ := (sum_erase_add _ _ (mem_univ i)).symm

private def flipAt {j : ℕ} (i : Fin j) (x : Cube j) : Cube j :=
  Function.update x i (!(x i))

private theorem flipAt_same {j : ℕ} (i : Fin j) (x : Cube j) :
    flipAt i x i = !(x i) := Function.update_self i _ _

private theorem flipAt_other {j : ℕ} (i : Fin j) (x : Cube j) {p : Fin j} (h : p ≠ i) :
    flipAt i x p = x p := Function.update_of_ne h _ _

private theorem flipAt_flipAt {j : ℕ} (i : Fin j) (x : Cube j) :
    flipAt i (flipAt i x) = x := by
  funext p
  by_cases h : p = i
  · subst p
    simp only [flipAt_same, Bool.not_not]
  · rw [flipAt_other i _ h, flipAt_other i _ h]

private theorem offDist_left {j : ℕ} (i : Fin j) (x y : Cube j) :
    offDist i (flipAt i x) y = offDist i x y := by
  exact sum_congr rfl (fun p hp => by rw [flipAt_other i _ (mem_erase.mp hp).1])

private theorem offDist_right {j : ℕ} (i : Fin j) (x y : Cube j) :
    offDist i x (flipAt i y) = offDist i x y := by
  exact sum_congr rfl (fun p hp => by rw [flipAt_other i _ (mem_erase.mp hp).1])

private theorem min_pair (u v : ℕ) (a b : Bool) :
    min (u + mismatch a b) (v + mismatch a (!b)) +
        min (u + mismatch (!a) b) (v + mismatch (!a) (!b)) ≤
      min (u + mismatch a b) (v + mismatch a b) +
        min (u + mismatch (!a) b) (v + mismatch (!a) b) := by
  cases a <;> cases b <;> simp [mismatch] <;> omega

private theorem improve {j : ℕ} (i : Fin j) (u v : Cube j) (same : v i = u i) :
    cost u (flipAt i v) ≤ cost u v := by
  let e : Equiv.Perm (Cube j) := ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩
  let opt (w x : Cube j) := min (hammingDist x u) (hammingDist x w)
  have bound (x : Cube j) : opt (flipAt i v) x + opt (flipAt i v) (e x) ≤
      opt v x + opt v (e x) := by
    change opt (flipAt i v) x + opt (flipAt i v) (flipAt i x) ≤
      opt v x + opt v (flipAt i x)
    simp only [opt, dist_split i, offDist_left, offDist_right, flipAt_same, same]
    exact min_pair (offDist i x u) (offDist i x v) (x i) (u i)
  have sums := sum_le_sum (s := (univ : Finset (Cube j))) (fun x _ => bound x)
  simp only [sum_add_distrib, Equiv.sum_comp e] at sums
  change cost u (flipAt i v) + cost u (flipAt i v) ≤ cost u v + cost u v at sums
  omega

private theorem complement_bit (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem complement_optimal {j : ℕ} (u v : Cube j) :
    cost u (fun i => !(u i)) ≤ cost u v := by
  classical
  have finish (s : Finset (Fin j)) :
      ∀ w : Cube j, (∀ i ∉ s, w i ≠ u i) → cost u (fun i => !(u i)) ≤ cost u w := by
    induction s using Finset.induction_on with
    | empty =>
      intro w h
      have e : w = fun i => !(u i) := funext fun i => (complement_bit _ _).mp (h i (by simp))
      rw [e]
    | @insert i s hi ih =>
      intro w known
      by_cases same : w i = u i
      · refine (ih (flipAt i w) ?_).trans (improve i u w same)
        intro p hp
        by_cases hp' : p = i
        · subst p
          rw [flipAt_same, same]
          cases u i <;> decide
        · rw [flipAt_other i _ hp']
          exact known p (by simp [hp, hp'])
      · apply ih w
        intro p hp
        by_cases hp' : p = i
        · simpa [hp'] using same
        · exact known p (by simp [hp, hp'])
  exact finish univ v (by simp)

theorem constant_optimal {j : ℕ} (u v : Cube j) :
    cost (fun _ : Fin j => false) (fun _ => true) ≤ cost u v := by
  let tr (x : Cube j) : Cube j := fun i => Bool.xor (x i) (u i)
  have invol : Function.Involutive tr := by
    intro x
    funext i
    simp [tr]
  let e : Equiv.Perm (Cube j) := ⟨tr,tr,invol,invol⟩
  have dist0 (x : Cube j) : hammingDist (e x) (fun _ => false) = hammingDist x u := by
    unfold hammingDist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    change Bool.xor (x i) (u i) ≠ false ↔ x i ≠ u i
    cases x i <;> cases u i <;> decide
  have dist1 (x : Cube j) : hammingDist (e x) (fun _ => true) =
      hammingDist x (fun i => !(u i)) := by
    unfold hammingDist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    change Bool.xor (x i) (u i) ≠ true ↔ x i ≠ !(u i)
    cases x i <;> cases u i <;> decide
  have eq : cost (fun _ : Fin j => false) (fun _ => true) = cost u (fun i => !(u i)) := by
    unfold cost
    rw [← Equiv.sum_comp e (fun x => min (hammingDist x (fun _ => false))
      (hammingDist x (fun _ => true)))]
    simp only [dist0, dist1]
  rw [eq]
  exact complement_optimal u v

end Quantization

namespace Quantization

open Finset

private abbrev OneBitCode (j : ℕ) := ((Cube j) → Cube 1) × (Cube 1 → Cube j)

private def codeDistortion {j : ℕ} (z : OneBitCode j) : ℕ :=
  ∑ x : Cube j, hammingDist x (z.2 (z.1 x))

private theorem one_bit_inf (j : ℕ) :
    sInf (Set.range (@codeDistortion j)) = cost (fun _ : Fin j => false) (fun _ => true) := by
  let f : Cube j := fun _ => false
  let t : Cube j := fun _ => true
  let enc (x : Cube j) : Cube 1 := fun _ => decide (hammingDist x t < hammingDist x f)
  let dec (c : Cube 1) : Cube j := fun _ => c 0
  have achieved : codeDistortion (enc,dec) = cost f t := by
    unfold codeDistortion cost
    apply sum_congr rfl
    intro x _
    change hammingDist x (fun _ => decide (hammingDist x t < hammingDist x f)) =
      min (hammingDist x f) (hammingDist x t)
    by_cases h : hammingDist x t < hammingDist x f
    · rw [decide_eq_true h]
      exact (min_eq_right h.le).symm
    · rw [decide_eq_false h]
      exact (min_eq_left (le_of_not_gt h)).symm
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨(enc,dec), achieved⟩) ?_
  have ne : (Set.range (@codeDistortion j)).Nonempty :=
    ⟨_, Set.mem_range_self (enc,dec)⟩
  apply le_csInf ne
  rintro _ ⟨z,rfl⟩
  let u := z.2 (fun _ => false)
  let v := z.2 (fun _ => true)
  apply (constant_optimal u v).trans
  apply sum_le_sum
  intro x _
  have same : z.1 x = fun _ => z.1 x 0 := by
    funext i
    exact congrArg (z.1 x) (Subsingleton.elim i 0)
  rw [same]
  cases h : z.1 x 0
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem dist_false {j : ℕ} (x : Cube j) :
    hammingDist x (fun _ => false) = weight x := by
  rw [hammingDist, weight_filter]
  congr 1
  ext i
  cases x i <;> simp

private theorem dist_true {j : ℕ} (x : Cube j) :
    hammingDist x (fun _ => true) = j - weight x := by
  rw [hammingDist, weight_filter]
  have counts := card_filter_add_card_filter_not (s := (univ : Finset (Fin j)))
    (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at counts
  apply Nat.eq_sub_of_add_eq
  simpa only [Nat.add_comm] using counts

theorem one_bit_formula (j : ℕ) (hj : 0 < j) :
    (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
     sInf (Set.range (fun z : ((Fin j → Bool) → (Fin 1 → Bool)) ×
                              ((Fin 1 → Bool) → (Fin j → Bool)) =>
       ∑ x : Fin j → Bool, (Finset.univ.filter
         (fun i : Fin j => x i ≠ z.2 (z.1 x) i)).card))) +
       j * Nat.choose (j-1) ((j-1)/2) = j * 2^(j-1) := by
  have distortion_eq :
      (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
       (fun z : OneBitCode j => ∑ x : Fin j → Bool,
         (univ.filter (fun i : Fin j => x i ≠ z.2 (z.1 x) i)).card)) =
          @codeDistortion j := by
    funext z
    unfold codeDistortion
    refine Finset.sum_congr (by ext x; simp) (fun x _ => ?_)
    unfold hammingDist
    exact congrArg Finset.card
      (filter_congr_decidable univ (fun i : Fin j => x i ≠ z.2 (z.1 x) i)
        (fun _ => Classical.propDecidable _))
  rw [distortion_eq, one_bit_inf j]
  simpa only [cost, dist_false, dist_true] using antipodal_count j hj

end Quantization

namespace SwapErrors
open Finset

private def determined {n c : ℕ} (e : Word n → Word c) (i : Fin n) : Prop :=
  ∀ x y, e x = e y → x i = y i

open Classical in
private noncomputable def fixedCoords {n c : ℕ} (e : Word n → Word c) : Finset (Fin n) :=
  univ.filter (determined e)

private theorem mem_fixedCoords {n c : ℕ} (e : Word n → Word c) (i : Fin n) :
    i ∈ fixedCoords e ↔ determined e i := by
  classical
  simp [fixedCoords]

private theorem fixedCoords_le {n c : ℕ} (e : Word n → Word c) : (fixedCoords e).card ≤ c := by
  classical
  let extend (bits : (↥(fixedCoords e)) → Bool) (i : Fin n) :=
    if h : i ∈ fixedCoords e then bits ⟨i, h⟩ else false
  have inj : Function.Injective (fun bits => e (extend bits)) := by
    intro p q h
    funext i
    have eq := (mem_fixedCoords e i.val).mp i.property (extend p) (extend q) h
    simpa only [extend, dite_eq_left i.property, Subtype.eta] using eq
  have cards := Fintype.card_le_of_injective _ inj
  have powers : (2:ℕ)^(fixedCoords e).card ≤ 2^c := by simpa [Word] using cards
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp powers

private theorem minor_twice {n c : ℕ} (e : Word n → Word c)
    (law : ∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)) (i : Fin n) (m : Word c) :
    2 * minor (fiber e m) (fun x => x i) =
      if i ∈ fixedCoords e then 0 else (fiber e m).card := by
  classical
  let s := fiber e m
  by_cases fixed : i ∈ fixedCoords e
  · rw [ite_eq_left fixed]
    by_cases h : s.Nonempty
    · obtain ⟨x,hx⟩ := h
      have fixed' := (mem_fixedCoords e i).mp fixed
      have allEq (y : Word n) (hy : y ∈ s) : y i = x i :=
        fixed' y x ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
      have dz : dist s (fun y => y i) (fun _ => x i) = 0 := by
        unfold dist
        apply sum_eq_zero
        intro y hy
        simp [gap, allEq y hy]
      have mz : minor s (fun y => y i) = 0 :=
        Nat.eq_zero_of_le_zero <| (minor_le s (fun y => y i) (x i)).trans_eq dz
      change 2 * minor s (fun y => y i) = 0
      rw [mz, Nat.mul_zero]
    · have no : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      change 2 * minor s (fun x => x i) = 0
      simp [no, minor, dist]
  · rw [ite_eq_right fixed]
    have varies : ¬ determined e i := fun h => fixed ((mem_fixedCoords e i).mpr h)
    unfold determined at varies
    push Not at varies
    obtain ⟨u,v,same,cross⟩ := varies
    let tr (z : Word n) := triW z u v
    have inv : Function.Involutive tr := by
      intro z
      funext t
      change ((z t ^^ u t ^^ v t) ^^ u t ^^ v t) = z t
      cases z t <;> cases u t <;> cases v t <;> decide
    let em : Equiv.Perm (Word n) := ⟨tr,tr,inv,inv⟩
    have image (z : Word n) : e (tr z) = e z := by
      unfold tr
      rw [law, same]
      funext t
      simp [triW]
    have cross_apply (z : Word n) : tr z i = !(z i) := by
      change (z i ^^ u i ^^ v i) = !(z i)
      cases z i <;> cases hu : u i <;> cases hv : v i <;> simp_all
    have map_s : s.map em.toEmbedding = s := by
      ext z
      constructor
      · rintro hz
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
        exact mem_filter.mpr ⟨mem_univ _, (image x).trans (mem_filter.mp hx).2⟩
      · intro hz
        exact mem_map.mpr
          ⟨tr z, mem_filter.mpr ⟨mem_univ _, (image z).trans (mem_filter.mp hz).2⟩, inv z⟩
    have balance : dist s (fun z => z i) (fun _ => false) =
        dist s (fun z => z i) (fun _ => true) := by
      calc
        _ = ∑ z ∈ s.map em.toEmbedding, gap (z i) false := by rw [map_s]; rfl
        _ = ∑ z ∈ s, gap (tr z i) false := sum_map _ _ _
        _ = _ := by
          apply sum_congr rfl
          intro z _
          rw [cross_apply]
          change gap (!(z i)) false = gap (z i) true
          cases z i <;> decide
    have total : dist s (fun z => z i) (fun _ => false) +
        dist s (fun z => z i) (fun _ => true) = s.card := by
      unfold dist
      rw [← sum_add_distrib]
      calc
        _ = ∑ _z ∈ s, (1:ℕ) := by
          apply sum_congr rfl
          intro z _
          change gap (z i) false + gap (z i) true = 1
          cases z i <;> decide
        _ = _ := by simp
    change 2 * minor s (fun x => x i) = s.card
    rw [minor, balance, min_self]
    omega

private theorem coordinate_scatter {n c : ℕ} (hn : 0 < n) (e : Word n → Word c)
    (law : ∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)) (i : Fin n) :
    (∑ m : Word c, minor (fiber e m) (fun x => x i)) =
      if i ∈ fixedCoords e then 0 else 2^(n-1) := by
  have sumcard : (∑ m : Word c, (fiber e m).card) = 2^n := by
    simpa [Word] using (by_fiber e (fun (_ : Word c) (_ : Word n) => (1:ℕ)))
  have doubled : 2 * (∑ m : Word c, minor (fiber e m) (fun x => x i)) =
      ∑ m : Word c, if i ∈ fixedCoords e then 0 else (fiber e m).card := by
    rw [mul_sum]
    exact sum_congr rfl (fun m _ => minor_twice e law i m)
  have power : (2:ℕ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = n-1+1 by omega]
    rw [pow_succ]
  by_cases h : i ∈ fixedCoords e
  · simp only [h, ite_true, sum_const_zero] at doubled ⊢
    omega
  · simp only [h, ite_false, sumcard, power] at doubled ⊢
    omega

private theorem affine_scatter_eq {n c : ℕ} (hn : 0 < n) (e : Word n → Word c)
    (law : ∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)) :
    scatter e = 2^(n-1) * (n-(fixedCoords e).card) := by
  unfold scatter
  simp_rw [coordinate_scatter hn e law]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, Nat.mul_comm]
  congr 1
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => i ∈ fixedCoords e)
  apply Nat.eq_sub_of_add_eq
  simpa [Finset.filter_mem_eq_inter, Nat.add_comm] using total

theorem affine_scatter_lower {n c : ℕ} (hn : 0 < n) (e : Word n → Word c)
    (law : ∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)) :
    2^(n-1)*(n-c) ≤ scatter e := by
  rw [affine_scatter_eq hn e law]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (fixedCoords_le e) n)

private def project (n c : ℕ) (x : Word n) (i : Fin c) : Bool :=
  if h : i.val < n then x ⟨i.val,h⟩ else false

private theorem project_law (n c : ℕ) (x y z : Word n) :
    project n c (triW x y z) = triW (project n c x) (project n c y) (project n c z) := by
  funext i
  by_cases h : i.val < n <;> simp [project, triW, h]

private theorem project_fixed {n c : ℕ} (i : Fin n) :
    i ∈ fixedCoords (project n c) ↔ i.val < c := by
  rw [mem_fixedCoords]
  constructor
  · intro fixed
    by_contra! hi
    let u : Word n := fun _ => false
    let v : Word n := fun j => decide (j = i)
    have same : project n c u = project n c v := by
      funext j
      by_cases hj : j.val < n
      · have different : (⟨j.val,hj⟩ : Fin n) ≠ i := by
          intro h
          have e : j.val = i.val := congrArg Fin.val h
          have hjlt := j.isLt
          omega
        simp [project, u, v, hj, different]
      · simp [project, hj]
    simpa [u,v] using fixed u v same
  · intro h x y same
    have loc := congrFun same (⟨i.val,h⟩ : Fin c)
    simpa only [project, dite_eq_left i.isLt, Fin.eta] using loc

private theorem project_card (n c : ℕ) : (fixedCoords (project n c)).card = min n c := by
  classical
  have shape : fixedCoords (project n c) = univ.filter (fun i : Fin n => i.val < c) := by
    ext i
    simp [project_fixed]
  let e : {i : Fin n // i.val < c} ≃ Fin (min n c) := {
    toFun i := ⟨i.val.val, lt_min i.val.isLt i.property⟩
    invFun i := ⟨⟨i.val, i.isLt.trans_le (min_le_left _ _)⟩,
      i.isLt.trans_le (min_le_right _ _)⟩
    left_inv i := Subtype.ext (Fin.ext rfl)
    right_inv i := Fin.ext rfl
  }
  rw [shape, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

theorem projection_scatter (n c : ℕ) (hn : 0 < n) :
    ∃ e : Word n → Word c,
      (∀ x y z, e (triW x y z) = triW (e x) (e y) (e z)) ∧
      scatter e = 2^(n-1)*(n-c) := by
  refine ⟨project n c, project_law n c, ?_⟩
  rw [affine_scatter_eq hn _ (project_law n c), project_card]
  congr 1
  omega

end SwapErrors

end PEqualNP.Outside.L_lib_3275_aux

open PEqualNP.Outside.L_lib_3275_aux PEqualNP.Outside.L_lib_3275_aux.SwapErrors in
theorem PEqualNP.Outside.L_lib_3275 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ k : ℕ, 2 ≤ k → 24*k+16 ≤ n →
    let I := Fin k
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun i : I => x i = true ∧ y i = true)).card % 2) = 1)
    ∃ (X Y : W → Finset E) (C : Equiv.Perm I → Finset E),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y π, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C π) ∧ Disjoint (Y y) (C π)) ∧
      (∀ i j : I, let D := C (Equiv.swap i j)
                  (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      (∀ π x y, let D := X x ∪ Y y ∪ C π
                D ∈ F ∧ (good D ↔ dot x (fun i => y (π i)) = true)) ∧
      let Q := fun (j h : ℕ) =>
        sInf (Set.range (fun z : ((Fin j → Bool) → (Fin h → Bool)) ×
                                   ((Fin h → Bool) → (Fin j → Bool)) =>
          ∑ x : Fin j → Bool, (Finset.univ.filter (fun i : Fin j => x i ≠ z.2 (z.1 x) i)).card))
      (∀ j : ℕ, 0 < j → Q j 1 + j*Nat.choose (j-1) ((j-1)/2) = j*2^(j-1)) ∧
      ∀ a b c d : ℕ, 0 < a → 0 < b → a+b=k →
        let oldL := fun (x : W) (i : I) => decide (a ≤ i.val) && x i
        let oldR := fun (y : W) (i : I) => decide (i.val < a) && y i
        let tri := fun x y z : Bool => Bool.xor (Bool.xor x y) z
        let Msg := fun h : ℕ => Finset E → W → (Fin h → Bool)
        let affine := fun h (mask : W → Finset E) (own other : W → W) (send : Msg h) =>
          ∀ w x y z : W, own x = own y → own y = own z → ∀ t : Fin h,
            send (mask (fun i => tri (x i) (y i) (z i))) (other w) t =
              tri (send (mask x) (other w) t) (send (mask y) (other w) t)
                  (send (mask z) (other w) t)
        let DOut := fun h : ℕ => (I × I) → Finset E → W → (Fin h → Bool) → Bool
        let possible := fun (linear : Bool) (err : ℕ) =>
          ∃ (L : Msg c) (R : Msg d) (p : DOut d) (q : DOut c),
            (linear = true → affine c X oldL oldR L ∧ affine d Y oldR oldL R) ∧
            err = ∑ e ∈ (Finset.univ.filter (fun e : I × I => e.1 < e.2)),
              (Finset.univ.filter (fun xy : W × W =>
                let x := xy.1
                let y := xy.2
                let result := Bool.xor (p e (X x) (oldR y) (R (Y y) (oldL x)))
                                       (q e (Y y) (oldL x) (L (X x) (oldR y)))
                ¬ (result = true ↔ good (X x ∪ Y y ∪ C (Equiv.swap e.1 e.2))))).card
        let best := fun linear err => possible linear err ∧ ∀ z, possible linear z → err ≤ z
        best false (2^k*Q a c*Q b d) ∧ best true (4^(k-1)*(a-c)*(b-d))) := by
  classical
  intro m len n V E s l t r hs ht F good k hk fit I W rawDot
  obtain ⟨X,Y,C,hX,hY,hdis,hswap,hmodel⟩ := PermutedPaths.geometry m k fit s l t r hs ht
  have eqF : (fun x y : Fin k => Classical.propDecidable (x=y)) = instDecidableEqFin k := Subsingleton.elim _ _
  have eqE : (fun x y : Fin (2*m+1+1) × Fin (2*m+1+1) => Classical.propDecidable (x=y)) =
      (inferInstance : DecidableEq (Fin (2*m+1+1) × Fin (2*m+1+1))) := Subsingleton.elim _ _
  refine ⟨X,Y,C,hX,hY,hdis,?_,?_,?_⟩
  · dsimp only; rw [eqF,eqE]; exact hswap
  · intro π x y
    dsimp only [F,good,rawDot]
    rw [eqE]
    constructor
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact PermutedPaths.posted_path (hmodel π x y).1
    · apply (hmodel π x y).2.trans
      apply (Bool.eq_iff_iff).mp
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      apply Iff.of_eq
      apply congrArg (fun S : Finset (Fin k) => S.card % 2 = 1)
      ext i; simp
  · intro Qp
    constructor
    · exact Quantization.one_bit_formula
    · let G (e : Pick k) (x y : Word k) : Prop := by
        letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        exact SpanningPathFrame.Good s t (X x ∪ Y y ∪ C (Equiv.swap e.1 e.2))
      have hg (e : Pick k) (x y : Word k) : G e x y ↔ truth e x y=true := by
        unfold G; rw [eqF,eqE]; exact (hmodel (Equiv.swap e.1 e.2) x y).2
      intro a b c d ha hb hab
      subst k
      intro ol or' tr msg law out pos best
      have aff (n c : ℕ) (hn : 0<n) : affineBest n c := by
        obtain ⟨e,he,ce⟩ := projection_scatter n c hn
        exact ⟨e,fun _ => he,ce,fun g hg => ce.trans_le (affine_scatter_lower hn g (hg rfl))⟩
      have qe (j h : ℕ) : Qp j h = Q j h := suppliedQ j h
      have bl : ol = back a := by
        funext w i; exact congrArg (fun t => t && w i) (decideSame _ _ _)
      have fr : or' = front a := by
        funext w i; exact congrArg (fun t => t && w i) (decideSame _ _ _)
      have pe (lin : Bool) (err : ℕ) : pos lin err ↔ possible lin a X Y G c d err := by
        unfold pos
        rw [bl,fr]
        apply exists_congr; intro L; apply exists_congr; intro R
        apply exists_congr; intro p; apply exists_congr; intro q
        apply and_congr_right; intro _
        apply Iff.of_eq; apply congrArg (err = ·)
        exact suppliedLimit (fun e x y => p e (X x) (front a y) (R (Y y) (back a x)) ^^ q e (Y y) (back a x) (L (X x) (front a y))) G
      have be (lin : Bool) (err : ℕ) :
          best lin err ↔ possible lin a X Y G c d err ∧ ∀ z, possible lin a X Y G c d z → err ≤ z := by
        simp only [best,pe]
      rw [be,be,qe,qe]
      exact ⟨transfer a hX hY hg (unbounded_optimum a b c d),
        transfer a hX hY hg (affine_optimum a b c d ha hb (aff a c ha) (aff b d hb))⟩
