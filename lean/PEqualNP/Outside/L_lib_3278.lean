import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3278_aux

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

abbrev Site (n : ℕ) := Fin n × Bit
abbrev Edge (n : ℕ) := Site n × Site n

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

theorem fixed_path {len : ℕ} (h : Pos len → Pos len) (hi : Function.Injective h)
    (hh : ∀ j, h (j,0) = (j,0)) (he : ∀ z, Adj (h (before z)) (h (after z))) :
    ∀ p, h p = p := by
  rintro ⟨j,i⟩
  have point : ∀ t (ht : t ≤ len), h (j,⟨t,by omega⟩) = (j,⟨t,by omega⟩) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero => exact hh j
      | succ q =>
        let z : Step len := (j,⟨q,by omega⟩)
        have hq : h (before z) = before z := ih q (by omega) (by omega)
        have ha := he z
        rw [hq] at ha
        let w := h (after z)
        change j = w.1 ∧ (q+1 = w.2.val ∨ w.2.val+1 = q) at ha
        change w = (j,⟨q+1,by omega⟩)
        refine Prod.ext ha.1.symm (Fin.ext ?_)
        change w.2.val = q+1
        rcases ha.2 with hfor | hback
        · omega
        · cases q with
          | zero => omega
          | succ r =>
            let v : Pos len := (j,⟨r,by omega⟩)
            have hv : h v = v := ih r (by omega) (by omega)
            have heq : w = v := Prod.ext ha.1.symm (Fin.ext (by change w.2.val = r; omega))
            have bad := hi (heq.trans hv.symm)
            have := congrArg (fun a : Pos len => a.2.val) bad
            change r+1+1 = r at this
            omega
  exact point i.val (by omega)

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

theorem traversal_unique {n len : ℕ} (D : Finset (E n)) (f g : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) (hg : Traverses D g)
    (hh : ∀ j, g (j,0) = f (j,0)) : g = f := by
  let h := g.trans f.symm
  have keep := fixed_path h h.injective (fun j => by simp [h,hh]) (fun z => by
    obtain ⟨e,he,j⟩ := hg z
    have hv := all_edges D f hc hf e he
    rcases j with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [h, Equiv.trans_apply, a, b] using hv
    · simpa only [h, Equiv.trans_apply, a, b] using adj_comm.1 hv)
  apply Equiv.ext
  intro p
  simpa [h] using congrArg f (keep p)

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

theorem labels_card {m : ℕ} (s l t r : Fin (2*m+1+1)) (hsl : s ≠ l) (htr : t ≠ r) :
    Nat.card (Labels s l t r hsl htr) = 2*((2*m+1+1-2).factorial)^2 := by
  have hc : Fintype.card (Row m) = Fintype.card (Fin (2*m+1+1)) := by
    simp [Row, Fintype.card_prod]
    omega
  rw [Nat.card_prod,Nat.card_prod, label_card _ _ hc,label_card _ _ hc,hc]
  simp [pow_two]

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

theorem turn_inj {b c : Bool} (h : turn b 0 = turn c 0) : b = c := by
  revert h
  cases b <;> cases c <;> decide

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

theorem walk_injective {m : ℕ} {s l t r : Fin (2*m+1+1)} {hsl : s ≠ l} {htr : t ≠ r} :
    Function.Injective (@walk m s l t r hsl htr) := by
  rintro ⟨b,L,R⟩ ⟨c,L',R'⟩ h
  have terminal := congrArg (fun f : Walk m => f (0,Fin.last (2*m+1))) h
  rw [walk_end,walk_end] at terminal
  have hb : b = c := turn_inj ((terminals t r htr).injective (Sum.inr.inj terminal))
  subst c
  have hL : L = L' := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have := congrArg (fun f : Walk m => f (splitPos m (.inl z))) h
    simpa only [walk_left,Sum.inl.injEq] using this
  have hR : R = R' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j,q⟩
    have := congrArg (fun f : Walk m => f (splitPos m (.inr (turn b j,q)))) h
    simpa only [walk_right,turn_twice,Sum.inr.injEq] using this
  rw [hL,hR]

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

theorem sides_of_traversal {m : ℕ} (D : Finset (E (2*m+1+1))) (f : Walk m)
    (hf : Traverses D f) (hh : ∀ j, (f (j,0)).isLeft = true) : Sides f := by
  rintro ⟨j,i⟩
  have side : ∀ q (hq : q ≤ 2*m+1), (f (j,⟨q,by omega⟩)).isLeft = decide (q % 2 = 0) := by
    intro q
    induction q with
    | zero => exact fun _ => hh j
    | succ q ih =>
      intro hq
      let z : Step (2*m+1) := (j,⟨q,by omega⟩)
      have hw : (f (before z)).isLeft = decide (q % 2 = 0) := ih (by omega)
      change (f (after z)).isLeft = decide ((q+1) % 2 = 0)
      obtain ⟨e,_,⟨a,b⟩ | ⟨a,b⟩⟩ := hf z <;> rw [a] at hw <;> rw [b] <;> simp at * <;> omega
  exact side i.val (by omega)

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

theorem classify {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    (f : Walk m) (b : Bool) (hf : Sides f)
    (hs : ∀ j, f (j,0) = Sum.inl (terminals s l hsl j))
    (ht : ∀ j, f (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn b j))) :
    ∃ w : Labels s l t r hsl htr, walk w = f := by
  let gL (z : Row m) := value (f (splitPos m (.inl z)))
  let gR (z : Row m) := value (f (splitPos m (.inr (turn b z.1,z.2))))
  have hl z : f (splitPos m (.inl z)) = Sum.inl (gL z) := by
    have h := hf (splitPos m (.inl z))
    change _ = decide (2*z.2.val % 2 = 0) at h
    cases e : f (splitPos m (.inl z)) with
    | inl x => simp [gL,e,value]
    | inr x => simp [e] at h
  have hr (j q) : f (splitPos m (.inr (j,q))) = Sum.inr (gR (turn b j,q)) := by
    have h := hf (splitPos m (.inr (j,q)))
    change _ = decide ((2*q.val+1) % 2 = 0) at h
    cases e : f (splitPos m (.inr (j,q))) with
    | inl x => simp [e] at h
    | inr x => simp [gR,e,value]
  have card : Fintype.card (Row m) = Fintype.card (Fin (2*m+1+1)) := by
    simp [Row,Fintype.card_prod]
    omega
  have iL : Function.Injective gL := by
    intro z z' h
    exact Sum.inl.inj ((splitPos m).injective (f.injective
      ((hl z).trans ((congrArg Sum.inl h).trans (hl z').symm))))
  have iR : Function.Injective gR := by
    rintro ⟨j,q⟩ ⟨j',q'⟩ h
    have eq : f (splitPos m (.inr (turn b j,q))) = f (splitPos m (.inr (turn b j',q'))) := by
      rw [hr,hr,turn_twice,turn_twice,h]
    have eq' := Sum.inr.inj ((splitPos m).injective (f.injective eq))
    obtain ⟨ej,eq⟩ := Prod.mk.inj eq'
    exact Prod.ext ((turn b).injective ej) eq
  let eL := Equiv.ofBijective gL ((Fintype.bijective_iff_injective_and_card _).2 ⟨iL,card⟩)
  let eR := Equiv.ofBijective gR ((Fintype.bijective_iff_injective_and_card _).2 ⟨iR,card⟩)
  have pinL j : eL (startRow m j) = terminals s l hsl j :=
    Sum.inl.inj ((hl (startRow m j)).symm.trans (hs j))
  have pinR j : eR (endRow m j) = terminals t r htr j := by
    have e := (hr (turn b j) (Fin.last m)).symm.trans (ht (turn b j))
    change gR (j,Fin.last m) = terminals t r htr j
    simpa only [turn_twice,Sum.inr.injEq] using e
  let w : Labels s l t r hsl htr := (b,⟨eL,pinL⟩,⟨eR,pinR⟩)
  refine ⟨w, Equiv.ext fun p => ?_⟩
  obtain ⟨z,rfl⟩ := (splitPos m).surjective p
  rcases z with z | ⟨j,q⟩
  · rw [walk_left]
    exact (hl z).symm
  · rw [walk_right]
    exact (hr j q).symm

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

theorem graph_bij {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r) :
    Function.Bijective (fun w : Labels s l t r hsl htr =>
      (⟨graph (walk w),graph_pair w⟩ : {D // PairPaths s l t r D})) := by
  constructor
  · intro w w' h
    have g := congrArg Subtype.val h
    change graph (walk w) = graph (walk w') at g
    obtain ⟨hc,hf⟩ := graph_spec _ (walk_sides w)
    have hf' := (graph_spec _ (walk_sides w')).2
    rw [← g] at hf'
    exact walk_injective (traversal_unique _ _ _ hc hf hf'
      (fun j => by rw [walk_start,walk_start])).symm
  · rintro ⟨D,hD⟩
    obtain ⟨hc,f,h0,h1,ht,hf⟩ := hD
    have hs (j : Fin 2) : f (j,0) = Sum.inl (terminals s l hsl j) := by
      fin_cases j <;> assumption
    have sides := sides_of_traversal D f hf fun j => by rw [hs]; rfl
    have ends : ∃ b, ∀ j, f (j,Fin.last (2*m+1)) = Sum.inr (terminals t r htr (turn b j)) := by
      rcases ht with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨false, Fin.forall_fin_two.2 ⟨a,b⟩⟩
      · exact ⟨true, Fin.forall_fin_two.2 ⟨a,b⟩⟩
    obtain ⟨b,hb⟩ := ends
    obtain ⟨w,hw⟩ := classify hsl htr f b sides hs hb
    exact ⟨w,Subtype.ext (by change graph (walk w) = D; rw [hw]; exact graph_eq D f hf hc)⟩

theorem count_paths {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    [DecidablePred (PairPaths s l t r)] :
    (univ.filter (PairPaths s l t r)).card = 2*((2*m+1+1-2).factorial)^2 := by
  classical
  have he := Equiv.ofBijective _ (graph_bij hsl htr)
  calc
    _ = Nat.card {D // PairPaths s l t r D} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    _ = _ := (Nat.card_congr he).symm.trans (labels_card s l t r hsl htr)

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

noncomputable def trueLabels {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r) :
    {w : Labels s l t r hsl htr // w.1 = true} ≃
      Label (startRow m) (terminals s l hsl) × Label (endRow m) (terminals t r htr) where
  toFun w := w.1.2
  invFun z := ⟨(true,z),rfl⟩
  left_inv := by rintro ⟨⟨b,z⟩,hb⟩; change b = true at hb; subst b; rfl
  right_inv _ := rfl

theorem balanced_paths {m : ℕ} {s l t r : Fin (2*m+1+1)} (hsl : s ≠ l) (htr : t ≠ r)
    [DecidablePred (PairPaths s l t r)] [DecidablePred (Good s t)] :
    2*((univ.filter (PairPaths s l t r)).filter (Good s t)).card =
      (univ.filter (PairPaths s l t r)).card := by
  classical
  let e := Equiv.ofBijective _ (graph_bij hsl htr)
  let es := e.subtypeEquiv (p := fun w => w.1 = true) (q := fun D => Good s t D.1)
    fun w => (good_walk w).symm
  have c1 : ((univ.filter (PairPaths s l t r)).filter (Good s t)).card =
      Nat.card {D : {D // PairPaths s l t r D} // Good s t D.1} := by
    let T := (univ.filter (PairPaths s l t r)).filter (Good s t)
    let eg : ↥T ≃ {D : {D // PairPaths s l t r D} // Good s t D.1} :=
      { toFun := fun x => ⟨⟨x.1,(mem_filter.1 (mem_filter.1 x.2).1).2⟩,(mem_filter.1 x.2).2⟩
        invFun := fun x => ⟨x.1.1,mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,x.1.2⟩,x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (show T.card = Nat.card ↥T by simp).trans (Nat.card_congr eg)
  have c2 : (univ.filter (PairPaths s l t r)).card = Nat.card (Labels s l t r hsl htr) :=
    (count_paths hsl htr).trans (labels_card s l t r hsl htr).symm
  rw [c1,c2,← Nat.card_congr es,Nat.card_congr (trueLabels hsl htr)]
  rw [Nat.card_prod (α := Bool)]
  simp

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

noncomputable def fixedEquiv : RawLabels k t h s l u r hs ht ≃ {D // PairPaths s l u r D} :=
  (frameLabels hs ht hlen x y w hp).trans (Equiv.ofBijective _ (graph_bij hs ht))

theorem fixed_graph (a : RawLabels k t h s l u r hs ht) :
    (fixedEquiv hs ht hlen x y w hp a).1 = realized hs ht w a :=
  (frame_realized hs ht hlen x y w hp a).symm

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

theorem parity_add (a b : ℕ) : parity (a+b) = xor (parity a) (parity b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih =>
    rw [← Nat.add_assoc,parity_succ,ih,parity_succ]
    cases parity a <;> cases parity b <;> decide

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

theorem clean_paths (m k : ℕ) (fit : 24*k+2 ≤ 2*m+1+1)
    (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (base : Finset (E (2*m+1+1))) (encode : Key k ↪ E (2*m+1+1)),
      (∀ z, encode z ∉ base) ∧ ∀ a : Symbol k,
        let D := base ∪ univ.image (fun z => encode (liveKey a z))
        PairPaths s l t r D ∧ (Good s t D ↔ SpanningPathWhole.parity (univ.filter (fun i => (a i).1 && (a i).2)).card = true) := by
  classical
  let h := m-12*k
  have hlen : Length k 0 (2*h+1) = 2*m+1 := by simp [Length,width,h]; omega
  obtain ⟨L,R⟩ := (SpanningPathSetup.label_inhabited (s:=s) (l:=l) (u:=t) (r:=r) (hs:=sl) (ht:=tr) hlen).some
  refine ⟨static L.1 R.1,⟨_,code_inj L.1 R.1⟩,static_clean L.1 R.1,?_⟩
  intro a
  let x := fun i => !(a i).1
  let y := fun i => (a i).2
  let w := fun i => bankWord (a i)
  have good (i) : phaseAt (w i) (0+1) = controls (x i) (y i) := word_controls _
  let labels : RawLabels k 0 h s l t r sl tr := (false,L,R)
  have real : realized sl tr w labels = static L.1 R.1 ∪ univ.image (fun z => code L.1 R.1 (liveKey a z)) := by
    simpa [realized,labels,endSwap,w] using split_graph L.1 R.1 a
  change PairPaths s l t r _ ∧ (Good s t _ ↔ _)
  simp only [Function.Embedding.coeFn_mk]
  rw [← real]
  refine ⟨(fixed_graph sl tr hlen x y w good labels ▸ (fixedEquiv sl tr hlen x y w good labels).property),?_⟩
  rw [fixed_good sl tr hlen x y w good,carry_count]
  simp [labels,x,y]

end SwitchFamily

end

end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux.SwitchFamily

open Finset SpanningPathWhole SpanningPathFrame

noncomputable section
open Classical

variable {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)

def leftBank (g : Fin 3) (z : Fin k × Bool) : Fin n :=
  L ⟨pivotLeft z.1 g 0 z.2,pivot_left_side ..⟩

def rightBank (g : Fin 3) (z : Fin k × Bool) : Fin n :=
  R ⟨pivotRight z.1 g 0 z.2,pivot_right_side ..⟩

lemma leftBank_eq {g h : Fin 3} {x y : Fin k × Bool}
    (e : leftBank L g x = leftBank L h y) : g=h ∧ x=y := by
  have d := pivotLeft_inj (k:=k) (t:=0) (pad:=pad)
    (a₁:=((x.1,g,0),x.2)) (a₂:=((y.1,h,0),y.2))
    (congrArg Subtype.val (L.injective e))
  have hd := (Prod.mk.inj d)
  have dc := Prod.mk.inj hd.1
  exact ⟨(Prod.mk.inj dc.2).1,Prod.ext dc.1 hd.2⟩

lemma rightBank_eq {g h : Fin 3} {x y : Fin k × Bool}
    (e : rightBank R g x = rightBank R h y) : g=h ∧ x=y := by
  have d := pivotRight_inj (k:=k) (t:=0) (pad:=pad)
    (a₁:=((x.1,g,0),x.2)) (a₂:=((y.1,h,0),y.2))
    (congrArg Subtype.val (R.injective e))
  have hd := (Prod.mk.inj d)
  have dc := Prod.mk.inj hd.1
  exact ⟨(Prod.mk.inj dc.2).1,Prod.ext dc.1 hd.2⟩

lemma code_pair (i : Fin k) (g : Fin 3) (a b : Bool) :
    code L R (i,g,a,b) = (leftBank L g (i,a),rightBank R g (i,b)) := by
  simp only [code,nameArc,pivotArc,Prod.fst,Prod.snd]
  rw [relabel_left _ _ _ (pivot_left_side ..),relabel_right _ _ _ (pivot_right_side ..)]
  rfl

def moveLeft (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaEmbedding (p.prodCongr (Equiv.refl Bool))
    ⟨leftBank L 2,fun _ _ h => (leftBank_eq L h).2⟩

def moveRight (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaEmbedding (p.prodCongr (Equiv.refl Bool))
    ⟨rightBank R 2,fun _ _ h => (rightBank_eq R h).2⟩

@[simp] lemma moveLeft_on (p : Equiv.Perm (Fin k)) (i : Fin k) (b : Bool) :
    moveLeft L p (leftBank L 2 (i,b)) = leftBank L 2 (p i,b) := by
  exact Equiv.Perm.viaEmbedding_apply _ _ _

@[simp] lemma moveRight_on (p : Equiv.Perm (Fin k)) (i : Fin k) (b : Bool) :
    moveRight R p (rightBank R 2 (i,b)) = rightBank R 2 (p i,b) := by
  exact Equiv.Perm.viaEmbedding_apply _ _ _

lemma moveLeft_off (p : Equiv.Perm (Fin k)) (v : Fin n)
    (h : v ∉ Set.range (leftBank L 2)) : moveLeft L p v = v :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h

lemma moveRight_off (p : Equiv.Perm (Fin k)) (v : Fin n)
    (h : v ∉ Set.range (rightBank R 2)) : moveRight R p v = v :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h

lemma leftBank_off {g : Fin 3} (hg : g ≠ 2) (z : Fin k × Bool) :
    leftBank L g z ∉ Set.range (leftBank L 2) :=
  fun ⟨i,hi⟩ => hg ((leftBank_eq L hi).1.symm)

lemma rightBank_off {g : Fin 3} (hg : g ≠ 2) (z : Fin k × Bool) :
    rightBank R g z ∉ Set.range (rightBank R 2) :=
  fun ⟨i,hi⟩ => hg ((rightBank_eq R hi).1.symm)

def move (p : Equiv.Perm (Fin k)) : Equiv.Perm (E n) :=
  (moveLeft L p).prodCongr (moveRight R p)

lemma move_code_on (p : Equiv.Perm (Fin k)) (i : Fin k) (a b : Bool) :
    move L R p (code L R (i,2,a,b)) = code L R (p i,2,a,b) := by
  simp only [move,code_pair,Equiv.prodCongr_apply,Prod.map,moveLeft_on,moveRight_on]

lemma move_code_off (p : Equiv.Perm (Fin k)) (i : Fin k) {g : Fin 3} (hg : g ≠ 2)
    (a b : Bool) : move L R p (code L R (i,g,a,b)) = code L R (i,g,a,b) := by
  simp only [move,code_pair,Equiv.prodCongr_apply,Prod.map]
  rw [moveLeft_off L p _ (leftBank_off L hg _), moveRight_off R p _ (rightBank_off R hg _)]

def Xpart (x : Fin k → Bool) : Finset (E n) :=
  (univ : Finset (Fin k × Fin 2 × Bool)).image
    fun z => code L R (z.1,z.2.1.castSucc,z.2.2,z.2.2 ^^ !(x z.1))

def Ypart (y : Fin k → Bool) : Finset (E n) :=
  (univ : Finset (Fin k × Bool)).image
    fun z => code L R (z.1,2,z.2,z.2 ^^ y z.1)

lemma mem_Xpart (x : Fin k → Bool) (e : E n) :
    e ∈ Xpart L R x ↔ ∃ (i : Fin k) (g : Fin 3) (a : Bool),
      g ≠ 2 ∧ code L R (i,g,a,a ^^ !(x i)) = e := by
  constructor
  · intro h
    obtain ⟨⟨i,g,a⟩,_,rfl⟩ := mem_image.mp h
    exact ⟨i,g.castSucc,a,by intro h; have h' := congrArg Fin.val h; change g.val = 2 at h'; have := g.isLt; omega,rfl⟩
  · rintro ⟨i,g,a,hg,rfl⟩
    have lt : g.val < 2 := by
      have := g.isLt
      by_contra! h
      apply hg
      exact Fin.ext (by change g.val = 2; omega)
    exact mem_image.mpr ⟨(i,⟨g.val,lt⟩,a),mem_univ _,rfl⟩

lemma mem_Ypart (y : Fin k → Bool) (e : E n) :
    e ∈ Ypart L R y ↔ ∃ (i : Fin k) (a : Bool), code L R (i,2,a,a ^^ y i) = e := by
  simp [Ypart,Prod.exists]

lemma Xpart_injective : Function.Injective (Xpart L R) := by
  intro x y h
  funext i
  have memx := (mem_Xpart L R x _).mpr ⟨i,0,false,by decide,rfl⟩
  obtain ⟨j,g,a,_,eq⟩ := (mem_Xpart L R y _).mp (h ▸ memx)
  have d := code_inj L R eq
  simp only [Prod.mk.injEq] at d
  obtain ⟨rfl,_,rfl,hb⟩ := d
  simpa using hb.symm

lemma Ypart_injective : Function.Injective (Ypart L R) := by
  intro x y h
  funext i
  have memx := (mem_Ypart L R x _).mpr ⟨i,false,rfl⟩
  obtain ⟨j,a,eq⟩ := (mem_Ypart L R y _).mp (h ▸ memx)
  have d := code_inj L R eq
  simp only [Prod.mk.injEq,true_and] at d
  obtain ⟨rfl,rfl,hb⟩ := d
  simpa using hb.symm

lemma xy_disjoint (x y : Fin k → Bool) : Disjoint (Xpart L R x) (Ypart L R y) := by
  apply disjoint_left.mpr
  intro e hx hy
  obtain ⟨i,g,a,hg,rfl⟩ := (mem_Xpart L R x e).mp hx
  obtain ⟨j,b,eq⟩ := (mem_Ypart L R y _).mp hy
  exact hg (congrArg (fun q : Key k => q.2.1) (code_inj L R eq).symm)

lemma x_static_clean (x : Fin k → Bool) : Disjoint (Xpart L R x) (static L R) := by
  apply disjoint_left.mpr
  intro e hx
  obtain ⟨i,g,a,_,rfl⟩ := (mem_Xpart L R x e).mp hx
  exact static_clean L R _

lemma y_static_clean (y : Fin k → Bool) : Disjoint (Ypart L R y) (static L R) := by
  apply disjoint_left.mpr
  intro e hy
  obtain ⟨i,a,rfl⟩ := (mem_Ypart L R y e).mp hy
  exact static_clean L R _

lemma graph_parts (x y : Fin k → Bool) :
    namedEdges L R (fun i => bankWord (x i,y i)) = Xpart L R x ∪ Ypart L R y ∪ static L R := by
  rw [split_graph L R,union_comm (Xpart L R x ∪ Ypart L R y)]
  apply congrArg (fun S => static L R ∪ S)
  ext e
  simp only [mem_union,mem_Xpart,mem_Ypart,mem_image,mem_univ,true_and,Prod.exists]
  constructor
  · rintro ⟨i,g,a,rfl⟩
    by_cases h : g = 2
    · subst g; right; exact ⟨i,a,by simp [liveKey,control]⟩
    · left; exact ⟨i,g,a,h,by simp [liveKey,control,h]⟩
  · rintro (⟨i,g,a,h,rfl⟩ | ⟨i,a,rfl⟩)
    · exact ⟨i,g,a,by simp [liveKey,control,h]⟩
    · exact ⟨i,2,a,by simp [liveKey,control]⟩

lemma map_Xpart (p : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    (Xpart L R x).map (move L R p).toEmbedding = Xpart L R x := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_map.mp he
    obtain ⟨i,g,a,hg,rfl⟩ := (mem_Xpart L R x _).mp hu
    change move L R p _ ∈ _
    rwa [move_code_off L R p i hg]
  · intro he
    obtain ⟨i,g,a,hg,rfl⟩ := (mem_Xpart L R x _).mp he
    apply mem_map.mpr
    refine ⟨_,he,?_⟩
    exact move_code_off L R p i hg _ _

lemma map_Ypart (p : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    (Ypart L R (fun i => y (p i))).map (move L R p).toEmbedding = Ypart L R y := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_map.mp he
    obtain ⟨i,a,rfl⟩ := (mem_Ypart L R _ _).mp hu
    change move L R p _ ∈ _
    rw [move_code_on]
    exact (mem_Ypart L R _ _).mpr ⟨p i,a,rfl⟩
  · intro he
    obtain ⟨i,a,rfl⟩ := (mem_Ypart L R _ _).mp he
    obtain ⟨j,rfl⟩ := p.surjective i
    exact mem_map.mpr ⟨_,(mem_Ypart L R _ _).mpr ⟨j,a,rfl⟩,move_code_on L R p j a _⟩

lemma move_identity : move L R 1 = 1 := by
  ext z : 1
  rcases z with ⟨u,v⟩
  apply Prod.ext
  · change moveLeft L 1 u = u
    by_cases h : u ∈ Set.range (leftBank L 2)
    · obtain ⟨⟨i,b⟩,rfl⟩ := h; exact moveLeft_on L 1 i b
    · exact moveLeft_off L 1 u h
  · change moveRight R 1 v = v
    by_cases h : v ∈ Set.range (rightBank R 2)
    · obtain ⟨⟨i,b⟩,rfl⟩ := h; exact moveRight_on R 1 i b
    · exact moveRight_off R 1 v h

end
end PEqualNP.Outside.L_lib_3278_aux.SwitchFamily

namespace PEqualNP.Outside.L_lib_3278_aux.SpanningPathFrame

open Finset

noncomputable section
open Classical

def hasEnd {n : ℕ} (e : E n) (u : Node n) : Prop :=
  u = Sum.inl e.1 ∨ u = Sum.inr e.2

def opposite {n : ℕ} (e : E n) (u : Node n) : Node n :=
  u.elim (fun _ => Sum.inr e.2) (fun _ => Sum.inl e.1)

lemma opposite_injective_on {n : ℕ} {u : Node n} {e f : E n}
    (he : hasEnd e u) (hf : hasEnd f u) (eq : opposite e u = opposite f u) : e=f := by
  cases u <;> simp [hasEnd,opposite] at he hf eq
  all_goals apply Prod.ext <;> first | exact eq | exact he.symm.trans hf

lemma incident_card {n len : ℕ} (D : Finset (E n)) (f : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) (u : Node n) :
    (D.filter fun e => hasEnd e u).card ≤ 2 := by
  let p := f.symm u
  let q := fun e => f.symm (opposite e u)
  have ha (e : E n) (he : e ∈ D.filter fun e => hasEnd e u) : Adj p (q e) := by
    obtain ⟨hD,hend⟩ := mem_filter.mp he
    have h := all_edges D f hc hf e hD
    rcases hend with ee | ee
    · subst u; exact h
    · subst u; exact adj_comm.mp h
  let direct := fun e => decide ((q e).2.val < p.2.val)
  calc
    _ ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn direct (fun _ _ => mem_univ _)
      intro e he g hg h
      have hE := ha e he
      have hG := ha g hg
      change decide ((q e).2.val < p.2.val) = decide ((q g).2.val < p.2.val) at h
      rw [decide_eq_decide] at h
      apply opposite_injective_on (mem_filter.mp he).2 (mem_filter.mp hg).2
      apply f.symm.injective
      apply Prod.ext (hE.1.symm.trans hG.1)
      apply Fin.ext
      have ee := hE.2
      have gg := hG.2
      omega
    _ = 2 := by simp

lemma card_touched {n len : ℕ} (D B : Finset (E n)) (S : Finset (Node n)) (f : Pos len ≃ Node n)
    (hc : D.card = 2*len) (hf : Traverses D f) (hB : B ⊆ D) :
    (B.filter fun e => ∃ u ∈ S, hasEnd e u).card ≤ 2*S.card := by
  have hsub : (B.filter fun e => ∃ u ∈ S, hasEnd e u) ⊆
      S.biUnion (fun u => D.filter fun e => hasEnd e u) := by
    intro e he
    obtain ⟨h,s,hs,hh⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hB h,hh⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum fun u _ => incident_card D f hc hf u).trans_eq (by simp [Nat.mul_comm])

lemma map_diff_bound {n : ℕ} (B : Finset (E n)) (p : Equiv.Perm (E n)) (S : Finset (Node n))
    (hp : ∀ e, p e ≠ e → ∃ u ∈ S, hasEnd e u) :
    (B.map p.toEmbedding \ B).card + (B \ B.map p.toEmbedding).card ≤
      2*(B.filter fun e => ∃ u ∈ S, hasEnd e u).card := by
  let T := B.filter fun e => ∃ u ∈ S, hasEnd e u
  have h1 : B.map p.toEmbedding \ B ⊆ T.map p.toEmbedding := by
    intro e he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hm
    apply mem_map.mpr
    refine ⟨v,mem_filter.mpr ⟨hv,hp v ?_⟩,rfl⟩
    intro h
    exact hn (h.symm ▸ hv)
  have h2 : B \ B.map p.toEmbedding ⊆ T := by
    intro e he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    apply mem_filter.mpr
    refine ⟨hm,hp e ?_⟩
    intro h
    exact hn (mem_map.mpr ⟨e,hm,h⟩)
  simpa only [card_map,two_mul] using Nat.add_le_add (card_le_card h1) (card_le_card h2)

theorem move_pair_paths {m : ℕ} {s l t r : Fin (2*m+1+1)} {D : Finset (E (2*m+1+1))}
    (a b : Equiv.Perm (Fin (2*m+1+1))) (hs : a s=s) (hl : a l=l) (ht : b t=t) (hr : b r=r)
    (h : PairPaths (m:=m) s l t r D) : PairPaths (m:=m) s l t r (D.map (a.prodCongr b).toEmbedding) := by
  obtain ⟨hc,f,h0,h1,hend,walk⟩ := h
  refine ⟨by rwa [card_map],f.trans (a.sumCongr b),?_,?_,?_,?_⟩
  · simpa only [Equiv.trans_apply, h0, Equiv.sumCongr_apply,Sum.map_inl, hs]
  · simpa only [Equiv.trans_apply, h1, Equiv.sumCongr_apply,Sum.map_inl, hl]
  · rcases hend with ⟨hh,hh'⟩ | ⟨hh,hh'⟩
    · left; simp only [Equiv.trans_apply,hh,hh',Equiv.sumCongr_apply,Sum.map_inr,ht,hr,and_self]
    · right; simp only [Equiv.trans_apply,hh,hh',Equiv.sumCongr_apply,Sum.map_inr,ht,hr,and_self]
  · intro z
    obtain ⟨e,he,adj⟩ := walk z
    refine ⟨(a e.1,b e.2),mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases adj with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · left; simp only [Equiv.trans_apply,ha,hb,Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCongr_apply,Sum.map_inr,and_self]
    · right; simp only [Equiv.trans_apply,ha,hb,Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCongr_apply,Sum.map_inr,and_self]

theorem move_good {n : ℕ} {s t : Fin n} {D : Finset (E n)}
    (a b : Equiv.Perm (Fin n)) (hs : a s=s) (ht : b t=t) :
    Good s t (D.map (a.prodCongr b).toEmbedding) ↔ Good s t D := by
  constructor
  · rintro ⟨c,p,left,right,hcp,hsl,htr,avoid,proper⟩
    refine ⟨c,p,left ∘ a,right ∘ b,hcp,?_,?_,fun i => ⟨(avoid _).1,(avoid _).2⟩,?_⟩
    · simpa only [Function.comp_apply,hs]
    · simpa only [Function.comp_apply,ht]
    · intro e he
      exact proper (a e.1,b e.2) (mem_map.mpr ⟨e,he,rfl⟩)
  · rintro ⟨c,p,left,right,hcp,hsl,htr,avoid,proper⟩
    have hs' := a.symm_apply_eq.mpr hs.symm
    have ht' := b.symm_apply_eq.mpr ht.symm
    refine ⟨c,p,left ∘ a.symm,right ∘ b.symm,hcp,?_,?_,fun i => ⟨(avoid _).1,(avoid _).2⟩,?_⟩
    · simpa only [Function.comp_apply,hs']
    · simpa only [Function.comp_apply,ht']
    · intro e he
      obtain ⟨v,hv,rfl⟩ := mem_map.mp he
      change left (a.symm (a v.1)) ≠ right (b.symm (b v.2))
      simpa only [Equiv.symm_apply_apply] using proper v hv

end
end PEqualNP.Outside.L_lib_3278_aux.SpanningPathFrame

namespace PEqualNP.Outside.L_lib_3278_aux.SwitchFamily

open Finset SpanningPathFrame SpanningPathBlock SpanningPathWhole
open Classical
noncomputable section

variable {k pad n : ℕ} (L : LeftSite k 0 pad ≃ Fin n) (R : RightSite k 0 pad ≃ Fin n)

def swapSites (i j : Fin k) : Finset (Node n) :=
  let S := ({i,j} : Finset (Fin k)) ×ˢ (univ : Finset Bool)
  S.image (fun p => Sum.inl (leftBank L 2 p)) ∪ S.image (fun p => Sum.inr (rightBank R 2 p))

lemma swapSites_card (i j : Fin k) : (swapSites L R i j).card ≤ 8 := by
  let S := ({i,j} : Finset (Fin k)) ×ˢ (univ : Finset Bool)
  have h : ({i,j} : Finset (Fin k)).card ≤ 2 := by
    by_cases h : i=j <;> simp [h]
  have q : S.card ≤ 4 := by simp only [S,card_product,card_univ,Fintype.card_bool]; omega
  unfold swapSites
  apply (card_union_le _ _).trans
  have a : (S.image (fun p => (Sum.inl (leftBank L 2 p) : Node n))).card ≤ S.card := card_image_le
  have b : (S.image (fun p => (Sum.inr (rightBank R 2 p) : Node n))).card ≤ S.card := card_image_le
  exact (Nat.add_le_add a b).trans (by omega)

lemma swap_support (i j : Fin k) (e : E n) (hne : move L R (Equiv.swap i j) e ≠ e) :
    ∃ u ∈ swapSites L R i j, hasEnd e u := by
  by_contra! h
  apply hne
  apply Prod.ext
  · change moveLeft L (Equiv.swap i j) e.1 = e.1
    by_cases hr : e.1 ∈ Set.range (leftBank L 2)
    · obtain ⟨⟨q,b⟩,hq⟩ := hr
      have hn : q ∉ ({i,j} : Finset (Fin k)) := by
        intro hm
        exact h (Sum.inl e.1)
          (mem_union_left _ (mem_image.mpr ⟨(q,b),mem_product.mpr ⟨hm,mem_univ _⟩,congrArg Sum.inl hq⟩))
          (Or.inl rfl)
      simp only [mem_insert,mem_singleton,not_or] at hn
      rw [← hq,moveLeft_on,Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]
    · exact moveLeft_off L _ _ hr
  · change moveRight R (Equiv.swap i j) e.2 = e.2
    by_cases hr : e.2 ∈ Set.range (rightBank R 2)
    · obtain ⟨⟨q,b⟩,hq⟩ := hr
      have hn : q ∉ ({i,j} : Finset (Fin k)) := by
        intro hm
        exact h (Sum.inr e.2)
          (mem_union_right _ (mem_image.mpr ⟨(q,b),mem_product.mpr ⟨hm,mem_univ _⟩,congrArg Sum.inr hq⟩))
          (Or.inr rfl)
      simp only [mem_insert,mem_singleton,not_or] at hn
      rw [← hq,moveRight_on,Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]
    · exact moveRight_off R _ _ hr

lemma left_pin_outside {h : ℕ} (L : LeftSite k 0 (2*h+1) ≃ Fin n) (j : Fin 2) :
    L (firstPin k 0 h j) ∉ Set.range (leftBank L 2) := by
  rintro ⟨⟨i,b⟩,hEq⟩
  have he : pivotLeft (pad:=2*h+1) i 2 (0 : Fin 1) b = (firstPin k 0 h j).val :=
    congrArg Subtype.val (L.injective hEq)
  rw [SpanningPathWhole.left_base _ _ _ _ rfl] at he
  change Sum.inr _ = Sum.inl _ at he
  nomatch he

lemma right_pin_outside {h : ℕ} (R : RightSite k 0 (2*h+1) ≃ Fin n) (j : Fin 2) :
    R (lastPin k 0 h j) ∉ Set.range (rightBank R 2) := by
  rintro ⟨⟨i,b⟩,hEq⟩
  have he : pivotRight (pad:=2*h+1) i 2 (0 : Fin 1) b = (lastPin k 0 h j).val :=
    congrArg Subtype.val (R.injective hEq)
  rw [SpanningPathWhole.right_base _ _ _ _ rfl] at he
  change Sum.inr (Sum.inl _) = Sum.inr (Sum.inr _) at he
  nomatch he

def dotBit {k : ℕ} (x y : Fin k → Bool) : Bool :=
  parity (univ.filter (fun i => x i = true ∧ y i = true)).card

theorem permuted_paths (m k : ℕ) (fit : 24*k+2 ≤ 2*m+1+1)
    (s l t r : Fin (2*m+1+1)) (sl : s ≠ l) (tr : t ≠ r) :
    ∃ (X Y : (Fin k → Bool) → Finset (E (2*m+1+1)))
      (C : Equiv.Perm (Fin k) → Finset (E (2*m+1+1))),
      Function.Injective X ∧ Function.Injective Y ∧
      (∀ x y p, Disjoint (X x) (Y y) ∧ Disjoint (X x) (C p) ∧ Disjoint (Y y) (C p)) ∧
      (∀ i j, let D := C (Equiv.swap i j)
        (D \ C 1).card + (C 1 \ D).card ≤ 64) ∧
      ∀ p x y, let D := X x ∪ Y y ∪ C p
        PairPaths (m:=m) s l t r D ∧ (Good s t D ↔ dotBit x (fun i => y (p i)) = true) := by
  let h := m-12*k
  have hlen : Length k 0 (2*h+1) = 2*m+1 := by simp [Length,width,h]; omega
  obtain ⟨L,R⟩ := (SpanningPathSetup.label_inhabited (s:=s) (l:=l) (u:=t) (r:=r) (hs:=sl) (ht:=tr) hlen).some
  let A := L.val
  let B := R.val
  let C := fun p : Equiv.Perm (Fin k) => (static A B).map (move A B p).toEmbedding
  have root (x y : Fin k → Bool) :
      PairPaths (m:=m) s l t r (Xpart A B x ∪ Ypart A B y ∪ static A B) ∧
      (Good s t (Xpart A B x ∪ Ypart A B y ∪ static A B) ↔ dotBit x y = true) := by
    let xn := fun i => !(x i)
    let w := fun i => bankWord (x i,y i)
    have ctl (i : Fin k) : phaseAt (w i) 1 = SpanningPathGadget.controls (xn i) (y i) :=
      word_controls (x i,y i)
    let labels : RawLabels k 0 h s l t r sl tr := (false,L,R)
    have he : realized sl tr w labels = Xpart A B x ∪ Ypart A B y ∪ static A B := by
      simpa [realized,labels,endSwap,A,B,w] using graph_parts A B x y
    rw [←he]
    refine ⟨(fixed_graph sl tr hlen xn y w ctl labels ▸
      (fixedEquiv sl tr hlen xn y w ctl labels).property),?_⟩
    rw [fixed_good sl tr hlen xn y w ctl labels,carry_count]
    simp [labels,xn,dotBit]
  have lp (p : Equiv.Perm (Fin k)) (i : Fin 2) :
      moveLeft A p (terminals s l sl i) = terminals s l sl i := by
    rw [← L.property i]
    exact moveLeft_off A p _ (left_pin_outside A i)
  have rp (p : Equiv.Perm (Fin k)) (i : Fin 2) :
      moveRight B p (terminals t r tr i) = terminals t r tr i := by
    rw [← R.property i]
    exact moveRight_off B p _ (right_pin_outside B i)
  refine ⟨Xpart A B,Ypart A B,C,Xpart_injective A B,Ypart_injective A B,?_,?_,?_⟩
  · intro x y p
    have hx := x_static_clean A B x
    have hy := y_static_clean A B (fun i => y (p i))
    rw [← disjoint_map (move A B p).toEmbedding, map_Xpart] at hx
    rw [← disjoint_map (move A B p).toEmbedding,map_Ypart] at hy
    exact ⟨xy_disjoint A B x y,hx,hy⟩
  · intro i j
    have one : C 1 = static A B := by
      dsimp only [C]
      rw [move_identity]
      change (static A B).map (Function.Embedding.refl _) = static A B
      exact map_refl
    rw [one]
    obtain ⟨⟨hc,f,_,_,_,traverses⟩,_⟩ := root (fun _ => false) (fun _ => false)
    have hs : static A B ⊆ Xpart A B (fun _ => false) ∪ Ypart A B (fun _ => false) ∪ static A B :=
      subset_union_right
    have h_touch := card_touched _ (static A B) (swapSites A B i j) f hc traverses hs
    have h_site := swapSites_card A B i j
    have h_diff := map_diff_bound (static A B) _ _ (swap_support A B i j)
    dsimp only [C] at *
    omega
  · intro p x y
    let D₀ := Xpart A B x ∪ Ypart A B (fun i => y (p i)) ∪ static A B
    have mapD : D₀.map (move A B p).toEmbedding = Xpart A B x ∪ Ypart A B y ∪ C p := by
      simp only [D₀,map_union,map_Xpart,map_Ypart,C]
    have hs : moveLeft A p s = s := by
      have hterm : terminals s l sl (0 : Fin 2) = s := by
        change (if (0 : Fin 2) = 0 then s else l) = _
        rw [if_pos (by decide)]
      simpa only [hterm] using lp p 0
    have hl : moveLeft A p l = l := by
      have hterm : terminals s l sl (1 : Fin 2) = l := by
        change (if (1 : Fin 2) = 0 then s else l) = _
        rw [if_neg (by decide)]
      simpa only [hterm] using lp p 1
    have ht : moveRight B p t = t := by
      have hterm : terminals t r tr (0 : Fin 2) = t := by
        change (if (0 : Fin 2) = 0 then t else r) = _
        rw [if_pos (by decide)]
      simpa only [hterm] using rp p 0
    have hr : moveRight B p r = r := by
      have hterm : terminals t r tr (1 : Fin 2) = r := by
        change (if (1 : Fin 2) = 0 then t else r) = _
        rw [if_neg (by decide)]
      simpa only [hterm] using rp p 1
    rw [←mapD]
    obtain ⟨hp,hg⟩ := root x (fun i => y (p i))
    exact ⟨move_pair_paths _ _ hs hl ht hr hp,(move_good _ _ hs ht).trans hg⟩

end
end PEqualNP.Outside.L_lib_3278_aux.SwitchFamily

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open scoped Bool

noncomputable section
open Classical

abbrev Word (A : Type*) := A → Bool

def zeros {A : Type*} : Word A := fun _ => false
def ones {A : Type*} : Word A := fun _ => true

def mismatch {A : Type*} [Fintype A] (w : A → ℕ) (word input : Word A) : ℕ :=
  ∑ i, if input i ≠ word i then w i else 0

def minimumAt {A : Type*} [Fintype A] (a b : A → ℕ) (r s input : Word A) : ℕ :=
  min (mismatch a r input) (mismatch b s input)

def twoCost {A : Type*} [Fintype A] (a b : A → ℕ) (r s : Word A) : ℕ :=
  ∑ u : Word A, minimumAt a b r s u

def flip {A : Type*} (i : A) (u : Word A) : Word A :=
  fun j => if j = i then !(u j) else u j

@[simp] lemma flip_here {A : Type*} (i : A) (u : Word A) : flip i u i = !u i := by
  simp [flip]

@[simp] lemma flip_else {A : Type*} {i j : A} (h : j ≠ i) (u : Word A) :
    flip i u j = u j := by simp [flip,h]

def flipEquiv {A : Type*} (i : A) : Equiv.Perm (Word A) :=
  Function.Involutive.toPerm (f := flip i) (by
    intro u
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [flip,h])

@[simp] lemma flipEquiv_apply {A : Type*} (i : A) (u : Word A) : flipEquiv i u = flip i u := rfl

lemma antiMin (x y a b : ℕ) :
    min x (y+b) + min (x+a) y ≤ min x y + min (x+a) (y+b) := by
  omega

def otherCost {A : Type*} [Fintype A] (i : A) (a : A → ℕ) (r u : Word A) : ℕ :=
  ∑ j ∈ univ.erase i, if u j ≠ r j then a j else 0

lemma mismatch_split {A : Type*} [Fintype A] (i : A) (a : A → ℕ) (r u : Word A) :
    mismatch a r u = otherCost i a r u + (if u i ≠ r i then a i else 0) := by
  unfold mismatch otherCost
  exact (sum_erase_add _ _ (mem_univ i)).symm

@[simp] lemma otherCost_flip_word {A : Type*} [Fintype A] (i : A) (a : A → ℕ) (r u : Word A) :
    otherCost i a (flip i r) u = otherCost i a r u := by
  unfold otherCost
  apply sum_congr rfl
  intro j hj
  rw [flip_else (mem_erase.mp hj).1]

@[simp] lemma otherCost_flip_input {A : Type*} [Fintype A] (i : A) (a : A → ℕ) (r u : Word A) :
    otherCost i a r (flip i u) = otherCost i a r u := by
  unfold otherCost
  apply sum_congr rfl
  intro j hj
  rw [flip_else (mem_erase.mp hj).1]

lemma minimumAt_flip_pair {A : Type*} [Fintype A] (i : A) (a b : A → ℕ) (r s u : Word A)
    (agree : r i = s i) :
    minimumAt a b r (flip i s) u + minimumAt a b r (flip i s) (flip i u) ≤
      minimumAt a b r s u + minimumAt a b r s (flip i u) := by
  simp only [minimumAt,mismatch_split i,otherCost_flip_word,otherCost_flip_input,flip_here]
  cases hr : r i <;> cases hu : u i <;> simp [← agree,hr,hu]
  all_goals omega

lemma twoCost_flip {A : Type*} [Fintype A] (i : A) (a b : A → ℕ) (r s : Word A)
    (agree : r i = s i) : twoCost a b r (flip i s) ≤ twoCost a b r s := by
  have h := sum_le_sum (s:= (univ : Finset (Word A)))
    (fun u _ => minimumAt_flip_pair i a b r s u agree)
  simp only [sum_add_distrib] at h
  have e (q : Word A) :
      (∑ u : Word A, minimumAt a b r q (flip i u)) = twoCost a b r q :=
    Equiv.sum_comp (flipEquiv i) (minimumAt a b r q)
  rw [e,e] at h
  unfold twoCost at h ⊢
  omega

lemma opposite_cost {A : Type*} [Fintype A] (a b : A → ℕ) (r s : Word A) :
    ∃ s', (∀ i, s' i = !(r i)) ∧ twoCost a b r s' ≤ twoCost a b r s := by
  have h (T : Finset A) : ∀ q : Word A, ∃ q' : Word A,
      (∀ i ∈ T, q' i = !(r i)) ∧ twoCost a b r q' ≤ twoCost a b r q := by
    induction T using Finset.induction_on with
    | empty => intro q; exact ⟨q,by simp,le_rfl⟩
    | @insert i T hi ih =>
      intro q
      obtain ⟨z,hz,le⟩ := ih q
      by_cases eq : r i = z i
      · refine ⟨flip i z,?_,(twoCost_flip i a b r z eq).trans le⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · simp [eq]
        · rw [flip_else (ne_of_mem_of_not_mem h hi), hz j h]
      · refine ⟨z,?_,le⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | h
        · cases a : r j <;> cases b : z j <;> simp_all
        · exact hz j h
  obtain ⟨q,hq,le⟩ := h univ s
  exact ⟨q,fun i => hq i (mem_univ _),le⟩

def translate {A : Type*} (w u : Word A) : Word A := fun i => w i ^^ u i

def translateEquiv {A : Type*} (w : Word A) : Equiv.Perm (Word A) :=
  Function.Involutive.toPerm (f := translate w) (by
    intro u; funext i
    unfold translate
    cases w i <;> cases u i <;> rfl)

@[simp] lemma translateEquiv_apply {A : Type*} (w u : Word A) : translateEquiv w u = translate w u := rfl

lemma mismatch_translate {A : Type*} [Fintype A] (p : A → ℕ) (r s u : Word A) :
    mismatch p (translate r s) (translate r u) = mismatch p s u := by
  unfold mismatch
  apply sum_congr rfl
  intro i _
  unfold translate
  cases r i <;> cases s i <;> cases u i <;> rfl

lemma minimum_translate {A : Type*} [Fintype A] (a b : A → ℕ) (r s t : Word A) :
    twoCost a b (translate r s) (translate r t) = twoCost a b s t := by
  unfold twoCost
  rw [← Equiv.sum_comp (translateEquiv r) (minimumAt a b (translate r s) (translate r t))]
  simp only [translateEquiv_apply,minimumAt,mismatch_translate]

theorem zeros_ones_optimal {A : Type*} [Fintype A] (a b : A → ℕ) (r s : Word A) :
    twoCost a b zeros ones ≤ twoCost a b r s := by
  obtain ⟨q,hq,hle⟩ := opposite_cost a b r s
  have hz : translate r zeros = r := by
    funext i; unfold translate zeros; cases r i <;> rfl
  have ho : translate r ones = q := by
    funext i; rw [hq]; unfold translate ones; cases r i <;> rfl
  have h := minimum_translate a b r zeros ones
  rw [hz,ho] at h
  rw [← h]
  exact hle

def mass {A : Type*} [Fintype A] (w : A → ℕ) (u : Word A) : ℕ :=
  ∑ i, if u i then w i else 0

def firstBit {A : Type*} [Fintype A] (w : A → ℕ) (cut : ℕ) (u : Word A) : Bool :=
  decide (cut ≤ mass w u)

lemma mismatch_zeros {A : Type*} [Fintype A] (w : A → ℕ) (u : Word A) :
    mismatch w zeros u = mass w u := by
  unfold mismatch zeros mass
  apply sum_congr rfl
  intro i _
  cases u i <;> simp

lemma mismatch_ones {A : Type*} [Fintype A] (w : A → ℕ) (u : Word A) :
    mismatch w ones u + mass w u = ∑ i, w i := by
  unfold mismatch ones mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases u i <;> simp

lemma mass_add {A : Type*} [Fintype A] (a b : A → ℕ) (u : Word A) :
    mass (fun i => a i + b i) u = mass a u + mass b u := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases u i <;> simp

theorem firstBit_picks {A : Type*} [Fintype A] (a b : A → ℕ) (u : Word A) :
    let s := firstBit (fun i => a i + b i) (∑ i, b i) u
    (if s then mismatch b ones u else mismatch a zeros u) = minimumAt a b zeros ones u := by
  have ho := mismatch_ones b u
  simp only [firstBit,mass_add,minimumAt,mismatch_zeros]
  split
  · rename_i h
    have h' := of_decide_eq_true h
    exact (min_eq_right (by omega)).symm
  · rename_i h
    have h' := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    exact (min_eq_left (by omega)).symm

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open scoped Bool

noncomputable section
open Classical

def count {U : Type*} (D : Finset U) (f : U → Bool) (b : Bool) : ℕ :=
  (D.filter fun u => f u = b).card

def minority {U : Type*} (D : Finset U) (f : U → Bool) : ℕ :=
  min (count D f false) (count D f true)

def majority {U : Type*} (D : Finset U) (f : U → Bool) : Bool :=
  decide (count D f false ≤ count D f true)

lemma count_eq_sum {U : Type*} (D : Finset U) (f : U → Bool) (b : Bool) :
    count D f b = ∑ u ∈ D, if f u = b then 1 else 0 := by
  simp only [count,Finset.card_filter]

lemma count_balance {U : Type*} (D : Finset U) (f : U → Bool) :
    count D f false + count D f true = D.card := by
  rw [count_eq_sum,count_eq_sum,←sum_add_distrib]
  simpa only [sum_const,smul_eq_mul,Nat.mul_one] using
    (sum_congr (s₁:=D) rfl (fun u _ => by cases f u <;> simp) :
      ∑ u ∈ D, ((if f u = false then 1 else 0) + (if f u = true then 1 else 0)) = ∑ _ ∈ D, 1)

lemma minority_le {U : Type*} (D : Finset U) (f : U → Bool) (b : Bool) :
    minority D f ≤ count D f b := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma count_miss {U : Type*} (D : Finset U) (f : U → Bool) (b : Bool) :
    (D.filter fun u => f u ≠ b).card = count D f (!b) := by
  congr 1
  ext u
  cases b <;> cases h : f u <;> simp [h,count]

lemma majority_miss {U : Type*} (D : Finset U) (f : U → Bool) :
    (D.filter fun u => f u ≠ majority D f).card = minority D f := by
  rw [count_miss]
  by_cases h : count D f false ≤ count D f true
  · simp [majority,h,minority,min_eq_left h]
  · simp [majority,h,minority,min_eq_right (Nat.le_of_not_ge h)]

lemma minority_xor {U : Type*} (D : Finset U) (f g : U → Bool) :
    minority D g ≤ minority D f + minority D (fun u => f u ^^ g u) := by
  let p := majority D f
  let q := majority D (fun u => f u ^^ g u)
  have sub : D.filter (fun u => g u ≠ (p ^^ q)) ⊆
      D.filter (fun u => f u ≠ p) ∪ D.filter (fun u => (f u ^^ g u) ≠ q) := by
    intro u hu
    obtain ⟨hD,hbad⟩ := mem_filter.mp hu
    by_cases hp : f u = p
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hD,?_⟩
      intro hq
      apply hbad
      rw [hp] at hq
      rw [← hq]
      cases p <;> cases g u <;> decide
    · exact mem_union_left _ (mem_filter.mpr ⟨hD,hp⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have h := minority_le D g (!(p ^^ q))
  rw [← count_miss] at h
  exact h.trans (bound.trans_eq (by dsimp only [p,q]; rw [majority_miss,majority_miss]))

lemma sum_bool_ft (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  rw [Fintype.sum_bool,add_comm]

def bucket {U : Type*} [Fintype U] (f : U → Bool) (b : Bool) : Finset U :=
  univ.filter fun u => f u = b

lemma bucket_sum {U : Type*} [Fintype U] (f : U → Bool) (g : U → ℕ) :
    (∑ b : Bool, ∑ u ∈ bucket f b, g u) = ∑ u, g u := by
  rw [sum_bool_ft]
  unfold bucket
  classical
  have h (u : U) : (f u = false) = (¬ f u = true) := by cases f u <;> simp
  simp only [h]
  exact Finset.sum_filter_not_add_sum_filter (s := univ) (p := fun u : U => f u = true) g

lemma min_le_miss {U : Type*} (D : Finset U) (f : U → Bool) (b : Bool) :
    minority D f ≤ (D.filter fun u => f u ≠ b).card := by
  rw [count_miss]
  exact minority_le _ _ _

lemma bucket_minority_bound {U : Type*} [Fintype U] (f g : U → Bool)
    (half : count univ g false ≤ c) :
    ∑ b : Bool, minority (bucket f b) g ≤ c := by
  apply le_trans (sum_le_sum (fun b _ => minority_le (bucket f b) g false))
  simp only [count_eq_sum,bucket_sum]
  rwa [← count_eq_sum]

def rectError {U V : Type*} (S : Finset U) (T : Finset V)
    (x p : U → Bool) (y q : V → Bool) : ℕ :=
  ((S ×ˢ T).filter fun z => (p z.1 ^^ q z.2) ≠ (x z.1 && y z.2)).card

lemma rectError_columns {U V : Type*} (S : Finset U) (T : Finset V)
    (x p : U → Bool) (y q : V → Bool) : rectError S T x p y q =
    ∑ v ∈ T, (S.filter fun u => (p u ^^ q v) ≠ (x u && y v)).card := by
  simp only [rectError,Finset.card_filter,Finset.sum_product]
  exact Finset.sum_comm

lemma bool_rect_error : ∀ p q x y : Bool,
    ((p ^^ q) ≠ (x && y)) ↔ ((p ^^ (x && y)) ≠ q) := by decide

theorem rectError_lower {U V : Type*} (S : Finset U) (T : Finset V)
    (x p : U → Bool) (y q : V → Bool) :
    minority S x * minority T y ≤ rectError S T x p y q := by
  rw [rectError_columns]
  let m (b : Bool) := minority S (fun u => p u ^^ (x u && b))
  have hl : (∑ v ∈ T, m (y v)) ≤
      ∑ v ∈ T, (S.filter fun u => (p u ^^ q v) ≠ (x u && y v)).card := by
    apply sum_le_sum
    intro v _
    convert min_le_miss S (fun u => p u ^^ (x u && y v)) (q v) using 2
    ext u
    simp only [mem_filter]
    exact and_congr_right fun _ => bool_rect_error _ _ _ _
  apply le_trans ?_ hl
  have hm : minority S x ≤ m false + m true := by
    simpa [m] using minority_xor S p x
  apply le_trans (Nat.mul_le_mul_right (minority T y) hm)
  rw [Nat.add_mul]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (minority_le T y false))
    (Nat.mul_le_mul_left _ (minority_le T y true)))
  rw [count_eq_sum,count_eq_sum,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  cases hv : y v <;> simp [hv]

lemma rectGuess_wrong : ∀ x y a b : Bool,
    (((x && b) ^^ (a && y) ^^ (a && b)) ≠ (x && y)) ↔ (x ≠ a ∧ y ≠ b) := by decide

theorem rectError_exact {U V : Type*} (S : Finset U) (T : Finset V)
    (x : U → Bool) (y : V → Bool) :
    rectError S T x (fun u => (x u && majority T y) ^^ (majority S x && majority T y))
      y (fun v => majority S x && y v) = minority S x * minority T y := by
  have eq : ((S ×ˢ T).filter fun z => (((x z.1 && majority T y) ^^ (majority S x && majority T y)) ^^
      (majority S x && y z.2)) ≠ (x z.1 && y z.2)) =
      (S.filter fun u => x u ≠ majority S x) ×ˢ (T.filter fun v => y v ≠ majority T y) := by
    ext ⟨u,v⟩
    simp only [mem_filter,mem_product]
    rw [Bool.xor_right_comm,rectGuess_wrong]
    tauto
  rw [rectError,eq,card_product,majority_miss,majority_miss]

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open Classical

noncomputable section

abbrev Sender (A : Type*) := Word A → Bool

def protocolCost {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B) : ℕ :=
  ∑ i, ∑ j, M i j * (∑ s : Bool, ∑ t : Bool,
    minority (bucket L s) (fun u => u i) * minority (bucket (R s) t) (fun v => v j))

def leftPrice {A B : Type*} [Fintype B] (M : A → B → ℕ)
    (R : Bool → Sender B) (s : Bool) (i : A) : ℕ :=
  ∑ j, M i j * (∑ t : Bool, minority (bucket (R s) t) (fun v => v j))

lemma protocolCost_left {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B) :
    protocolCost M L R =
      ∑ s : Bool, ∑ i, leftPrice M R s i * minority (bucket L s) (fun u => u i) := by
  unfold protocolCost leftPrice
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ac_rfl

lemma sum_mismatch {A : Type*} [Fintype A] (S : Finset (Word A)) (a : A → ℕ) (r : Word A) :
    (∑ u ∈ S, mismatch a r u) =
      ∑ i, a i * (S.filter fun u => u i ≠ r i).card := by
  unfold mismatch
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Finset.card_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  split <;> simp_all

def replica {A : Type*} (S : Finset (Word A)) : Word A :=
  fun i => majority S (fun u => u i)

lemma sum_mismatch_vote {A : Type*} [Fintype A] (S : Finset (Word A)) (a : A → ℕ) :
    (∑ u ∈ S, mismatch a (replica S) u) = ∑ i, a i * minority S (fun u => u i) := by
  rw [sum_mismatch]
  apply sum_congr rfl
  intro i _
  rw [replica,majority_miss]

lemma two_lower {A : Type*} [Fintype A] (L : Sender A) (a b : A → ℕ) :
    twoCost a b zeros ones ≤
      (∑ i, a i * minority (bucket L false) (fun u => u i)) +
      (∑ i, b i * minority (bucket L true) (fun u => u i)) := by
  let r := replica (bucket L false)
  let t := replica (bucket L true)
  apply (zeros_ones_optimal a b r t).trans
  rw [← sum_mismatch_vote,← sum_mismatch_vote]
  unfold twoCost
  rw [← bucket_sum L]
  rw [sum_bool_ft]
  exact Nat.add_le_add
    (sum_le_sum fun u _ => min_le_left _ _)
    (sum_le_sum fun u _ => min_le_right _ _)

lemma massOpp_picks {A : Type*} [Fintype A]
    (a b : A → ℕ) (L : Sender A)
    (h : ∀ u, (if L u then mismatch b ones u else mismatch a zeros u) = minimumAt a b zeros ones u) :
    ((∑ u ∈ bucket L false, mismatch a zeros u) +
     (∑ u ∈ bucket L true, mismatch b ones u)) = twoCost a b zeros ones := by
  unfold twoCost
  rw [← bucket_sum L,sum_bool_ft]
  congr 1
  · apply sum_congr rfl
    intro u hu
    have hL := (mem_filter.mp hu).2
    simpa [hL] using h u
  · apply sum_congr rfl
    intro u hu
    have hL := (mem_filter.mp hu).2
    simpa [hL] using h u

def cutLoad {A : Type*} [Fintype A] (price : A → ℕ) (u : Word A) (val : Bool) : ℕ :=
  ∑ i, if u i = val then price i else 0

def chooseReply {A : Type*} [Fintype A] (price : A → ℕ) (u : Word A) : Bool :=
  decide (cutLoad price u false ≤ cutLoad price u true)

lemma mismatch_zeros_load {A : Type*} [Fintype A] (p : A → ℕ) (u : Word A) :
    mismatch p zeros u = cutLoad p u true := by
  unfold mismatch zeros cutLoad
  apply sum_congr rfl
  intro i _
  cases u i <;> simp

lemma mismatch_ones_load {A : Type*} [Fintype A] (p : A → ℕ) (u : Word A) :
    mismatch p ones u = cutLoad p u false := by
  unfold mismatch ones cutLoad
  apply sum_congr rfl
  intro i _
  cases u i <;> simp

theorem reply_picks {A : Type*} [Fintype A] (p : A → ℕ) (u : Word A) :
    (if chooseReply p u then mismatch p ones u else mismatch p zeros u) =
      minimumAt p p zeros ones u := by
  simp only [chooseReply,minimumAt,mismatch_zeros_load,mismatch_ones_load]
  split
  · rename_i h; exact (min_eq_right (of_decide_eq_true h)).symm
  · rename_i h; exact (min_eq_left (Nat.le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))).symm

def missFor {A : Type*} [Fintype A] (L : Sender A) (s : Bool) (i : A) : ℕ :=
  (univ.filter fun u => L u = s ∧ u i ≠ s).card

def bitPrice {A B : Type*} [Fintype A] (M : A → B → ℕ)
    (L : Sender A) (s : Bool) (j : B) : ℕ := ∑ i, M i j * missFor L s i

def bitScore {A B : Type*} [Fintype A] [Fintype B] (M : A → B → ℕ) (L : Sender A) : ℕ :=
  ∑ s : Bool, twoCost (bitPrice M L s) (bitPrice M L s) zeros ones

def pinnedCost {A B : Type*} [Fintype A] [Fintype B] (M : A → B → ℕ)
    (L : Sender A) (R : Bool → Sender B) : ℕ :=
  ∑ s : Bool, ∑ v : Word B, mismatch (bitPrice M L s) (fun _ => R s v) v

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open Classical
noncomputable section

def anchoredLeftCost {A B : Type*} [Fintype A] [Fintype B] (M : A → B → ℕ)
    (L : Sender A) (R : Bool → Sender B) : ℕ :=
  ∑ s : Bool, ∑ j, bitPrice M L s j *
    (∑ t : Bool, minority (bucket (R s) t) (fun v => v j))

lemma anchoredLeftCost_flip {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B) :
    anchoredLeftCost M L R = ∑ s : Bool, ∑ i, leftPrice M R s i * missFor L s i := by
  unfold anchoredLeftCost leftPrice bitPrice
  apply sum_congr rfl
  intro s _
  simp only [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ac_rfl

lemma missFor_bucket {A : Type*} [Fintype A] (L : Sender A) (s : Bool) (i : A) :
    missFor L s i = ((bucket L s).filter fun u => u i ≠ s).card := by
  rw [bucket,filter_filter,missFor]

theorem threshold_anchored_improve {A B : Type*} [Fintype A] [Fintype B] (M : A → B → ℕ)
    (L : Sender A) (R : Bool → Sender B) :
    let a := leftPrice M R false
    let b := leftPrice M R true
    anchoredLeftCost M (firstBit (fun i => a i + b i) (∑ i, b i)) R ≤ protocolCost M L R := by
  intro a b
  let L' := firstBit (fun i => a i + b i) (∑ i, b i)
  rw [anchoredLeftCost_flip,protocolCost_left,sum_bool_ft,sum_bool_ft]
  change ((∑ i, a i * missFor L' false i) + (∑ i, b i * missFor L' true i)) ≤
    ((∑ i, a i * minority (bucket L false) (fun u => u i)) +
     (∑ i, b i * minority (bucket L true) (fun u => u i)))
  have ha : (∑ i, a i * missFor L' false i) = ∑ u ∈ bucket L' false, mismatch a zeros u := by
    rw [sum_mismatch]
    simp only [missFor_bucket,zeros]
    apply sum_congr rfl
    intro i _
    apply congrArg (fun z : Finset (Word A) => a i*z.card)
    ext u
    exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  have hb : (∑ i, b i * missFor L' true i) = ∑ u ∈ bucket L' true, mismatch b ones u := by
    rw [sum_mismatch]
    simp only [missFor_bucket,ones]
    apply sum_congr rfl
    intro i _
    apply congrArg (fun z : Finset (Word A) => b i*z.card)
    ext u
    exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  rw [ha,hb,massOpp_picks a b L' (firstBit_picks a b)]
  exact two_lower L a b

theorem bitScore_le_anchoredLeftCost {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B) :
    bitScore M L ≤ anchoredLeftCost M L R := by
  unfold anchoredLeftCost bitScore
  apply sum_le_sum
  intro s _
  simp only [sum_bool_ft,Nat.mul_add,sum_add_distrib]
  exact two_lower (R s) _ _

lemma right_pinned_exact {A B : Type*} [Fintype A] [Fintype B] (M : A → B → ℕ) (L : Sender A) :
    pinnedCost M L (fun s => chooseReply (bitPrice M L s)) = bitScore M L := by
  unfold pinnedCost bitScore twoCost
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro v _
  have h := reply_picks (bitPrice M L s) v
  change mismatch (bitPrice M L s) (fun _ : B => chooseReply _ v) v = _
  cases hv : chooseReply (bitPrice M L s) v
  · rw [show (fun _ : B => false) = zeros from rfl]
    simpa [hv] using h
  · rw [show (fun _ : B => true) = ones from rfl]
    simpa [hv] using h

lemma eval_count_half {b : ℕ} [DecidableEq (Fin b)] (bp : 0 < b) (j : Fin b) :
    count (univ : Finset (Word (Fin b))) (fun v => v j) false = 2^(b-1) := by
  have eql : count (univ : Finset (Word (Fin b))) (fun v => v j) false =
      count (univ : Finset (Word (Fin b))) (fun v => v j) true := by
    rw [count_eq_sum,count_eq_sum,←Equiv.sum_comp (flipEquiv j)
      (fun v : Word (Fin b) => if v j = true then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro v _
    rw [flipEquiv_apply,flip_here]
    cases v j <;> decide
  have h := count_balance (univ : Finset (Word (Fin b))) (fun v => v j)
  rw [card_univ] at h
  change _ + _ = Fintype.card (Fin b → Bool) at h
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_bool,prod_const,card_univ,Fintype.card_fin] at h
  have h' : (2:ℕ)^b = 2^(b-1)*2 := by
    rw [← pow_succ]
    congr 1
    omega
  omega

lemma scaled_sum_bound {J : Type*} [Fintype J] (p q : J → ℕ) (c : ℕ)
    (h : ∀ j, q j ≤ c) : (∑ j, p j * q j) ≤ c * ∑ j, p j := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [Nat.mul_comm c]
  exact Nat.mul_le_mul_left _ (h j)

lemma leftPrice_bound {A : Type*} {b : ℕ} (bp : 0 < b) (M : A → Fin b → ℕ)
    (R : Bool → Sender (Fin b)) (s : Bool) (i : A) :
    leftPrice M R s i ≤ 2^(b-1) * ∑ j, M i j := by
  letI : DecidableEq (Fin b) := Classical.decEq _
  unfold leftPrice
  apply scaled_sum_bound (M i) (fun j => ∑ t : Bool, minority (bucket (R s) t) (fun v => v j))
  intro j
  exact bucket_minority_bound (R s) (fun v : Word (Fin b) => v j) (eval_count_half bp j).le

def fits {A : Type*} [Fintype A] {b : ℕ} (M : A → Fin b → ℕ) (w : A → ℕ) (cut : ℕ) :=
  (∀ i, w i ≤ 2^b * ∑ j, M i j) ∧ cut ≤ 2^(b-1) * ∑ i, ∑ j, M i j

lemma threshold_fits {A : Type*} [Fintype A] {b : ℕ} (bp : 0 < b) (M : A → Fin b → ℕ)
    (R : Bool → Sender (Fin b)) :
    fits M (fun i => leftPrice M R false i + leftPrice M R true i)
      (∑ i, leftPrice M R true i) := by
  constructor
  · intro i
    have h := Nat.add_le_add (leftPrice_bound bp M R false i) (leftPrice_bound bp M R true i)
    have hb : b = b-1+1 := by omega
    rw [←Nat.add_mul,←Nat.mul_two,←pow_succ,←hb] at h
    exact h
  · rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => leftPrice_bound bp M R true i

theorem threshold_optimum {A : Type*} [Fintype A] {b : ℕ} (bp : 0 < b) (M : A → Fin b → ℕ) :
    ∃ (w : A → ℕ) (cut : ℕ), fits M w cut ∧
      (∀ z c, fits M z c → bitScore M (firstBit w cut) ≤ bitScore M (firstBit z c)) ∧
      ∀ L R, bitScore M (firstBit w cut) ≤ protocolCost M L R := by
  let P := fun d => ∃ w cut, fits M w cut ∧ bitScore M (firstBit w cut) = d
  have h : ∃ d, P d := ⟨_,fun _ => 0,0,⟨fun _ => Nat.zero_le _,Nat.zero_le _⟩,rfl⟩
  obtain ⟨w,cut,hf,heq⟩ := Nat.find_spec h
  have minize (z) (c) (hb : fits M z c) : bitScore M (firstBit w cut) ≤ bitScore M (firstBit z c) := by
    rw [heq]
    exact Nat.find_min' h ⟨z,c,hb,rfl⟩
  refine ⟨w,cut,hf,minize,?_⟩
  intro L R
  apply (minize _ _ (threshold_fits bp M R)).trans
  exact (bitScore_le_anchoredLeftCost M _ R).trans (threshold_anchored_improve M L R)

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open scoped Bool
open Classical
noncomputable section

lemma sum_bucket_map {U : Type*} [Fintype U] (f : U → Bool) (g : Bool → U → ℕ) :
    (∑ b : Bool, ∑ u ∈ bucket f b, g b u) = ∑ u, g (f u) u := by
  unfold bucket
  simp only [Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_bool_ft]
  cases h : f u <;> simp [h]

variable {A B : Type*} [Fintype A] [Fintype B]

def cellError (L : Sender A) (R : Bool → Sender B)
    (x : Word A → Bool) (y : Word B → Bool)
    (p : Word A → Bool → Bool) (q : Word B → Bool → Bool) : ℕ :=
  ((univ : Finset (Word A × Word B)).filter fun z =>
    (p z.1 (R (L z.1) z.2) ^^ q z.2 (L z.1)) ≠ (x z.1 && y z.2)).card

lemma cellError_sum (L : Sender A) (R : Bool → Sender B)
    (x : Word A → Bool) (y : Word B → Bool)
    (p : Word A → Bool → Bool) (q : Word B → Bool → Bool) :
    cellError L R x y p q =
      ∑ s : Bool, ∑ t : Bool, rectError (bucket L s) (bucket (R s) t) x (fun u => p u t) y (fun v => q v s) := by
  unfold cellError rectError
  rw [← univ_product_univ]
  simp only [card_filter,sum_product]
  conv_rhs =>
    arg 2
    intro s
    rw [sum_comm]
    arg 2
    intro u
    rw [sum_bucket_map]
  rw [sum_bucket_map]

abbrev SiteOutput (A B U : Type*) := A → B → U → Bool → Bool

def localError (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B)
    (p : SiteOutput A B (Word A)) (q : SiteOutput A B (Word B)) : ℕ :=
  ∑ i, ∑ j, M i j * cellError L R (fun u => u i) (fun v => v j) (p i j) (q i j)

theorem localError_lower (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B)
    (p : SiteOutput A B (Word A)) (q : SiteOutput A B (Word B)) :
    protocolCost M L R ≤ localError M L R p q := by
  unfold protocolCost localError
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  rw [cellError_sum]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => rectError_lower _ _ _ _ _ _

def pinnedLeft (L : Sender A) (i : A) (u : Word A) (t : Bool) : Bool :=
  (u i && t) ^^ (L u && t)

def pinnedRight (j : B) (v : Word B) (s : Bool) : Bool :=
  s && v j

lemma cellError_pinned (L : Sender A) (R : Bool → Sender B) (i : A) (j : B) :
    cellError L R (fun u => u i) (fun v => v j) (pinnedLeft L i) (pinnedRight j) =
      ∑ s : Bool, ∑ v : Word B, if v j ≠ R s v then missFor L s i else 0 := by
  unfold cellError
  rw [←univ_product_univ]
  simp only [card_filter,sum_product]
  rw [←sum_bucket_map L (fun s u => ∑ v : Word B,
    if (pinnedLeft L i u (R s v) ^^ pinnedRight j v s) ≠ (u i && v j) then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have reframe (u : Word A) (h : u ∈ bucket L s) :
      (((pinnedLeft L i u (R s v) ^^ pinnedRight j v s) ≠ (u i && v j))) ↔
      (u i ≠ s ∧ v j ≠ R s v) := by
    have hL := (mem_filter.mp h).2
    unfold pinnedLeft pinnedRight
    rw [hL,Bool.xor_right_comm]
    exact rectGuess_wrong (u i) (v j) s (R s v)
  by_cases hv : v j ≠ R s v
  · rw [if_pos hv,missFor_bucket,card_filter]
    apply sum_congr rfl
    intro u hu
    by_cases hup : u i ≠ s
    · rw [if_pos hup,if_pos ((reframe u hu).mpr ⟨hup,hv⟩)]
    · rw [if_neg hup,if_neg (fun h => hup ((reframe u hu).mp h).1)]
  · rw [if_neg hv]
    apply sum_eq_zero
    intro u hu
    rw [if_neg (fun h => hv ((reframe u hu).mp h).2)]

theorem localError_pinned (M : A → B → ℕ) (L : Sender A) (R : Bool → Sender B) :
    localError M L R (fun i _ => pinnedLeft L i) (fun _ j => pinnedRight j) = pinnedCost M L R := by
  unfold localError pinnedCost mismatch bitPrice
  simp only [cellError_pinned,Finset.mul_sum]
  have aux (s : Bool) (j : B) (v : Word B) :
      (if v j ≠ R s v then ∑ i, M i j * missFor L s i else 0) =
      ∑ i, M i j * (if v j ≠ R s v then missFor L s i else 0) := by
    split <;> simp_all
  simp only [aux]
  conv_rhs =>
    arg 2
    intro s
    arg 2
    intro v
    rw [sum_comm]
  conv_rhs =>
    arg 2
    intro s
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs =>
    arg 2
    intro s
    rw [sum_comm]
  conv_rhs => rw [sum_comm]

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators SwitchFamily SpanningPathWhole
open scoped Bool
open Classical
noncomputable section

variable {a b : ℕ}

abbrev Low (a b : ℕ) (x : Word (Fin (a+b))) : Word (Fin a) := fun i => x (Fin.castAdd b i)
abbrev High (a b : ℕ) (x : Word (Fin (a+b))) : Word (Fin b) := fun j => x (Fin.natAdd a j)

def oneHit (x y : Bool) : ℕ := if x && y then 1 else 0

lemma oneHit_parity (x y : Bool) : parity (oneHit x y) = (x && y) := by
  cases x <;> cases y <;> decide

lemma dotBit_sum {k : ℕ} (x y : Word (Fin k)) :
    dotBit x y = parity (∑ i, oneHit (x i) (y i)) := by
  unfold dotBit
  rw [card_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [oneHit,hx,hy]

def phaseL (i : Fin a) (j : Fin b) (x : Word (Fin (a+b))) (u : Word (Fin a)) : Bool :=
  parity (∑ h ∈ univ.erase i, oneHit (Low a b x h) (u h)) ^^ (High a b x j && u i)

def phaseR (j : Fin b) (y : Word (Fin (a+b))) (v : Word (Fin b)) : Bool :=
  parity (∑ h ∈ univ.erase j, oneHit (v h) (High a b y h))

def swapDot (i : Fin a) (j : Fin b) (x y : Word (Fin (a+b))) : Bool :=
  dotBit x (fun q => y (Equiv.swap (Fin.castAdd b i) (Fin.natAdd a j) q))

lemma lo_ne_hi (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have e := congrArg Fin.val h
  change i.val = a+j.val at e
  have := i.isLt
  omega

lemma swapDot_split (i : Fin a) (j : Fin b) (x y : Word (Fin (a+b))) :
    swapDot i j x y =
      ((phaseL i j x (Low a b y) ^^ phaseR j y (High a b x)) ^^ (Low a b x i && High a b y j)) := by
  let p := Equiv.swap (Fin.castAdd b i) (Fin.natAdd a j)
  let fl := fun h : Fin a => oneHit (Low a b x h) (y (p (Fin.castAdd b h)))
  let fh := fun h : Fin b => oneHit (High a b x h) (y (p (Fin.natAdd a h)))
  have e1 : (∑ h ∈ univ.erase i, fl h) =
      ∑ h ∈ univ.erase i, oneHit (Low a b x h) (Low a b y h) := by
    apply sum_congr rfl
    intro h hh
    have ne : Fin.castAdd b h ≠ Fin.castAdd b i := by
      intro he
      have ve := congrArg Fin.val he
      exact (mem_erase.mp hh).1 (Fin.ext ve)
    dsimp only [fl,p,Low]
    rw [Equiv.swap_apply_of_ne_of_ne ne (lo_ne_hi h j)]
  have e2 : (∑ h ∈ univ.erase j, fh h) =
      ∑ h ∈ univ.erase j, oneHit (High a b x h) (High a b y h) := by
    apply sum_congr rfl
    intro h hh
    have ne : Fin.natAdd a h ≠ Fin.natAdd a j := by
      intro he
      have e := congrArg Fin.val he
      change a+h.val = a+j.val at e
      exact (mem_erase.mp hh).1 (Fin.ext (by omega))
    dsimp only [fh,p,High]
    rw [Equiv.swap_apply_of_ne_of_ne (lo_ne_hi i h).symm ne]
  have e3 : fl i = oneHit (Low a b x i) (High a b y j) := by
    simp [fl,p,High]
  have e4 : fh j = oneHit (High a b x j) (Low a b y i) := by
    simp [fh,p,Low]
  have el := (sum_erase_add univ fl (mem_univ i)).symm
  have eh := (sum_erase_add univ fh (mem_univ j)).symm
  unfold swapDot
  rw [dotBit_sum,Fin.sum_univ_add]
  change parity ((∑ h, fl h) + (∑ h, fh h)) = _
  rw [el,eh,e1,e2,e3,e4]
  simp only [phaseL,phaseR,parity_add,oneHit_parity]
  generalize parity (∑ h ∈ univ.erase i, oneHit (Low a b x h) (Low a b y h)) = c
  generalize parity (∑ h ∈ univ.erase j, oneHit (High a b x h) (High a b y h)) = d
  cases c <;> cases d <;> cases Low a b x i <;> cases Low a b y i <;>
    cases High a b x j <;> cases High a b y j <;> decide

def frameSplit (a b : ℕ) :
    (Word (Fin b) × Word (Fin a)) × (Word (Fin a) × Word (Fin b)) ≃
      Word (Fin (a+b)) × Word (Fin (a+b)) :=
  let E : (Word (Fin b) × Word (Fin a)) × (Word (Fin a) × Word (Fin b)) ≃
      (Word (Fin a) × Word (Fin b)) × (Word (Fin a) × Word (Fin b)) :=
    ⟨fun q => ((q.2.1,q.1.1),(q.1.2,q.2.2)),
     fun q => ((q.1.2,q.2.1),(q.1.1,q.2.2)),
     by rintro ⟨⟨v,u⟩,⟨x,y⟩⟩; rfl,
     by rintro ⟨⟨x,v⟩,⟨u,y⟩⟩; rfl⟩
  E.trans ((Fin.appendEquiv a b).prodCongr (Fin.appendEquiv a b))

lemma frameSplit_apply (q : (Word (Fin b) × Word (Fin a)) × (Word (Fin a) × Word (Fin b))) :
    frameSplit a b q = (Fin.append q.2.1 q.1.1,Fin.append q.1.2 q.2.2) := rfl

@[simp] lemma lo_append (u : Word (Fin a)) (v : Word (Fin b)) :
    Low a b (Fin.append u v) = u := by
  funext i
  exact Fin.append_left u v i

@[simp] lemma hi_append (u : Word (Fin a)) (v : Word (Fin b)) :
    High a b (Fin.append u v) = v := by
  funext i
  exact Fin.append_right u v i

lemma strip_error : ∀ l r p q target : Bool,
    ((p ^^ q) ≠ ((l ^^ r) ^^ target)) ↔ (((p ^^ l) ^^ (q ^^ r)) ≠ target) := by decide

end
end PEqualNP.Outside.L_lib_3278_aux

namespace PEqualNP.Outside.L_lib_3278_aux

open Finset BigOperators
open scoped Bool
open Classical
noncomputable section

variable {a b : ℕ}
abbrev Full (a b : ℕ) := Word (Fin (a+b))
abbrev LeftMsg (a : ℕ) (D : Type*) := D → Word (Fin a) → Bool
abbrev RightMsg (b : ℕ) (D : Type*) := D → Word (Fin b) → Bool → Bool

variable {D : Type*}

abbrev OutL (a b : ℕ) (D : Type*) := Fin a → Fin b → D → Word (Fin a) → Bool → Bool
abbrev OutR (a b : ℕ) (D : Type*) := Fin a → Fin b → D → Word (Fin b) → Bool → Bool

def gameError (M : Fin a → Fin b → ℕ) (X Y : Full a b → D)
    (L : LeftMsg a D) (R : RightMsg b D) (p : OutL a b D) (q : OutR a b D) : ℕ :=
  ∑ i, ∑ j, M i j *
    (univ.filter fun xy : Full a b × Full a b =>
      let x := xy.1; let y := xy.2
      let s := L (X x) (Low a b y)
      let t := R (Y y) (High a b x) s
      (p i j (X x) (Low a b y) t ^^ q i j (Y y) (High a b x) s) ≠ swapDot i j x y).card

abbrev Anchors (a b : ℕ) := Word (Fin b) × Word (Fin a)

def locL (X : Full a b → D) (L : LeftMsg a D) (z : Anchors a b) : Sender (Fin a) :=
  fun u => L (X (Fin.append u z.1)) z.2

def locR (Y : Full a b → D) (R : RightMsg b D) (z : Anchors a b) : Bool → Sender (Fin b) :=
  fun s v => R (Y (Fin.append z.2 v)) z.1 s

def locP (X : Full a b → D) (p : OutL a b D) (z : Anchors a b) :
    SiteOutput (Fin a) (Fin b) (Word (Fin a)) :=
  fun i j u t => p i j (X (Fin.append u z.1)) z.2 t ^^ phaseL i j (Fin.append u z.1) z.2

def locQ (Y : Full a b → D) (q : OutR a b D) (z : Anchors a b) :
    SiteOutput (Fin a) (Fin b) (Word (Fin b)) :=
  fun i j v s => q i j (Y (Fin.append z.2 v)) z.1 s ^^ phaseR j (Fin.append z.2 v) z.1

set_option maxHeartbeats 900000 in
lemma gameError_cell (X Y : Full a b → D) (L : LeftMsg a D) (R : RightMsg b D)
    (p : OutL a b D) (q : OutR a b D) (i : Fin a) (j : Fin b) :
    (univ.filter fun xy : Full a b × Full a b =>
      let x := xy.1; let y := xy.2
      let s := L (X x) (Low a b y)
      let t := R (Y y) (High a b x) s
      (p i j (X x) (Low a b y) t ^^ q i j (Y y) (High a b x) s) ≠ swapDot i j x y).card =
    ∑ z : Anchors a b, cellError (locL X L z) (locR Y R z)
      (fun u => u i) (fun v => v j) (locP X p z i j) (locQ Y q z i j) := by
  rw [card_filter]
  let g : Full a b × Full a b → ℕ := fun xy =>
    let x := xy.1; let y := xy.2
    let s := L (X x) (Low a b y)
    let t := R (Y y) (High a b x) s
    if (p i j (X x) (Low a b y) t ^^ q i j (Y y) (High a b x) s) ≠ swapDot i j x y then 1 else 0
  change ∑ xy, g xy = _
  calc
    (∑ xy, g xy) = ∑ z, g (frameSplit a b z) := (Equiv.sum_comp (frameSplit a b) g).symm
    _ = ∑ z : Anchors a b, ∑ uv : Word (Fin a) × Word (Fin b), g (frameSplit a b (z,uv)) :=
      Fintype.sum_prod_type _
    _ = _ := ?_
  apply sum_congr rfl
  intro z _
  rw [cellError,card_filter]
  apply sum_congr (by ext uv; simp only [mem_univ])
  intro uv _
  simp only [g,frameSplit_apply,lo_append,hi_append,locL,locR,locP,locQ,swapDot_split,strip_error]
  rw [lo_append,hi_append]
  split
  · rename_i hh
    exact (if_pos hh).symm
  · rename_i hh
    exact (if_neg hh).symm

lemma gameError_split (M : Fin a → Fin b → ℕ) (X Y : Full a b → D)
    (L : LeftMsg a D) (R : RightMsg b D) (p : OutL a b D) (q : OutR a b D) :
    gameError M X Y L R p q =
      ∑ z : Anchors a b, localError M (locL X L z) (locR Y R z) (locP X p z) (locQ Y q z) := by
  unfold gameError localError
  simp only [gameError_cell,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Anchors a b)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset (Anchors a b)))]

lemma sum_anchor_const (d : ℕ) : (∑ _ : Anchors a b, d) = 2^(a+b)*d := by
  simp only [sum_const,card_univ,smul_eq_mul]
  change Fintype.card ((Fin b → Bool) × (Fin a → Bool)) * d = _
  rw [Fintype.card_prod,Fintype.card_pi_const,Fintype.card_pi_const,Fintype.card_bool,pow_add]
  ac_rfl

theorem game_lower (M : Fin a → Fin b → ℕ) (X Y : Full a b → D)
    (w : Fin a → ℕ) (cut : ℕ)
    (opt : ∀ L R, bitScore M (firstBit w cut) ≤ protocolCost M L R)
    (L : LeftMsg a D) (R : RightMsg b D) (p : OutL a b D) (q : OutR a b D) :
    2^(a+b)*bitScore M (firstBit w cut) ≤ gameError M X Y L R p q := by
  rw [gameError_split,←sum_anchor_const (a:=a) (b:=b)]
  apply sum_le_sum
  intro z _
  exact (opt (locL X L z) (locR Y R z)).trans (localError_lower _ _ _ _ _)

theorem game_upper (M : Fin a → Fin b → ℕ) (X Y : Full a b → D)
    (hX : Function.Injective X) (hY : Function.Injective Y) (w : Fin a → ℕ) (cut : ℕ) :
    ∃ (L : LeftMsg a D) (R : RightMsg b D) (p : OutL a b D) (q : OutR a b D),
      (∀ x y, L (X x) (Low a b y) = firstBit w cut (Low a b x) ∧
        ∀ s, R (Y y) (High a b x) s = chooseReply (bitPrice M (firstBit w cut) s) (High a b y)) ∧
      gameError M X Y L R p q = 2^(a+b)*bitScore M (firstBit w cut) := by
  let f := firstBit w cut
  let g := fun s => chooseReply (bitPrice M f s)
  let dx := Function.invFun X
  let dy := Function.invFun Y
  have dxX (x : Full a b) : dx (X x) = x := Function.leftInverse_invFun hX x
  have dyY (y : Full a b) : dy (Y y) = y := Function.leftInverse_invFun hY y
  let L : LeftMsg a D := fun x _ => f (Low a b (dx x))
  let R : RightMsg b D := fun y _ s => g s (High a b (dy y))
  let p : OutL a b D := fun i j x u t =>
    pinnedLeft f i (Low a b (dx x)) t ^^ phaseL i j (dx x) u
  let q : OutR a b D := fun _ j y v s =>
    pinnedRight j (High a b (dy y)) s ^^ phaseR j (dy y) v
  refine ⟨L,R,p,q,?_,?_⟩
  · intro x y
    exact ⟨by simp only [L,dxX,f],fun s => by simp only [R,dyY,g,f]⟩
  · rw [gameError_split,←sum_anchor_const (a:=a) (b:=b)]
    apply sum_congr rfl
    intro z _
    have eL : locL X L z = f := by
      funext u
      simp only [locL,L,dxX,lo_append]
    have eR : locR Y R z = g := by
      funext s v
      simp only [locR,R,dyY,hi_append]
    have eP : locP X p z = fun i _ => pinnedLeft f i := by
      funext i j u t
      simp only [locP,p,dxX,lo_append,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    have eQ : locQ Y q z = fun _ j => pinnedRight j := by
      funext i j v s
      simp only [locQ,q,dyY,hi_append,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rw [eL,eR,eP,eQ,localError_pinned]
    exact right_pinned_exact M f

lemma bitScore_load (M : Fin a → Fin b → ℕ) (L : Sender (Fin a)) :
    bitScore M L = ∑ s : Bool, ∑ v : Word (Fin b),
      min (cutLoad (bitPrice M L s) v false) (cutLoad (bitPrice M L s) v true) := by
  unfold bitScore twoCost minimumAt
  apply sum_congr rfl
  intro s _
  apply sum_congr (by ext v; simp only [mem_univ])
  intro v _
  rw [mismatch_zeros_load,mismatch_ones_load,min_comm]

lemma mem_filter_flexible {T : Type*} {p : T → Prop} {d : DecidablePred p}
    {s : Finset T} {x : T} : x ∈ @Finset.filter T p d s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter T p d s x

lemma mem_univ_flexible {T : Type*} {f : Fintype T} {x : T} :
    x ∈ @Finset.univ T f := @Finset.mem_univ T f x

end
end PEqualNP.Outside.L_lib_3278_aux

open PEqualNP.Outside.L_lib_3278_aux in
set_option maxHeartbeats 1800000 in
theorem PEqualNP.Outside.L_lib_3278 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
      ∀ lowBits highBits : ℕ, 0 < lowBits → 0 < highBits → ∀ split : lowBits+highBits=k,
        let A := Fin lowBits
        let B := Fin highBits
        let U := A → Bool
        let Vb := B → Bool
        let lo := fun i : A => Fin.cast split (Fin.castAdd highBits i)
        let hi := fun j : B => Fin.cast split (Fin.natAdd lowBits j)
        let low := fun (x : W) (i : A) => x (lo i)
        let high := fun (x : W) (j : B) => x (hi j)
        ∀ M : A → B → ℕ,
          let mass := fun (w : A → ℕ) (u : U) => ∑ i : A, if u i then w i else 0
          let firstBit := fun (w : A → ℕ) (cut : ℕ) (u : U) => decide (cut ≤ mass w u)
          let miss := fun (w : A → ℕ) (cut : ℕ) (sbit : Bool) (i : A) =>
            (Finset.univ.filter (fun u : U => firstBit w cut u = sbit ∧ u i ≠ sbit)).card
          let prices := fun (w : A → ℕ) (cut : ℕ) (sbit : Bool) (j : B) =>
            ∑ i : A, M i j * miss w cut sbit i
          let load := fun (w : A → ℕ) (cut : ℕ) (sbit : Bool) (v : Vb) (val : Bool) =>
            ∑ j : B, if v j = val then prices w cut sbit j else 0
          let reply := fun (w : A → ℕ) (cut : ℕ) (sbit : Bool) (v : Vb) =>
            decide (load w cut sbit v false ≤ load w cut sbit v true)
          let score := fun (w : A → ℕ) (cut : ℕ) =>
            ∑ sbit : Bool, ∑ v : Vb, min (load w cut sbit v false) (load w cut sbit v true)
          let bounded := fun (w : A → ℕ) (cut : ℕ) =>
            (∀ i, w i ≤ 2^highBits * ∑ j : B, M i j) ∧
            cut ≤ 2^(highBits-1) * ∑ i : A, ∑ j : B, M i j
          let LMsg := Finset E → U → Bool
          let RMsg := Finset E → Vb → Bool → Bool
          let LOut := A → B → Finset E → U → Bool → Bool
          let ROut := A → B → Finset E → Vb → Bool → Bool
          let err := fun (L : LMsg) (R : RMsg) (p : LOut) (q : ROut) =>
            ∑ i : A, ∑ j : B, M i j *
              (Finset.univ.filter (fun xy : W × W =>
                let x := xy.1
                let y := xy.2
                let sbit := L (X x) (low y)
                let tbit := R (Y y) (high x) sbit
                let out := Bool.xor (p i j (X x) (low y) tbit) (q i j (Y y) (high x) sbit)
                ¬ (out = true ↔ good (X x ∪ Y y ∪ C (Equiv.swap (lo i) (hi j)))))).card
          ∃ (w : A → ℕ) (cut : ℕ), bounded w cut ∧
            (∀ z tcut, bounded z tcut → score w cut ≤ score z tcut) ∧
            (∀ L R p q, 2^k * score w cut ≤ err L R p q) ∧
            ∃ L R p q, (∀ x y, L (X x) (low y) = firstBit w cut (low x) ∧
                         ∀ sbit, R (Y y) (high x) sbit = reply w cut sbit (high y)) ∧
                       err L R p q = 2^k * score w cut) := by
  intro m len n V E s l t r hs ht F good k hk hroom I W dot
  classical
  have room : 24*k+2 ≤ 2*m+1+1 := by
    change 24*k+16 ≤ 2*m+1+1 at hroom
    omega
  obtain ⟨X,Y,C,hX,hY,disj,near,shape⟩ := SwitchFamily.permuted_paths m k room s l t r hs ht
  let unionC (D G : Finset E) : Finset E := by
    letI : DecidableEq E := fun a b => Classical.propDecidable (a=b)
    exact D ∪ G
  let diffC (D G : Finset E) : Finset E := by
    letI : DecidableEq E := fun a b => Classical.propDecidable (a=b)
    exact D \ G
  let swapC (i j : Fin k) : Equiv.Perm (Fin k) :=
    @Equiv.swap _ (fun a b => Classical.propDecidable (a=b)) i j
  have eUnion (D G : Finset E) : unionC D G = D ∪ G := by
    ext d
    exact (@Finset.mem_union _ (fun a b => Classical.propDecidable (a=b)) _ _ _).trans Finset.mem_union.symm
  have eDiff (D G : Finset E) : diffC D G = D \ G := by
    ext d
    exact (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a=b)) _ _ _).trans Finset.mem_sdiff.symm
  have eSwap (i j : Fin k) : swapC i j = Equiv.swap i j :=
    congrArg (fun d => @Equiv.swap (Fin k) d i j) (Subsingleton.elim _ _)
  have eDot (x y : W) : dot x y = SwitchFamily.dotBit x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [dot,SwitchFamily.dotBit,SpanningPathWhole.parity,decide_eq_true_eq]
    apply Iff.of_eq
    congr 3
    ext i
    simp only [mem_filter_flexible,mem_univ_flexible,true_and]
  have exactShape (π : Equiv.Perm I) (x y : W) :
      SpanningPathFrame.PairPaths (m:=m) s l t r (unionC (unionC (X x) (Y y)) (C π)) ∧
      (good (unionC (unionC (X x) (Y y)) (C π)) ↔ dot x (fun i => y (π i)) = true) := by
    rw [eUnion,eUnion,eDot]
    exact shape π x y
  refine ⟨X,Y,C,hX,hY,disj,?_,?_,?_⟩
  · intro i j
    change (diffC (C (swapC i j)) (C 1)).card + (diffC (C 1) (C (swapC i j))).card ≤ 64
    rw [eDiff,eDiff,eSwap]
    exact near i j
  · intro π x y
    obtain ⟨hp,hg⟩ := exactShape π x y
    constructor
    · dsimp only [F]
      rw [@Finset.mem_filter _ _ (fun Z => Classical.propDecidable _)]
      refine ⟨Finset.mem_univ _,?_⟩
      simpa only [SpanningPathFrame.PairPaths,SpanningPathFrame.Traverses,Prod.forall,
        SpanningPathFrame.Joins,SpanningPathFrame.before,SpanningPathFrame.after,len] using hp
    · exact hg
  · intro lowBits highBits lowPos highPos split A B U Vb lo hi low high M mass firstBit miss
      prices load reply score bounded LMsg RMsg LOut ROut err
    subst k
    let threshold := @PEqualNP.Outside.L_lib_3278_aux.firstBit A _
    have eqFirst (w : A → ℕ) (cut : ℕ) (u : U) :
        firstBit w cut u = threshold w cut u := by
      apply Bool.eq_iff_iff.mpr
      simp only [firstBit,threshold,PEqualNP.Outside.L_lib_3278_aux.firstBit,decide_eq_true_eq]
      have hm : mass w u = PEqualNP.Outside.L_lib_3278_aux.mass w u := by
        unfold mass PEqualNP.Outside.L_lib_3278_aux.mass
        apply Finset.sum_congr rfl
        intro i _
        cases hu : u i <;> simp [hu]
      rw [hm]
    have eqPrice (w : A → ℕ) (cut : ℕ) (sbit : Bool) (j : B) :
        prices w cut sbit j = bitPrice M (threshold w cut) sbit j := by
      dsimp only [prices,miss,bitPrice,missFor]
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun D : Finset U => M i j * D.card)
      ext u
      simp only [mem_filter_flexible,mem_univ_flexible,true_and,eqFirst]
    have eqLoad (w : A → ℕ) (cut : ℕ) (sbit : Bool) (v : Vb) (val : Bool) :
        load w cut sbit v val = cutLoad (bitPrice M (threshold w cut) sbit) v val := by
      dsimp only [load,cutLoad]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : v j = val
      · simp only [if_pos h,eqPrice]
      · simp only [if_neg h]
    have eqReply (w : A → ℕ) (cut : ℕ) (sbit : Bool) (v : Vb) :
        reply w cut sbit v = chooseReply (bitPrice M (threshold w cut) sbit) v := by
      apply Bool.eq_iff_iff.mpr
      simp only [reply,chooseReply,decide_eq_true_eq,eqLoad]
    have eqScore (w : A → ℕ) (cut : ℕ) : score w cut = bitScore M (threshold w cut) := by
      rw [bitScore_load]
      dsimp only [score]
      apply Finset.sum_congr rfl
      intro sbit _
      apply Finset.sum_congr (by ext v; simp only [Finset.mem_univ])
      intro v _
      rw [eqLoad,eqLoad]
    have eqErr (L : LMsg) (R : RMsg) (p : LOut) (q : ROut) :
        err L R p q = gameError M X Y L R p q := by
      dsimp only [err,gameError]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun D : Finset (W × W) => M i j * D.card)
      ext ⟨x,y⟩
      have hc : good (unionC (unionC (X x) (Y y)) (C (swapC (lo i) (hi j)))) ↔ swapDot i j x y = true := by
        rw [(exactShape (swapC (lo i) (hi j)) x y).2,eSwap,eDot]
        rfl
      simp only [mem_filter_flexible,mem_univ_flexible,true_and]
      let out := (p i j (X x) (low y) (R (Y y) (high x) (L (X x) (low y)))) ^^
        q i j (Y y) (high x) (L (X x) (low y))
      change ¬ (out = true ↔ good (unionC (unionC (X x) (Y y)) (C (swapC (lo i) (hi j))))) ↔
        out ≠ swapDot i j x y
      rw [hc]
      exact not_congr Bool.eq_iff_iff.symm
    obtain ⟨w,cut,hfit,hbest,hall⟩ := threshold_optimum highPos M
    refine ⟨w,cut,hfit,?_,?_,?_⟩
    · intro z c hf
      rw [eqScore,eqScore]
      exact hbest z c hf
    · intro L R p q
      rw [eqScore,eqErr]
      exact game_lower M X Y w cut hall L R p q
    · obtain ⟨L,R,p,q,hMsg,hErr⟩ := game_upper M X Y hX hY w cut
      refine ⟨L,R,p,q,?_,?_⟩
      · intro x y
        exact ⟨(hMsg x y).1.trans (eqFirst w cut _).symm,
          fun sbit => ((hMsg x y).2 sbit).trans (eqReply w cut sbit _).symm⟩
      · rw [eqErr,eqScore]
        exact hErr
