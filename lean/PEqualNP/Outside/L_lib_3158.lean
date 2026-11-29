import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3158_aux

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

section

namespace SwitchFamily
open Finset

variable {k : ℕ} {E B : Type*} [DecidableEq E] [DecidableEq B]
variable (base : Finset E) (enc : Key k ↪ E) (clean : ∀ z, enc z ∉ base)
variable (owner : Fin k → Bool → B) (bank : E → B)
variable (named : ∀ z : Key k, bank (enc z) = owner z.1 (decide (z.2.1=2)))

def familyMember (v : Symbol k) : Finset E := base ∪ univ.image (fun z => enc (liveKey v z))

def edgeTest (i : Fin k) (side : Bool) : E := enc (i,(if side then 2 else 0),false,true)

include clean in
theorem present (v : Symbol k) (z : Key k) :
    enc z ∈ familyMember base enc v ↔ z.2.2.2 = (z.2.2.1 ^^ control (v z.1) z.2.1) := by
  simp only [familyMember,mem_union,clean,false_or,mem_image,mem_univ,true_and,Function.Embedding.apply_eq_iff_eq,
    Prod.exists]
  rcases z with ⟨i,g,a,b⟩
  simp [liveKey,eq_comm]

def atSide (p : Bool × Bool) (s : Bool) := if s then p.2 else p.1

include clean in
theorem edge_read (v : Symbol k) (i : Fin k) (s : Bool) :
    atSide (v i) s = (s ^^ !(decide (edgeTest enc i s ∈ familyMember base enc v))) := by
  have e := present base enc clean v (i,(if s then 2 else 0),false,true)
  cases s <;> simp [edgeTest,atSide,control] at e ⊢ <;> simp [e]

include named in
omit [DecidableEq E] [DecidableEq B] in
theorem key_bank (i : Fin k) (s : Bool) : bank (edgeTest enc i s) = owner i s := by
  cases s
  · exact named (i,0,false,true)
  · exact named (i,2,false,true)

def agrees (S : Finset B) (v w : Symbol k) : Prop :=
  ∀ i s, owner i s ∈ S → atSide (v i) s = atSide (w i) s

include clean named in
theorem view_eq (S : Finset B) (v w : Symbol k) :
    (familyMember base enc v).filter (fun e => bank e ∈ S) =
    (familyMember base enc w).filter (fun e => bank e ∈ S) ↔ agrees owner S v w := by
  constructor
  · intro eq i s hs
    have he : bank (edgeTest enc i s) ∈ S := by rwa [key_bank enc owner bank named]
    have hmem : edgeTest enc i s ∈ familyMember base enc v ↔ edgeTest enc i s ∈ familyMember base enc w := by
      simpa [he] using Finset.ext_iff.mp eq (edgeTest enc i s)
    rw [edge_read base enc clean v,edge_read base enc clean w]
    simp only [hmem]
  · intro agree
    apply Finset.ext
    intro e
    by_cases own : bank e ∈ S
    · simp only [mem_filter,own,and_true]
      by_cases iskey : ∃ z, enc z=e
      · obtain ⟨⟨i,g,a,b⟩,rfl⟩ := iskey
        rw [present base enc clean, present base enc clean]
        have ho := named (i,g,a,b)
        rw [ho] at own
        have := agree i (decide (g=2)) own
        by_cases hg : g=2 <;> simp [control,atSide,hg] at this ⊢ <;> rw [this]
      · have off (u : Symbol k) : e ∉ univ.image (fun z => enc (liveKey u z)) := by
          intro h
          obtain ⟨z,_,hz⟩ := mem_image.mp h
          exact iskey ⟨_,hz⟩
        simp [familyMember,off]
    · simp [own]

end SwitchFamily

end

section

namespace SwitchFamily
open Finset
variable {k : ℕ} {E B : Type*} [DecidableEq E] [DecidableEq B]
variable (base : Finset E) (enc : Key k ↪ E) (clean : ∀ z, enc z ∉ base)
variable (owner : Fin k → Bool → B) (bank : E → B)
variable (named : ∀ z : Key k, bank (enc z) = owner z.1 (decide (z.2.1=2)))

abbrev Port (k : ℕ) := Fin k × Bool

def plane (k : ℕ) : Symbol k ≃ (Port k → Bool) where
  toFun v z := atSide (v z.1) z.2
  invFun f i := (f (i,false),f (i,true))
  left_inv _ := rfl
  right_inv f := funext fun ⟨_,s⟩ => by cases s <;> rfl

def selected (S : Finset B) : Finset (Port k) := univ.filter fun z => owner z.1 z.2 ∈ S

def H := univ.image (familyMember base enc)

include clean in
theorem family_inj : Function.Injective (familyMember base enc) := by
  intro v w h
  apply (plane k).injective
  funext ⟨i,s⟩
  change atSide (v i) s = atSide (w i) s
  rw [edge_read base enc clean v,edge_read base enc clean w,h]

include clean in
theorem card_H : (H base enc).card = 4^k := by simp [H,Finset.card_image_of_injective _ (family_inj base enc clean),Symbol,Fintype.card_prod]

include clean named in
theorem card_view (S : Finset B) :
    ((H base enc).image (fun D => D.filter (fun e => bank e ∈ S))).card = 2^(selected owner S).card := by
  classical
  let V := selected owner S
  let cut := fun (s : Symbol k) => (familyMember base enc s).filter (fun e => bank e ∈ S)
  let complete := fun (f : V → Bool) => (plane k).symm (fun z => if hz : z ∈ V then f ⟨z,hz⟩ else false)
  let read := fun (s : Symbol k) (i : V) => plane k s i.1
  have section_eq (f : V → Bool) : read (complete f) = f := by
    funext i
    simp [read,complete,i.2]
  have eq (v w : Symbol k) : cut v = cut w ↔ read v = read w := by
    apply (view_eq base enc clean owner bank named S v w).trans
    constructor
    · intro z
      funext i
      exact z i.1.1 i.1.2 (mem_filter.mp i.2).2
    · intro e i s hs
      exact congrFun e ⟨(i,s),mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hi : Function.Injective (fun f => cut (complete f)) := by
    intro f g e
    simpa only [section_eq] using (eq _ _).mp e
  have same : univ.image cut = univ.image (fun f => cut (complete f)) := by
    apply Finset.ext
    intro e
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨read v,mem_univ _,(eq _ _).mpr (section_eq _)⟩
    · intro h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_univ _)
  rw [H,image_image]
  change (univ.image cut).card = _
  rw [same,card_image_of_injective _ hi]
  simp [V]

end SwitchFamily

end

section

namespace InnerRect

variable {α : Type*} [DecidableEq α] [Fintype α]

def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

def parity (q : Finset α) (y : α → Bool) : ℝ :=
  ∏ i, if i ∈ q then bitSign (y i) else 1

theorem orthogonal (q r : Finset α) :
    (∑ y : α → Bool, parity q y * parity r y) =
      if q = r then (Fintype.card (α → Bool) : ℝ) else 0 := by
  classical
  let f (i : α) (b : Bool) :=
    (if i ∈ q then bitSign b else 1) * (if i ∈ r then bitSign b else 1)
  simp only [parity, ← Finset.prod_mul_distrib]
  change (∑ y : α → Bool, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum f]
  by_cases h : q = r
  · subst r
    have two (i : α) : ∑ b : Bool, f i b = 2 := by
      by_cases hi : i ∈ q <;> norm_num [f, bitSign, Fintype.univ_bool, hi]
    simp_rw [two]
    simp
  · have hm : ∃ i : α, ¬ (i ∈ q ↔ i ∈ r) := by
      by_contra! he
      exact h (Finset.ext he)
    obtain ⟨i, hi⟩ := hm
    have zero : ∑ b : Bool, f i b = 0 := by
      by_cases hq : i ∈ q <;> by_cases hr : i ∈ r
      all_goals simp_all [f, bitSign, Fintype.univ_bool]
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero

theorem rectangle_card (A : Finset (Finset α)) (B : Finset (α → Bool))
    (L : Finset α → Bool) (R : (α → Bool) → Bool)
    (h : ∀ x ∈ A, ∀ y ∈ B, parity x y = bitSign (L x) * bitSign (R y)) :
    A.card * B.card ≤ 2 ^ Fintype.card α := by
  classical
  let g (y : α → Bool) := ∑ x ∈ A, bitSign (L x) * parity x y
  have gs (y) (hy : y ∈ B) : g y = A.card * bitSign (R y) := by
    have hx (x) (hm : x ∈ A) : bitSign (L x) * parity x y = bitSign (R y) := by
      rw [h x hm y hy, ← mul_assoc, ← sq, bitSign_sq, one_mul]
    simp [g, Finset.sum_congr rfl hx, nsmul_eq_mul]
  have total : (∑ y, g y ^ 2) = (A.card : ℝ) * 2 ^ Fintype.card α := by
    simp only [g, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (α → Bool)))]
    have swap (x z : Finset α) : (∑ y, bitSign (L x) * parity x y * (bitSign (L z) * parity z y)) =
        bitSign (L x) * bitSign (L z) * (∑ y, parity x y * parity z y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [swap, orthogonal]
    simp [mul_ite, ← sq, bitSign_sq, nsmul_eq_mul]
  have low : (∑ y ∈ B, g y ^ 2) ≤ ∑ y, g y ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have inside (y) (hy : y ∈ B) : g y ^ 2 = (A.card : ℝ) ^ 2 := by
    rw [gs y hy, mul_pow, bitSign_sq, mul_one]
  rw [Finset.sum_congr rfl inside, Finset.sum_const, nsmul_eq_mul, total] at low
  by_cases ha : A.card = 0
  · simp [ha]
  · have hp : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero ha
    have aux : (A.card : ℝ) * B.card ≤ (2 : ℝ) ^ Fintype.card α := by
      apply (le_of_mul_le_mul_left _ hp)
      nlinarith only [low]
    exact_mod_cast aux

end InnerRect

end

section

namespace XorDialogue
variable {X Y : Type*}

abbrev History := List Bool
abbrev PairWord := List (Bool × Bool)

def announce (a : Bool × Bool) (h : History) : History := (a.1 ^^ a.2) :: h

def trace (stop : History → Bool) (left : History → X → Bool) (right : History → Y → Bool)
    (x : X) (y : Y) : ℕ → History → PairWord
  | 0, _ => []
  | n+1, h =>
    if stop h then [] else
      let a := (left h x, right h y)
      a :: trace stop left right x y n (announce a h)

variable (stop : History → Bool) (left : History → X → Bool) (right : History → Y → Bool)

theorem prefix_unique (x x' : X) (y y' : Y) (n : ℕ) (h : History)
    (hp : trace stop left right x y n h <+: trace stop left right x' y' n h) :
    trace stop left right x y n h = trace stop left right x' y' n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hs : stop h
    · simp [trace, hs]
    · simp only [trace, hs, Bool.false_eq_true, ↓reduceIte, List.cons_prefix_cons] at hp
      obtain ⟨eq, sub⟩ := hp
      simp only [trace, hs, Bool.false_eq_true, ↓reduceIte]
      rw [eq] at sub ⊢
      rw [ih _ sub]

theorem cross (x x' : X) (y y' : Y) (n : ℕ) (h : History)
    (he : trace stop left right x y n h = trace stop left right x' y' n h) :
    trace stop left right x y' n h = trace stop left right x y n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    by_cases hs : stop h
    · simp [trace, hs]
    · simp only [trace, hs, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at he ⊢
      obtain ⟨eq, tail⟩ := he
      have er := congrArg Prod.snd eq
      dsimp only at er
      refine ⟨Prod.ext rfl er.symm, ?_⟩
      rw [← eq] at tail
      rw [← er, ih _ tail]

def publicHistory (w : PairWord) (h : History) : History := w.foldl (fun v a => announce a v) h

theorem public_length (w : PairWord) (h : History) : (publicHistory w h).length = w.length + h.length := by
  induction w generalizing h with
  | nil => simp [publicHistory]
  | cons a w ih =>
    change (publicHistory w (announce a h)).length = _
    rw [ih]
    simp [announce]
    omega

def update (x : X) (y : Y) (h : History) : History :=
  if stop h then h else announce (left h x, right h y) h

theorem public_iterate (x : X) (y : Y) (n : ℕ) (h : History) :
    publicHistory (trace stop left right x y n h) h = (update stop left right x y)^[n] h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hs : stop h
    · have eq : update stop left right x y h = h := by simp [update, hs]
      rw [eq]
      simpa [trace, hs, publicHistory] using (Function.iterate_fixed eq n).symm
    · simpa [trace, hs, update, publicHistory] using ih (announce (left h x, right h y) h)

theorem fold_iterate (f : History → History) (n : ℕ) (h : History) :
    (List.range n).foldl (fun v _ => f v) h = f^[n] h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

theorem public_fold (x : X) (y : Y) (n : ℕ) :
    publicHistory (trace stop left right x y n []) [] =
      (List.range n).foldl (fun h _ => if stop h then h else (left h x ^^ right h y) :: h) [] := by
  rw [public_iterate, ← fold_iterate]
  rfl

end XorDialogue

end

section

namespace XorDialogue

def Runs {X Y : Type*} (target : X → Y → Bool) (time : X → Y → ℕ) : Prop :=
  ∃ (cap : ℕ) (stop : History → Bool) (sendL : History → X → Bool) (sendR : History → Y → Bool)
    (outL : History → X → Bool) (outR : History → Y → Bool), ∀ x y,
      let tr := (List.range cap).foldl (fun h _ => if stop h then h else (sendL h x ^^ sendR h y) :: h) []
      stop tr = true ∧ time x y = tr.length ∧ (outL tr x ^^ outR tr y) = target x y

def word (msg : ℕ → Bool) (n : ℕ) := ((List.range n).map msg).reverse

theorem word_next (msg : ℕ → Bool) (n : ℕ) : word msg (n+1) = msg n :: word msg n := by
  simp [word,List.range_succ]

theorem word_length (msg : ℕ → Bool) (n : ℕ) : (word msg n).length = n := by simp [word]

def readAt (w : History) (i : ℕ) : Bool := w.reverse.getD i false

theorem readAt_word (msg : ℕ → Bool) {i n : ℕ} (hi : i < n) : readAt (word msg n) i = msg i := by
  simp [readAt,word,List.getD_eq_getElem?_getD,List.getElem?_range hi]

private theorem scheduled {X Y : Type*} (N : ℕ) (left : ℕ → X → Bool) (right : ℕ → Y → Bool)
    (stop : History → Bool) (target : X → Y → Bool) (time : X → Y → ℕ)
    (ol : History → X → Bool) (orr : History → Y → Bool)
    (ready : ∀ x y,
      let msg := fun j => left j x ^^ right j y
      time x y ≤ N ∧ (∀ j < time x y, stop (word msg j) = false) ∧
      stop (word msg (time x y)) = true ∧
      (ol (word msg (time x y)) x ^^ orr (word msg (time x y)) y) = target x y) :
    Runs target time := by
  refine ⟨N,stop,(fun h => left h.length),(fun h => right h.length),ol,orr,?_⟩
  intro x y
  let msg := fun j => left j x ^^ right j y
  let step := fun (h : History) => if stop h then h else msg h.length :: h
  obtain ⟨leN,go,done,correct⟩ := ready x y
  have iter (k : ℕ) (hk : k ≤ time x y) : step^[k] [] = word msg k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have now : stop (word msg k) = false := go k (by omega)
      simp [step,now,word_length,word_next]
  have post : step (word msg (time x y)) = word msg (time x y) := by simpa [step,done]
  have full : (List.range N).foldl (fun h _ => step h) [] = word msg (time x y) := by
    rw [fold_iterate, ← Nat.sub_add_cancel leN,Function.iterate_add_apply,iter _ le_rfl]
    exact Function.iterate_fixed post _
  change stop ((List.range N).foldl (fun h _ => step h) []) = true ∧ _
  rw [full]
  exact ⟨done,(word_length ..).symm,correct⟩

abbrev PairInput (m : ℕ) := Fin m → Bool × Bool

def parityBits {m : ℕ} (f : Fin m → Bool) := (List.ofFn f).foldr (· ^^ ·) false

theorem parity_zip {m : ℕ} (f g : Fin m → Bool) :
    parityBits (fun i => f i ^^ g i) = (parityBits f ^^ parityBits g) := by
  induction m with
  | zero => simp [parityBits]
  | succ n ih =>
    simp only [parityBits,List.ofFn_succ,List.foldr_cons]
    rw [show (List.ofFn fun i : Fin n => f i.succ ^^ g i.succ).foldr (· ^^ ·) false =
        (parityBits (fun i => f i.succ) ^^ parityBits (fun i => g i.succ)) from ih _ _]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

def dot {m : ℕ} (x y : PairInput m) := parityBits fun i =>
  ((x i).1 && (y i).1) ^^ ((x i).2 && (y i).2)

def val {m : ℕ} (x : PairInput m) (j : ℕ) : Bool × Bool :=
  if h : j < m then x ⟨j,h⟩ else (false,false)

def pairedOutL {m : ℕ} (x : PairInput m) (reports : Fin m → Bool) :=
  parityBits fun i => (x i).2 && (reports i ^^ (x i).1)

def pairedOutR {m : ℕ} (y : PairInput m) (reports : Fin m → Bool) :=
  parityBits fun i => (y i).1 && (reports i ^^ (y i).2)

theorem paired_exact {m : ℕ} (x y : PairInput m) (z : Fin m → Bool)
    (hz : ∀ i, z i = ((x i).1 ^^ (y i).2)) :
    (pairedOutL x z ^^ pairedOutR y z) = dot x y := by
  unfold pairedOutL pairedOutR dot
  rw [← parity_zip]
  congr 1
  funext i
  rw [hz]
  cases x i with | mk a b => cases y i with | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fixed_realizer (m : ℕ) : Runs (@dot m) (fun _ _ => m) := by
  apply scheduled m (fun j x => (val x j).1) (fun j y => (val y j).2)
    (fun h => decide (h.length = m)) _ _ (fun h x => pairedOutL x (fun i => readAt h i))
    (fun h y => pairedOutR y (fun i => readAt h i))
  intro x y
  refine ⟨le_rfl,fun j hj => by simp [word_length,Nat.ne_of_lt hj],by simp [word_length],?_⟩
  apply paired_exact
  intro i
  rw [readAt_word _ i.isLt]
  simp [val]

def blank {m : ℕ} : PairInput m := fun _ => (false,false)

theorem parity_false {m : ℕ} : parityBits (fun _ : Fin m => false) = false := by
  induction m with
  | zero => rfl
  | succ n ih => simpa only [parityBits,List.ofFn_succ,List.foldr_cons,Bool.false_xor] using ih

theorem zero_dot {m : ℕ} (x : PairInput m) : dot blank x = false ∧ dot x blank = false := by
  simp [dot,blank,parity_false]

def shortTime {m : ℕ} (x y : PairInput m) : ℕ := if (x = blank) ↔ y ≠ blank then 1 else m+1

theorem tagged_realizer (m : ℕ) (hm : 1 ≤ m) : Runs (@dot m) shortTime := by
  classical
  let L := fun (j : ℕ) (x : PairInput m) => if j=0 then decide (x=blank) else (val x (j-1)).1
  let R := fun (j : ℕ) (y : PairInput m) => if j=0 then decide (y=blank) else (val y (j-1)).2
  let endAt := fun (h : History) => decide (h=[true] ∨ h.length=m+1)
  let ol := fun (h : History) (x : PairInput m) =>
    if h=[true] then false else pairedOutL x (fun i => readAt h (i.val+1))
  let orr := fun (h : History) (y : PairInput m) =>
    if h=[true] then false else pairedOutR y (fun i => readAt h (i.val+1))
  apply scheduled (m+1) L R endAt _ _ ol orr
  intro x y
  let msg := fun j => L j x ^^ R j y
  have w_one : word msg 1 = [decide (x=blank) ^^ decide (y=blank)] := by simp [word,msg,L,R]
  have short (hx : x = blank ↔ y ≠ blank) : shortTime x y = 1 ∧ word msg 1 = [true] ∧ dot x y = false := by
    by_cases h : x=blank
    · have hy := hx.mp h
      subst x
      simp [shortTime,hy,w_one,zero_dot]
    · have hy : y=blank := by by_contra z; exact h (hx.mpr z)
      subst y
      simp [shortTime,h,w_one,zero_dot]
  by_cases z : x=blank ↔ y≠blank
  · obtain ⟨ht,w,correct⟩ := short z
    change _ ≤ _ ∧ (∀ j < _, endAt (word msg j) = false) ∧ endAt (word msg _) = true ∧ _
    rw [ht]
    refine ⟨by omega,?_,by simp [endAt,w],?_⟩
    · intro j hj
      have : j=0 := by omega
      simp [this,word,endAt]
    · change (ol (word msg 1) x ^^ orr (word msg 1) y) = _
      simp [ol,orr,w,correct]
  · have ht : shortTime x y = m+1 := by simp [shortTime,z]
    have noFirst : word msg 1 ≠ [true] := by
      rw [w_one]
      by_cases a : x=blank <;> by_cases b : y=blank <;> simp_all
    have noHit (j : ℕ) : word msg j ≠ [true] := by
      intro e
      have : j = 1 := by simpa [word_length] using congrArg List.length e
      exact noFirst (this ▸ e)
    change _ ≤ _ ∧ (∀ j < _, endAt (word msg j) = false) ∧ endAt (word msg _) = true ∧ _
    rw [ht]
    refine ⟨le_rfl,fun j hj => by simp [endAt,word_length,noHit,Nat.ne_of_lt hj],by simp [endAt,word_length],?_⟩
    change (ol (word msg _) x ^^ orr (word msg _) y) = _
    simp only [ol,orr,noHit,↓reduceIte]
    apply paired_exact
    intro i
    rw [readAt_word msg (by have := i.isLt; omega)]
    simp [msg,L,R,val]

theorem short_count (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter (fun p : PairInput m × PairInput m => shortTime p.1 p.2 ≤ 1)).card =
      2*((2 ^ (2*m))-1) := by
  classical
  let U := Finset.univ.erase (blank (m:=m))
  have split : Finset.univ.filter (fun p : PairInput m × PairInput m => shortTime p.1 p.2 ≤ 1) =
      ({blank} ×ˢ U) ∪ (U ×ˢ {blank}) := by
    apply Finset.ext
    rintro ⟨x,y⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_product,
      Finset.mem_singleton,Finset.mem_erase,U,and_true,shortTime]
    by_cases hx : x=blank <;> by_cases hy : y=blank <;> simp [hx,hy] <;> omega
  have apart : Disjoint (({blank} : Finset (PairInput m)) ×ˢ U) (U ×ˢ {blank}) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h1 h2
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h2).1).1 (Finset.mem_singleton.mp (Finset.mem_product.mp h1).1)
  rw [split,Finset.card_union_of_disjoint apart]
  simp only [Finset.card_product,Finset.card_singleton,one_mul,mul_one]
  change _ + _ = _
  have c : U.card = 2^(2*m)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    simp [PairInput, Fintype.card_prod,pow_mul]
  omega

end XorDialogue

end

section

namespace XorDialogue
open Finset

theorem rectangle_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (stop : History → Bool) (left : History → X → Bool) (right : History → Y → Bool)
    (n : ℕ) (h : History) (w : PairWord) :
    let F := univ.filter (fun p : X × Y => trace stop left right p.1 p.2 n h = w)
    F = (F.image Prod.fst) ×ˢ (F.image Prod.snd) := by
  classical
  intro F
  ext ⟨x,y⟩
  constructor
  · intro hp
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
  · intro hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨⟨_,b⟩, hab, rfl⟩ := mem_image.mp ha
    obtain ⟨⟨a,_⟩, hba, rfl⟩ := mem_image.mp hb
    have ea := (mem_filter.mp hab).2
    have eb := (mem_filter.mp hba).2
    exact mem_filter.mpr ⟨mem_univ _, (cross stop left right _ a b _ n h (ea.trans eb.symm)).trans ea⟩

theorem fiber_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (stop : History → Bool) (left : History → Finset ι → Bool)
    (right : History → (ι → Bool) → Bool) (n : ℕ) (h : History) (w : PairWord)
    (outL : Finset ι → Bool) (outR : (ι → Bool) → Bool)
    (exactOn : ∀ x y, trace stop left right x y n h = w →
      InnerRect.parity x y = InnerRect.bitSign (outL x) * InnerRect.bitSign (outR y)) :
    (univ.filter (fun p : Finset ι × (ι → Bool) => trace stop left right p.1 p.2 n h = w)).card
      ≤ 2 ^ Fintype.card ι := by
  classical
  let F := univ.filter (fun p : Finset ι × (ι → Bool) => trace stop left right p.1 p.2 n h = w)
  have eq : F = F.image Prod.fst ×ˢ F.image Prod.snd := rectangle_eq stop left right n h w
  change F.card ≤ _
  calc
    F.card = (F.image Prod.fst).card * (F.image Prod.snd).card := congrArg card eq |>.trans (card_product _ _)
    _ ≤ _ := InnerRect.rectangle_card _ _ outL outR fun x hx y hy =>
      exactOn x y ((mem_filter.mp (eq ▸ mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ F)).2)

theorem moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (stop : History → Bool) (left : History → Finset ι → Bool)
    (right : History → (ι → Bool) → Bool) (n : ℕ) (h : History)
    (outL : PairWord → Finset ι → Bool) (outR : PairWord → (ι → Bool) → Bool)
    (hx : ∀ x y, let w := trace stop left right x y n h
      InnerRect.parity x y = InnerRect.bitSign (outL w x) * InnerRect.bitSign (outR w y)) :
    ∑ p : Finset ι × (ι → Bool), (1 : ℚ) / 4 ^ (trace stop left right p.1 p.2 n h).length
      ≤ 2 ^ Fintype.card ι := by
  classical
  let code (p : Finset ι × (ι → Bool)) := trace stop left right p.1 p.2 n h
  let C := univ.image code
  have pf : InformationTheory.IsPrefixFree (C : Set PairWord) := by
    intro a ha b hb hpre
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    exact prefix_unique stop left right _ _ _ _ _ _ hpre
  let wt (w : PairWord) : ℝ := (1 / 4) ^ w.length
  have kraft : ∑ w ∈ C, wt w ≤ 1 := by
    simpa [wt, Fintype.card_prod] using pf.finsetSum_one_div_card_pow_length_le_one
  have fiber (w : PairWord) : (univ.filter fun p => code p = w).card ≤ 2 ^ Fintype.card ι := by
    apply fiber_bound stop left right n h w (outL w) (outR w)
    intro x y hw
    simpa only [hw] using hx x y
  have total : (∑ p, wt (code p)) ≤ (2 : ℝ) ^ Fintype.card ι := by
    rw [Finset.sum_comp]
    calc
      _ ≤ ∑ w ∈ C, (2 : ℝ) ^ Fintype.card ι * wt w := by
        apply sum_le_sum
        intro w _
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber w) (by dsimp [wt]; positivity)
      _ = (2 : ℝ) ^ Fintype.card ι * (∑ w ∈ C, wt w) := (Finset.mul_sum ..).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left kraft (by positivity : (0:ℝ) ≤ 2 ^ Fintype.card ι)
  simp only [wt,code,div_pow,one_pow] at total
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact total

end XorDialogue

end

section

namespace XorDialogue

private theorem equal_cell {n a b c d : ℕ} (hn : 8 ≤ n) (hl : a+c=n) (hr : b+d=n)
    (eq : a*b=n) (bound : c*d≤n) : c*d=0 := by
  by_cases ha : a ≤ 1
  · interval_cases a
    · simp_all
      omega
    · simp_all
  by_cases hb : b ≤ 1
  · interval_cases b
    · simp_all
      omega
    · simp_all
  have hA : 2*a ≤ n := by nlinarith [Nat.mul_le_mul_left a (by omega : 2 ≤ b)]
  have hB : 2*b ≤ n := by nlinarith [Nat.mul_le_mul_right b (by omega : 2 ≤ a)]
  have hC : n ≤ 2*c := by omega
  have hD : n ≤ 2*d := by omega
  nlinarith [Nat.mul_le_mul hC hD, Nat.mul_le_mul_left n hn]

theorem two_cells {n a b c d : ℕ} (hn : 8 ≤ n) (hl : a+c=n) (hr : b+d=n)
    (first : a*b ≤ n) (second : c*d ≤ n) : a*b+c*d ≤ 2*(n-1) := by
  by_cases e : a*b=n
  · have := equal_cell hn hl hr e second
    omega
  by_cases f : c*d=n
  · have := equal_cell hn (a:=c) (b:=d) (c:=a) (d:=b) (by omega) (by omega) f first
    omega
  omega

private theorem bool_count {n : ℕ} (hn : 8 ≤ n) (a b : Bool → ℕ) (halt : Bool → Bool)
    (ha : a false + a true = n) (hb : b false + b true = n)
    (cell : ∀ u v, halt (u ^^ v) = true → a u * b v ≤ n) :
    (∑ u : Bool, ∑ v : Bool, if halt (u ^^ v) then a u * b v else 0) ≤ 2*(n-1) := by
  have sum_bool (f : Bool → ℕ) : ∑ i, f i = f false + f true := by simp [Fintype.univ_bool,add_comm]
  simp only [sum_bool, Bool.false_xor, Bool.true_xor, Bool.not_false,Bool.not_true]
  cases hf : halt false <;> cases ht : halt true <;> simp <;> try omega
  · have u := two_cells hn ha (b:=b true) (d:=b false) (by omega)
      (cell false true ht) (cell true false ht)
    omega
  · exact two_cells hn ha hb (cell false false hf) (cell true true hf)
  · have p := cell false false hf
    have q := cell true true hf
    have r := cell false true ht
    have s := cell true false ht
    nlinarith [Nat.mul_le_mul_left n hn, congrArg₂ (· * ·) ha hb]

private theorem part {Z : Type*} [Fintype Z] (f : Z → Bool) :
    (Finset.univ.filter (fun x => f x = false)).card +
    (Finset.univ.filter (fun x => f x = true)).card = Fintype.card Z := by
  rw [add_comm]
  simpa only [Bool.not_eq_true, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Z)) (p := fun x => f x = true)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev LInput (ι : Type*) := Finset ι
abbrev RInput (ι : Type*) := ι → Bool

theorem sharp_fast (hr : 3 ≤ Fintype.card ι)
    (stop : History → Bool) (left : History → LInput ι → Bool)
    (right : History → RInput ι → Bool) (n : ℕ) (h : History)
    (ol : PairWord → LInput ι → Bool) (orr : PairWord → RInput ι → Bool)
    (exactOn : ∀ x y, let t := trace stop left right x y n h
      InnerRect.parity x y = InnerRect.bitSign (ol t x) * InnerRect.bitSign (orr t y)) :
    (Finset.univ.filter (fun p : LInput ι × RInput ι => (trace stop left right p.1 p.2 n h).length ≤ 1)).card
      ≤ 2*(2 ^ Fintype.card ι-1) := by
  classical
  let N := 2 ^ Fintype.card ι
  have hn : 8 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hL : Fintype.card (LInput ι) = N := by simp [LInput,N]
  have hR : Fintype.card (RInput ι) = N := by simp [RInput,N]
  have impossible (allEmpty : ∀ x y, trace stop left right x y n h = []) : False := by
    have bound := fiber_bound stop left right n h [] (ol []) (orr []) (fun x y he => by
      simpa only [he] using exactOn x y)
    change (Finset.univ.filter (fun p : LInput ι × RInput ι => _)).card ≤ N at bound
    simp [allEmpty, Fintype.card_prod,hL,hR] at bound
    nlinarith [Nat.mul_le_mul_left N hn]
  cases n with
  | zero => exact (impossible (fun _ _ => rfl)).elim
  | succ k =>
    by_cases hs : stop h
    · exact (impossible (fun _ _ => by simp [trace,hs])).elim
    let halt (z : Bool) := decide (k=0) || stop (z::h)
    let A (u : Bool) := Finset.univ.filter (fun x : LInput ι => left h x = u)
    let B (v : Bool) := Finset.univ.filter (fun y : RInput ι => right h y = v)
    have base (u v : Bool) (st : halt (u ^^ v)) (x y) (lx : left h x = u) (ry : right h y = v) :
        trace stop left right x y (k+1) h = [(u,v)] := by
      simp only [trace, hs, Bool.false_eq_true, ↓reduceIte, lx, ry, List.cons.injEq, true_and]
      cases k with
      | zero => rfl
      | succ k =>
        have z : stop ((u ^^ v) :: h) := by simpa [halt] using st
        simp [trace,announce,z]
    have cell (u v) (st : halt (u ^^ v)) : (A u).card * (B v).card ≤ N := by
      apply InnerRect.rectangle_card (A u) (B v) (ol [(u,v)]) (orr [(u,v)])
      intro x hx y hy
      simpa only [base u v st x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2] using exactOn x y
    have fast (x y) : (trace stop left right x y (k+1) h).length ≤ 1 ↔ halt (left h x ^^ right h y) := by
      cases k with
      | zero => simp [trace,hs,halt]
      | succ k =>
        cases hy : stop ((left h x ^^ right h y) :: h) <;> simp [trace,hs,halt,announce,hy]
    let group (p : LInput ι × RInput ι) := (left h p.1,right h p.2)
    let T := Finset.univ.filter (fun p : LInput ι × RInput ι => (trace stop left right p.1 p.2 (k+1) h).length ≤ 1)
    have eq (u v : Bool) : (T.filter (fun p => group p = (u,v))) =
        if halt (u ^^ v) then A u ×ˢ B v else ∅ := by
      ext p
      by_cases m : group p = (u,v)
      · obtain ⟨lx,ry⟩ := Prod.mk.inj m
        cases hz : halt (u ^^ v) <;> simp [T,group,A,B,fast,lx,ry,hz]
      · have mm : ¬ (left h p.1 = u ∧ right h p.2 = v) := fun z => m (Prod.ext z.1 z.2)
        cases hz : halt (u ^^ v) <;> simp [T,group,A,B,mm]
    change T.card ≤ _
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := group) (fun _ _ => Finset.mem_univ _),
      Fintype.sum_prod_type]
    simp_rw [eq]
    simp only [apply_ite Finset.card,Finset.card_product,Finset.card_empty]
    exact bool_count hn (fun u => (A u).card) (fun v => (B v).card) halt
      ((part (left h)).trans hL) ((part (right h)).trans hR) cell

end XorDialogue

end

section

namespace XorDialogue
open InnerRect

theorem sign_xor (a b : Bool) : bitSign (a ^^ b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem sign_parity {m : ℕ} (f : Fin m → Bool) : bitSign (parityBits f) = ∏ i, bitSign (f i) := by
  induction m with
  | zero => simp [parityBits,bitSign]
  | succ n ih =>
    rw [Fin.prod_univ_succ,← ih]
    change bitSign ((List.ofFn f).foldr (· ^^ ·) false) = _
    rw [List.ofFn_succ,List.foldr_cons,sign_xor]
    rfl

abbrev Coords (m : ℕ) := Fin m ⊕ Fin m

def values (m : ℕ) : (Coords m → Bool) ≃ PairInput m where
  toFun f i := (f (.inl i),f (.inr i))
  invFun p := Sum.elim (fun i => (p i).1) (fun i => (p i).2)
  left_inv f := funext fun i => by cases i <;> rfl
  right_inv _ := rfl

def indicator (m : ℕ) : Finset (Coords m) ≃ (Coords m → Bool) where
  toFun s i := decide (i ∈ s)
  invFun f := Finset.univ.filter fun i => f i
  left_inv s := by ext i; simp
  right_inv f := by funext i; simp

theorem dot_sign (m : ℕ) (x : Finset (Coords m)) (y : Coords m → Bool) :
    bitSign (dot (values m (indicator m x)) (values m y)) = parity x y := by
  rw [dot, sign_parity]
  simp only [values,indicator,Equiv.coe_fn_mk, sign_xor,Finset.prod_mul_distrib,
    parity,Fintype.prod_sum_type]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i _
  · change bitSign (decide (Sum.inl i ∈ x) && y (.inl i)) = _
    by_cases h : Sum.inl i ∈ x <;> simp [h,bitSign]
  · change bitSign (decide (Sum.inr i ∈ x) && y (.inr i)) = _
    by_cases h : Sum.inr i ∈ x <;> simp [h,bitSign]

theorem runs_pull {X Y A B : Type*} {target : X → Y → Bool} {time : X → Y → ℕ}
    (run : Runs target time) (f : A → X) (g : B → Y) :
    Runs (fun a b => target (f a) (g b)) (fun a b => time (f a) (g b)) := by
  obtain ⟨N,stop,l,r,ol,orr,h⟩ := run
  exact ⟨N,stop,(fun v a => l v (f a)),(fun v b => r v (g b)),
    (fun v a => ol v (f a)),(fun v b => orr v (g b)),fun a b => h (f a) (g b)⟩

theorem runs_mask {X Y : Type*} {target : X → Y → Bool} {time : X → Y → ℕ}
    (run : Runs target time) (L : X → Bool) (R : Y → Bool) :
    Runs (fun x y => target x y ^^ L x ^^ R y) time := by
  obtain ⟨N,stop,l,r,ol,orr,h⟩ := run
  refine ⟨N,stop,l,r,(fun v x => ol v x ^^ L x),(fun v y => orr v y ^^ R y),?_⟩
  intro x y
  obtain ⟨h1,h2,h3⟩ := h x y
  refine ⟨h1,h2,?_⟩
  dsimp only
  rw [← h3]
  exact (by decide : ∀ a b c d : Bool, ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ c ^^ d)) _ _ _ _

theorem runs_cube {m : ℕ} {time : PairInput m → PairInput m → ℕ} (run : Runs dot time) :
    (∑ p : PairInput m × PairInput m, (1:ℚ) / 4 ^ time p.1 p.2) ≤ 2^(2*m) ∧
    (3 ≤ 2*m → (Finset.univ.filter (fun p : PairInput m × PairInput m => time p.1 p.2 ≤ 1)).card ≤
      2*(2^(2*m)-1)) := by
  let leq := (indicator m).trans (values m)
  let req := values m
  let pair := leq.prodCongr req
  obtain ⟨N,stop,l,r,ol,orr,hy⟩ := runs_pull run leq req
  let w (x : Finset (Coords m)) (y : Coords m → Bool) := trace stop l r x y N []
  have time_eq (x y) : time (leq x) (req y) = (w x y).length := by
    have hw := (hy x y).2.1
    rw [← public_fold, public_length] at hw
    simpa [w] using hw
  have good (x y) : parity x y = bitSign (ol (publicHistory (w x y) []) x) *
      bitSign (orr (publicHistory (w x y) []) y) := by
    have out := (hy x y).2.2
    rw [← public_fold] at out
    rw [← sign_xor, ← dot_sign]
    exact congrArg bitSign out.symm
  have size : Fintype.card (Coords m) = 2*m := by simp [Coords,two_mul]
  constructor
  · have ub := moment stop l r N [] (fun v => ol (publicHistory v [])) (fun v => orr (publicHistory v [])) good
    rw [size] at ub
    rw [← pair.sum_comp (fun p => (1:ℚ) / 4^time p.1 p.2)]
    change (∑ p : Finset (Coords m) × (Coords m → Bool), (1:ℚ)/4^(time (leq p.1) (req p.2))) ≤ _
    simpa only [time_eq,w] using ub
  · intro hr
    have ub := sharp_fast (ι := Coords m) (size.symm ▸ hr) stop l r N []
      (fun v => ol (publicHistory v [])) (fun v => orr (publicHistory v [])) good
    rw [size] at ub
    have eq := Fintype.card_congr (Equiv.subtypeEquiv pair (p := fun p => (w p.1 p.2).length ≤ 1)
        (q := fun p => time p.1 p.2 ≤ 1) (fun p => by simp [pair,time_eq]))
    simp only [Fintype.card_subtype] at eq
    change (Finset.univ.filter (fun p : Finset (Coords m) × (Coords m → Bool) => (w p.1 p.2).length ≤ 1)).card ≤ _ at ub
    rw [eq] at ub
    exact ub

end XorDialogue

end

section

namespace SwitchFamily
open Finset XorDialogue

def productParity {k : ℕ} (z : Symbol k) : Bool :=
  SpanningPathWhole.parity (univ.filter (fun i => (z i).1 && (z i).2)).card

structure NormalCut {k : ℕ} {B : Type} [DecidableEq B]
    (owner : Fin k → Bool → B) (S : Finset B) (m : ℕ) where
  A : Type
  B' : Type
  finiteA : Fintype A
  finiteB : Fintype B'
  a0 : A
  b0 : B'
  leftSign : A → Bool
  rightSign : B' → Bool
  repr : ((A × PairInput m) × (B' × PairInput m)) ≃ Symbol k
  left_view : ∀ u v, agrees owner S (repr u) (repr v) ↔ u.1 = v.1
  right_view : ∀ u v,
    (∀ i s, owner i s ∉ S → atSide (repr u i) s = atSide (repr v i) s) ↔ u.2 = v.2
  truth : ∀ u, productParity (repr u) = ((dot u.1.2 u.2.2 ^^ leftSign u.1.1) ^^ rightSign u.2.1)

end SwitchFamily

end

section

namespace SwitchFamily
open Finset XorDialogue

section
variable {k m : ℕ} {B : Type} [DecidableEq B]
variable (owner : Fin k → Bool → B) (S : Finset B)

private abbrev L := {i : Fin k // owner i false ∈ S ∧ owner i true ∈ S}
private abbrev R := {i : Fin k // owner i false ∉ S ∧ owner i true ∉ S}
private abbrev C := {i : Fin k // ¬ (owner i false ∈ S ↔ owner i true ∈ S)}
private abbrev Bits (I : Type) := I → Bool × Bool

private def flipSide (owner : Fin k → Bool → B) (S : Finset B) (i : Fin k)
    (x y : Bool) : Bool × Bool := if owner i true ∈ S then (y,x) else (x,y)

private noncomputable def stitch : ((Bits (L owner S) × (C owner S → Bool)) ×
    (Bits (R owner S) × (C owner S → Bool))) ≃ Symbol k := by
  classical
  let forward (u : (Bits (L owner S) × (C owner S → Bool)) ×
      (Bits (R owner S) × (C owner S → Bool))) (i : Fin k) :=
    if h : owner i false ∈ S then
      if h' : owner i true ∈ S then u.1.1 ⟨i,h,h'⟩
      else flipSide owner S i (u.1.2 ⟨i,by simp [h,h']⟩) (u.2.2 ⟨i,by simp [h,h']⟩)
    else if h' : owner i true ∈ S then
      flipSide owner S i (u.1.2 ⟨i,by simp [h,h']⟩) (u.2.2 ⟨i,by simp [h,h']⟩)
    else u.2.1 ⟨i,h,h'⟩
  let backward (z : Symbol k) : (Bits (L owner S) × (C owner S → Bool)) ×
      (Bits (R owner S) × (C owner S → Bool)) :=
    ((fun i => z i, fun i => atSide (z i) (decide (owner i true ∈ S))),
     (fun i => z i, fun i => atSide (z i) (!decide (owner i true ∈ S))))
  refine ⟨forward, backward, ?_, ?_⟩
  · intro u
    apply Prod.ext <;> apply Prod.ext <;> funext i
    · simp [backward,forward,i.2.1,i.2.2]
    · by_cases ht : owner i true ∈ S
      · have hf : owner i false ∉ S := by simpa [ht] using i.2
        simp [backward,forward,flipSide,atSide,ht,hf]
      · have hf : owner i false ∈ S := by simpa [ht] using i.2
        simp [backward,forward,flipSide,atSide,ht,hf]
    · simp [backward,forward,i.2.1,i.2.2]
    · by_cases ht : owner i true ∈ S
      · have hf : owner i false ∉ S := by simpa [ht] using i.2
        simp [backward,forward,flipSide,atSide,ht,hf]
      · have hf : owner i false ∈ S := by simpa [ht] using i.2
        simp [backward,forward,flipSide,atSide,ht,hf]
  · intro z
    funext i
    by_cases hf : owner i false ∈ S <;> by_cases ht : owner i true ∈ S <;>
      simp [forward,backward,flipSide,atSide,hf,ht]

private theorem stitch_left (u v : (Bits (L owner S) × (C owner S → Bool)) ×
    (Bits (R owner S) × (C owner S → Bool))) :
    agrees owner S (stitch owner S u) (stitch owner S v) ↔ u.1 = v.1 := by
  classical
  constructor
  · intro h
    apply Prod.ext <;> funext i
    · apply Prod.ext
      · simpa [stitch, atSide, i.2.1,i.2.2] using h i false i.2.1
      · simpa [stitch, atSide, i.2.1,i.2.2] using h i true i.2.2
    · by_cases ht : owner i true ∈ S
      · have hf : owner i false ∉ S := by simpa [ht] using i.2
        simpa [stitch,flipSide,atSide,hf,ht] using h i true ht
      · have hf : owner i false ∈ S := by simpa [ht] using i.2
        simpa [stitch,flipSide,atSide,hf,ht] using h i false hf
  · intro h i s hs
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    cases s <;> by_cases hf : owner i false ∈ S <;> by_cases ht : owner i true ∈ S <;>
      simp_all [stitch,flipSide,atSide]

private theorem stitch_right (u v : (Bits (L owner S) × (C owner S → Bool)) ×
    (Bits (R owner S) × (C owner S → Bool))) :
    (∀ i s, owner i s ∉ S → atSide (stitch owner S u i) s = atSide (stitch owner S v i) s) ↔
    u.2 = v.2 := by
  classical
  constructor
  · intro h
    apply Prod.ext <;> funext i
    · apply Prod.ext
      · simpa [stitch, atSide, i.2.1,i.2.2] using h i false i.2.1
      · simpa [stitch, atSide, i.2.1,i.2.2] using h i true i.2.2
    · by_cases ht : owner i true ∈ S
      · have hf : owner i false ∉ S := by simpa [ht] using i.2
        simpa [stitch,flipSide,atSide,hf,ht] using h i false hf
      · have hf : owner i false ∈ S := by simpa [ht] using i.2
        simpa [stitch,flipSide,atSide,hf,ht] using h i true ht
  · intro h i s hs
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    cases s <;> by_cases hf : owner i false ∈ S <;> by_cases ht : owner i true ∈ S <;>
      simp_all [stitch,flipSide,atSide]

private theorem sum_parts (f : Fin k → ℕ) :
    (∑ i, f i) = (∑ i : L owner S, f i) + (∑ i : R owner S, f i) + ∑ i : C owner S, f i := by
  let p := fun i => owner i false ∈ S ∧ owner i true ∈ S
  let q := fun i => owner i false ∉ S ∧ owner i true ∉ S
  let r := fun i => ¬(owner i false ∈ S ↔ owner i true ∈ S)
  have right : ((univ.filter (fun i => ¬p i)).filter q) = univ.filter q := by
    ext i
    simp only [p,q,mem_filter,mem_univ,true_and]
    tauto
  have cross : ((univ.filter (fun i => ¬p i)).filter (fun i => ¬q i)) = univ.filter r := by
    ext i
    simp only [p,q,r,mem_filter,mem_univ,true_and]
    tauto
  have split := (sum_filter_add_sum_filter_not (univ : Finset (Fin k)) p f).symm
  have split' := (sum_filter_add_sum_filter_not (univ.filter (fun i => ¬p i)) q f).symm
  rw [right,cross] at split'
  rw [split,split', ← Nat.add_assoc]
  rw [sum_subtype (p := p) (univ.filter p) (fun i => by simp) f,
    sum_subtype (p := q) (univ.filter q) (fun i => by simp) f,
    sum_subtype (p := r) (univ.filter r) (fun i => by simp) f]

private theorem stitch_product_sum (u : (Bits (L owner S) × (C owner S → Bool)) ×
    (Bits (R owner S) × (C owner S → Bool))) :
    (∑ i, ((stitch owner S u i).1 && (stitch owner S u i).2).toNat) =
      (∑ i : L owner S, ((u.1.1 i).1 && (u.1.1 i).2).toNat) +
      (∑ i : R owner S, ((u.2.1 i).1 && (u.2.1 i).2).toNat) +
      ∑ i : C owner S, (u.1.2 i && u.2.2 i).toNat := by
  classical
  rw [sum_parts owner S]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro i _
      simp [stitch,i.2.1,i.2.2]
    · apply sum_congr rfl
      intro i _
      simp [stitch,i.2.1,i.2.2]
  · apply sum_congr rfl
    intro i _
    by_cases ht : owner i true ∈ S
    · have hf : owner i false ∉ S := by simpa [ht] using i.2
      simp [stitch,flipSide,hf,ht,Bool.and_comm]
    · have hf : owner i false ∈ S := by simpa [ht] using i.2
      simp [stitch,flipSide,hf,ht]

private theorem card_true {α : Type} [Fintype α] (f : α → Bool) :
    (univ.filter (fun i => f i)).card = ∑ i, (f i).toNat := by
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  cases f i <;> rfl

private theorem parityBits_sum (f : Fin m → Bool) :
    parityBits f = SpanningPathWhole.parity (∑ i, (f i).toNat) := by
  induction m with
  | zero => simp [parityBits, SpanningPathWhole.parity]
  | succ n ih =>
      have bit : SpanningPathWhole.parity (f 0).toNat = f 0 := by cases f 0 <;> rfl
      rw [Fin.sum_univ_succ, SpanningPathWhole.parity_add, bit, ← ih (fun i : Fin n => f i.succ)]
      simp only [parityBits,List.ofFn_succ,List.foldr_cons]

private def crossingBits {I : Type} (e : Fin m ⊕ Fin m ≃ I) : PairInput m ≃ (I → Bool) where
  toFun x i := Sum.elim (fun j => (x j).1) (fun j => (x j).2) (e.symm i)
  invFun f j := (f (e (.inl j)), f (e (.inr j)))
  left_inv x := by funext j; simp
  right_inv f := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp

private theorem crossing_dot {I : Type} [Fintype I] (e : Fin m ⊕ Fin m ≃ I) (x y : PairInput m) :
    SpanningPathWhole.parity (∑ i, (crossingBits e x i && crossingBits e y i).toNat) = dot x y := by
  rw [← e.sum_comp (fun i => (crossingBits e x i && crossingBits e y i).toNat), Fintype.sum_sum_type,
    SpanningPathWhole.parity_add, dot, parity_zip, parityBits_sum, parityBits_sum]
  simp [crossingBits]

noncomputable def normalCut
    (count : 2*m = (univ.filter (fun i => ¬(owner i false ∈ S ↔ owner i true ∈ S))).card) :
    NormalCut owner S m := by
  classical
  let e : Fin m ⊕ Fin m ≃ C owner S := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    rw [Fintype.card_subtype]
    omega)
  let l := (Equiv.refl (Bits (L owner S))).prodCongr (crossingBits e)
  let r := (Equiv.refl (Bits (R owner S))).prodCongr (crossingBits e)
  let lr := l.prodCongr r
  let leftSign (f : Bits (L owner S)) := SpanningPathWhole.parity (∑ i, ((f i).1 && (f i).2).toNat)
  let rightSign (f : Bits (R owner S)) := SpanningPathWhole.parity (∑ i, ((f i).1 && (f i).2).toNat)
  refine ⟨Bits (L owner S), Bits (R owner S), inferInstance, inferInstance,
    (fun _ => (false,false)), (fun _ => (false,false)), leftSign, rightSign,
    lr.trans (stitch owner S), ?_, ?_, ?_⟩
  · intro u v
    exact (stitch_left owner S (lr u) (lr v)).trans l.injective.eq_iff
  · intro u v
    exact (stitch_right owner S (lr u) (lr v)).trans r.injective.eq_iff
  · intro u
    change productParity (stitch owner S (lr u)) = _
    rw [productParity,card_true,stitch_product_sum,SpanningPathWhole.parity_add,SpanningPathWhole.parity_add]
    change ((leftSign u.1.1 ^^ rightSign u.2.1) ^^
      SpanningPathWhole.parity (∑ i, (crossingBits e u.1.2 i && crossingBits e u.2.2 i).toNat)) = _
    rw [crossing_dot]
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = ((c ^^ a) ^^ b)) _ _ _

end
end SwitchFamily

end

section

namespace XorDialogue
open Finset

def OnFamily {D X Y : Type*} (H : Finset D) (f : D → X) (g : D → Y)
    (truth : D → Bool) (time : D → ℕ) : Prop :=
  ∃ (cap : ℕ) (stop : History → Bool) (sendL : History → X → Bool) (sendR : History → Y → Bool)
    (ol : History → X → Bool) (orr : History → Y → Bool), ∀ d ∈ H,
      let tr := (List.range cap).foldl (fun h _ =>
        if stop h then h else (sendL h (f d) ^^ sendR h (g d)) :: h) []
      stop tr = true ∧ time d = tr.length ∧ (ol tr (f d) ^^ orr tr (g d)) = truth d

theorem pull_physical {D A B X Y : Type*} (H : Finset D) (f : D → X) (g : D → Y) (truth : D → Bool)
    (time : D → ℕ) (e : A × B ≃ H) (a : A → X) (b : B → Y)
    (hf : ∀ x y, f (e (x,y)) = a x) (hg : ∀ x y, g (e (x,y)) = b y)
    (run : OnFamily H f g truth time) :
    Runs (fun x y => truth (e (x,y))) (fun x y => time (e (x,y))) := by
  obtain ⟨N,stop,l,r,ol,orr,ok⟩ := run
  refine ⟨N,stop,(fun h x => l h (a x)),(fun h y => r h (b y)),
    (fun h x => ol h (a x)),(fun h y => orr h (b y)),?_⟩
  intro x y
  simpa only [hf,hg] using ok (e (x,y)) (e (x,y)).2

theorem push_physical {D A B X Y : Type*} (H : Finset D) (f : D → X) (g : D → Y) (truth : D → Bool)
    (time : D → ℕ) (e : A × B ≃ H) (a : X → A) (b : Y → B)
    (hf : ∀ x y, a (f (e (x,y))) = x) (hg : ∀ x y, b (g (e (x,y))) = y)
    (run : Runs (fun x y => truth (e (x,y))) (fun x y => time (e (x,y)))) :
    OnFamily H f g truth time := by
  obtain ⟨N,stop,l,r,ol,orr,ok⟩ := run
  refine ⟨N,stop,(fun h x => l h (a x)),(fun h y => r h (b y)),
    (fun h x => ol h (a x)),(fun h y => orr h (b y)),?_⟩
  intro d hd
  obtain ⟨⟨x,y⟩,hh⟩ := e.surjective ⟨d,hd⟩
  have he := congrArg Subtype.val hh
  change (e (x,y)).val = d at he
  subst d
  simpa only [hf,hg] using ok x y

theorem lift_lower {m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (L : A → Bool) (R : B → Bool) (time : (A × PairInput m) → (B × PairInput m) → ℕ)
    (run : Runs (fun x y => dot x.2 y.2 ^^ L x.1 ^^ R y.1) time) :
    (∑ x, ∑ y, (1:ℚ) / 4^time x y) ≤ Fintype.card A * Fintype.card B * 2^(2*m) ∧
    (3 ≤ 2*m → (∑ x, ∑ y, if time x y ≤ 1 then 1 else 0) ≤
      Fintype.card A * Fintype.card B * (2*(2^(2*m)-1))) := by
  classical
  have slice (a : A) (b : B) : Runs dot (fun x y => time (a,x) (b,y)) := by
    let pulled := runs_pull run (fun x => (a,x)) (fun y => (b,y))
    have masked := runs_mask pulled (fun _ => L a) (fun _ => R b)
    convert masked using 1
    funext x y
    exact (by decide : ∀ u v w : Bool, u = ((u ^^ v ^^ w) ^^ v ^^ w)) _ _ _
  have swap {K : Type} [AddCommMonoid K] (f : (A × PairInput m) → (B × PairInput m) → K) :
      (∑ x, ∑ y, f x y) = ∑ a, ∑ b, ∑ p : PairInput m × PairInput m, f (a,p.1) (b,p.2) := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  constructor
  · rw [swap (fun x y => (1:ℚ)/4^time x y)]
    calc
      _ ≤ ∑ _a : A, ∑ _b : B, (2:ℚ)^(2*m) := sum_le_sum fun a _ => sum_le_sum fun b _ => (runs_cube (slice a b)).1
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  · intro hr
    rw [swap (fun x y => if time x y ≤ 1 then (1:ℕ) else 0)]
    calc
      _ ≤ ∑ _a : A, ∑ _b : B, (2*(2^(2*m)-1) : ℕ) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        simpa only [Finset.card_filter] using (runs_cube (slice a b)).2 hr
      _ = _ := by simp [mul_assoc]

end XorDialogue

end

section

namespace SwitchFamily
open XorDialogue Finset

variable {k m : ℕ} {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]
variable (base : Finset E) (enc : Key k ↪ E) (clean : ∀ z, enc z ∉ base)
variable (owner : Fin k → Bool → B) (bank : E → B)
variable (named : ∀ z : Key k, bank (enc z) = owner z.1 (decide (z.2.1=2)))
variable (S : Finset B) (c : NormalCut owner S m)
variable (truth : Finset E → Bool) (good : ∀ v, truth (familyMember base enc v) = productParity v)

def first (S : Finset B) (D : Finset E) := D.filter (fun e => bank e ∈ S)
def second (S : Finset B) (D : Finset E) := D.filter (fun e => bank e ∉ S)

noncomputable def memberEquiv : Symbol k ≃ H base enc := Equiv.ofBijective
    (fun v => ⟨familyMember base enc v, mem_image_of_mem _ (mem_univ _)⟩) ⟨
      fun _ _ e => family_inj base enc clean (congrArg Subtype.val e),
      fun d => by obtain ⟨v,_,h⟩ := mem_image.mp d.2; exact ⟨v,Subtype.ext h⟩⟩

noncomputable def world := c.repr.trans (memberEquiv base enc clean)

abbrev LX := c.A × PairInput m
abbrev RY := c.B' × PairInput m

def localTarget (x : LX owner S c) (y : RY owner S c) := (dot x.2 y.2 ^^ c.leftSign x.1) ^^ c.rightSign y.1

include named good in
theorem physical_iff (time : Finset E → ℕ) :
    OnFamily (H base enc) (first bank S) (second bank S) truth time ↔
    Runs (localTarget owner S c) (fun x y => time (world base enc clean owner S c (x,y))) := by
  classical
  let E0 := world base enc clean owner S c
  let X := LX owner S c
  let Y := RY owner S c
  let x0 : X := (c.a0,blank)
  let y0 : Y := (c.b0,blank)
  let left (x : X) := first bank S (E0 (x,y0))
  let right (y : Y) := second bank S (E0 (x0,y))
  have lefts (p q : X × Y) : first bank S (E0 p) = first bank S (E0 q) ↔ p.1 = q.1 := by
    exact (view_eq base enc clean owner bank named S (c.repr p) (c.repr q)).trans (c.left_view ..)
  have rights (p q : X × Y) : second bank S (E0 p) = second bank S (E0 q) ↔ p.2 = q.2 := by
    have h := view_eq base enc clean owner bank named Sᶜ (c.repr p) (c.repr q)
    change ((familyMember base enc (c.repr p)).filter _ = (familyMember base enc (c.repr q)).filter _) ↔ _
    simpa only [mem_compl,agrees] using h.trans (by simpa only [agrees,mem_compl] using c.right_view p q)
  have hf (x : X) (y : Y) : first bank S (E0 (x,y)) = left x := (lefts _ _).mpr rfl
  have hg (x : X) (y : Y) : second bank S (E0 (x,y)) = right y := (rights _ _).mpr rfl
  have target : (fun x y => truth (E0 (x,y))) = localTarget owner S c := by
    funext x y
    exact (good _).trans (c.truth _)
  constructor
  · intro h
    rw [← target]
    exact pull_physical _ _ _ _ _ E0 left right hf hg h
  · intro h
    rw [← target] at h
    let : Nonempty X := ⟨x0⟩
    let : Nonempty Y := ⟨y0⟩
    have li : Function.Injective left := fun x v e => (lefts (x,y0) (v,y0)).mp e
    have ri : Function.Injective right := fun y v e => (rights (x0,y) (x0,v)).mp e
    exact push_physical _ _ _ _ _ E0 (Function.invFun left) (Function.invFun right)
      (fun x y => by rw [hf,Function.leftInverse_invFun li])
      (fun x y => by rw [hg,Function.leftInverse_invFun ri]) h

omit [Fintype B] in
theorem sum_world {K : Type} [AddCommMonoid K] [Fintype c.A] [Fintype c.B'] (f : Finset E → K) :
    ∑ d ∈ H base enc, f d = ∑ x : LX owner S c, ∑ y : RY owner S c, f (world base enc clean owner S c (x,y)) := by
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_attach (H base enc) f]
  exact ((world base enc clean owner S c).sum_comp (fun d => f d.1)).symm

end SwitchFamily

end

section

namespace SwitchFamily
open Finset XorDialogue

variable {k m : ℕ} {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]
variable (base : Finset E) (enc : Key k ↪ E) (clean : ∀ z, enc z ∉ base)
variable (owner : Fin k → Bool → B) (bank : E → B)
variable (named : ∀ z : Key k, bank (enc z) = owner z.1 (decide (z.2.1=2)))
variable (S : Finset B) (c : NormalCut owner S m)
variable (truth : Finset E → Bool) (good : ∀ v, truth (familyMember base enc v) = productParity v)

include c clean named good in
theorem all_protocols :
    let fam := H base enc
    let size : ℕ := 2^(2*m)
    let exactTime := OnFamily fam (first bank S) (second bank S) truth
    let fast := fun (t : Finset E → ℕ) => (fam.filter (fun d => t d ≤ 1)).card
    (∀ t, exactTime t → (size:ℚ)*(∑ d ∈ fam,(1:ℚ)/4^t d) ≤ (fam.card:ℚ) ∧
      (3 ≤ 2*m → size*size*fast t ≤ 2*(size-1)*fam.card)) ∧ exactTime (fun _ => m) ∧
    (3 ≤ 2*m → ∃ t, exactTime t ∧ size*size*fast t = 2*(size-1)*fam.card ∧ ∀ d ∈ fam, t d ≤ m+1) := by
  classical
  let := c.finiteA
  let := c.finiteB
  dsimp only
  let W := world base enc clean owner S c
  let scale := Fintype.card c.A * Fintype.card c.B'
  let size : ℕ := 2^(2*m)
  have fam_card : (H base enc).card = scale*(size*size) := by
    have card := (Fintype.card_congr W).symm
    simpa [scale,size,LX,RY,PairInput,Fintype.card_prod,pow_mul,mul_assoc,mul_left_comm,mul_comm] using card
  have fast_card (t : Finset E → ℕ) :
      ((H base enc).filter (fun d => t d ≤ 1)).card =
      ∑ x : LX owner S c, ∑ y : RY owner S c, if t (W (x,y)) ≤ 1 then 1 else 0 := by
    rw [Finset.card_filter]
    exact sum_world base enc clean owner S c _
  have iffTime := physical_iff base enc clean owner bank named S c truth good
  constructor
  · intro t h
    have h' := (iffTime t).mp h
    have low := lift_lower c.leftSign c.rightSign (fun x y => t (W (x,y))) h'
    constructor
    · rw [sum_world base enc clean owner S c,fam_card]
      push_cast
      have scaled := mul_le_mul_of_nonneg_left low.1 (by positivity : (0:ℚ) ≤ 2^(2*m))
      simpa [W,scale,size,mul_assoc,mul_comm,mul_left_comm] using scaled
    · intro hr
      rw [fast_card,fam_card]
      have scaled := Nat.mul_le_mul_left (size*size) (low.2 hr)
      simpa [scale,size,mul_assoc,mul_comm,mul_left_comm] using scaled
  · constructor
    · apply (iffTime _).mpr
      exact runs_mask (runs_pull (fixed_realizer m) Prod.snd Prod.snd)
        (fun x : LX owner S c => c.leftSign x.1) (fun y : RY owner S c => c.rightSign y.1)
    · intro hr
      let t (d : Finset E) := if h : d ∈ H base enc then
        let p := W.symm ⟨d,h⟩
        shortTime p.1.2 p.2.2 else 0
      have te (x : LX owner S c) (y : RY owner S c) : t (W (x,y)) = shortTime x.2 y.2 := by
        simp [t,(W (x,y)).2]
      refine ⟨t,?_,?_,?_⟩
      · apply (iffTime _).mpr
        change Runs _ (fun x y => t (W (x,y)))
        simp only [te]
        exact runs_mask (runs_pull (tagged_realizer m (by omega)) Prod.snd Prod.snd)
          (fun x : LX owner S c => c.leftSign x.1) (fun y : RY owner S c => c.rightSign y.1)
      · have ct := short_count m (by omega)
        rw [Finset.card_filter] at ct
        let f (x y : PairInput m) := if shortTime x y ≤ 1 then 1 else (0:ℕ)
        have fac : (∑ x : LX owner S c, ∑ y : RY owner S c, f x.2 y.2) =
            scale*(∑ z : PairInput m × PairInput m, f z.1 z.2) := by
          calc
            _ = ∑ _a : c.A, ∑ _b : c.B', ∑ z : PairInput m × PairInput m, f z.1 z.2 := by
              simp only [Fintype.sum_prod_type]
              exact sum_congr rfl fun _ _ => sum_comm
            _ = _ := by simp [scale,mul_assoc]
        rw [fast_card,fam_card]
        simp only [te]
        rw [fac]
        change (∑ z : PairInput m × PairInput m, f z.1 z.2) = _ at ct
        rw [ct]
        simp only [size]
        ring
      · intro d hd
        obtain ⟨⟨x,y⟩,e⟩ := W.surjective ⟨d,hd⟩
        have e' : (W (x,y)).val = d := congrArg Subtype.val e
        rw [← e',te]
        unfold shortTime
        split <;> omega

end SwitchFamily

end

section

namespace ExpansionNumerics

open Finset

private theorem weighted_binomial (q : ℕ) :
    (∑ j ∈ range (q/32+1), ((2*q).choose j:ℚ)) ≤ (32:ℚ)^(q/32)*(33/32:ℚ)^(2*q) := by
  let k := q/32
  let weight (j : ℕ) : ℚ := ((1/32:ℚ)^j) * ((2*q).choose j:ℚ)
  have pointwise (j : ℕ) (hj : j ∈ range (k+1)) :
      ((2*q).choose j:ℚ) ≤ (32:ℚ)^k * weight j := by
    have higher : (32:ℚ)^j ≤ (32:ℚ)^k := pow_le_pow_right₀ (by norm_num) (by simpa using hj)
    have identity : (32:ℚ)^j * (1/32:ℚ)^j = 1 := by rw [← mul_pow]; norm_num
    have h := mul_le_mul_of_nonneg_right higher (by positivity : 0 ≤ (1/32:ℚ)^j)
    rw [identity] at h
    simpa only [weight, Nat.cast_ofNat, ← mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2*q).choose j:ℚ))
  have range_subset : range (k+1) ⊆ range (2*q+1) := by
    apply range_mono
    dsimp [k]
    omega
  calc
    _ ≤ ∑ j ∈ range (k+1), (32:ℚ)^k * weight j :=
      sum_le_sum fun j hj => pointwise j hj
    _ = (32:ℚ)^k * ∑ j ∈ range (k+1), weight j := by rw [Finset.mul_sum]
    _ ≤ (32:ℚ)^k * ∑ j ∈ range (2*q+1), weight j := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg range_subset (fun i _ _ => by dsimp [weight]; positivity))
        (by positivity)
    _ = _ := by
      congr 1
      simpa only [weight, one_pow, mul_one, show (1/32:ℚ)+1=33/32 by norm_num] using
        (add_pow (1/32:ℚ) 1 (2*q)).symm

theorem changes_bound (q : ℕ) (large : 64 ≤ q) :
    4 * (∑ j ∈ range (q/32+1), (2*q).choose j) < 2^(q/3) := by
  let cells := (q+9)/10
  have power_bound : (33/32:ℚ)^(2*q) ≤ (2:ℚ)^cells := by
    have span : 2*q ≤ 20*cells := by dsimp [cells]; omega
    calc
      _ ≤ (33/32:ℚ)^(20*cells) := pow_le_pow_right₀ (by norm_num) span
      _ = ((33/32:ℚ)^20)^cells := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have exp_small : 2+5*(q/32)+cells < q/3 := by dsimp [cells]; omega
  have bound : (4:ℚ) * (∑ j ∈ range (q/32+1), ((2*q).choose j:ℚ)) < (2:ℚ)^(q/3) := by
    calc
      _ ≤ 4 * ((32:ℚ)^(q/32)*(33/32:ℚ)^(2*q)) :=
        mul_le_mul_of_nonneg_left (weighted_binomial q) (by norm_num)
      _ ≤ 4 * ((32:ℚ)^(q/32)*(2:ℚ)^cells) := by gcongr
      _ = (2:ℚ)^(2+5*(q/32)+cells) := by
        rw [pow_add, pow_add, pow_mul]
        norm_num
        ring
      _ < _ := pow_lt_pow_right₀ (by norm_num) exp_small
  exact_mod_cast bound

end ExpansionNumerics

end

section

namespace CycleExpansion

open Finset

def cut {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : ℕ :=
  (univ.filter fun i : Fin q => ¬(π i ∈ S ↔ π (finRotate q i) ∈ S)).card

def changes {q : ℕ} (S : Finset (Fin q)) : Finset (Fin q) :=
  univ.filter fun i => ¬(i ∈ S ↔ finRotate q i ∈ S)

theorem cut_identity {q : ℕ} (S : Finset (Fin q)) : cut 1 S = (changes S).card := by
  simp [cut, changes]

private theorem of_changes {q : ℕ} (hq : 0 < q) {S T : Finset (Fin q)}
    (start : (⟨0,hq⟩ : Fin q) ∈ S ↔ (⟨0,hq⟩ : Fin q) ∈ T)
    (same : changes S = changes T) : S = T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  ext i
  induction i using Fin.induction with
  | zero => exact start
  | succ i ih =>
    have rotate : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    have step : i.castSucc ∈ changes S ↔ i.castSucc ∈ changes T := same ▸ Iff.rfl
    simp only [changes, mem_filter, mem_univ, true_and, rotate] at step
    tauto

private def code {q : ℕ} (hq : 0 < q) (z : Finset (Fin q) × Finset (Fin q)) :
    (Bool × Bool) × Finset (Fin q ⊕ Fin q) :=
  ((decide ((⟨0,hq⟩ : Fin q) ∈ z.1), decide ((⟨0,hq⟩ : Fin q) ∈ z.2)),
    (changes z.1).disjSum (changes z.2))

private theorem code_injective {q : ℕ} (hq : 0 < q) : Function.Injective (code hq) := by
  intro z z' same
  have bits := congrArg Prod.fst same
  have indices := congrArg Prod.snd same
  have left : changes z.1 = changes z'.1 := by
    ext i
    have eq := congrArg (fun w : Finset (Fin q ⊕ Fin q) => Sum.inl i ∈ w) indices
    simpa only [code, inl_mem_disjSum] using Iff.of_eq eq
  have right : changes z.2 = changes z'.2 := by
    ext i
    have eq := congrArg (fun w : Finset (Fin q ⊕ Fin q) => Sum.inr i ∈ w) indices
    simpa only [code, inr_mem_disjSum] using Iff.of_eq eq
  exact Prod.ext (of_changes hq (decide_eq_decide.mp (congrArg Prod.fst bits)) left)
    (of_changes hq (decide_eq_decide.mp (congrArg Prod.snd bits)) right)

def Balanced (q : ℕ) (S : Finset (Fin q)) : Prop :=
  q ≤ 3*S.card ∧ q ≤ 3*(q-S.card)

noncomputable def badPairs (q : ℕ) : Finset (Finset (Fin q) × Finset (Fin q)) := by
  classical
  exact univ.filter fun z => Balanced q z.1 ∧ z.1.card = z.2.card ∧
    (changes z.1).card + (changes z.2).card ≤ q/32

theorem mem_badPairs {q : ℕ} {z : Finset (Fin q) × Finset (Fin q)} :
    z ∈ badPairs q ↔ Balanced q z.1 ∧ z.1.card = z.2.card ∧
      (changes z.1).card + (changes z.2).card ≤ q/32 := by
  classical
  simp [badPairs]

theorem bad_pairs_lt (q : ℕ) (large : 64 ≤ q) : (badPairs q).card < 2^(q/3) := by
  classical
  let hq : 0 < q := by omega
  let C := (range (q/32+1)).biUnion fun j => (univ : Finset (Fin q ⊕ Fin q)).powersetCard j
  have count : C.card = ∑ j ∈ range (q/32+1), (2*q).choose j := by
    dsimp [C]
    rw [card_biUnion]
    · simp [card_powersetCard, Fintype.card_sum, two_mul]
    · intro a _ b _ ne
      refine disjoint_left.mpr fun f ha hb => ne ?_
      exact (mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2
  let D := (univ : Finset (Bool × Bool)) ×ˢ C
  have sub : (badPairs q).image (code hq) ⊆ D := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine mem_product.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨(code hq z).2.card, ?_, ?_⟩⟩
    · have small := (mem_badPairs.mp hz).2.2
      rw [mem_range]
      simp only [code, card_disjSum]
      omega
    · exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have card_inf := card_le_card sub
  rw [card_image_of_injective _ (code_injective hq)] at card_inf
  have card_d : D.card = 4 * C.card := by
    norm_num [D, card_product, Fintype.card_prod]
  rw [card_d, count] at card_inf
  exact card_inf.trans_lt (ExpansionNumerics.changes_bound q large)

end CycleExpansion

end

section

namespace CycleExpansion

open Finset

def pull {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : Finset (Fin q) :=
  S.map π.symm.toEmbedding

theorem mem_pull {q : ℕ} {π : Equiv.Perm (Fin q)} {S : Finset (Fin q)} {i : Fin q} :
    i ∈ pull π S ↔ π i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_map.mp h
    change π.symm j = i at he
    simpa [← he] using hj
  · intro h
    exact mem_map.mpr ⟨π i,h,π.symm_apply_apply i⟩

theorem pull_card {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    (pull π S).card = S.card := card_map _

theorem cut_pull {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cut π S = (changes (pull π S)).card := by
  apply congrArg Finset.card
  ext i
  simp [changes, mem_pull]

private abbrev SplitMaps {q : ℕ} (T S : Finset (Fin q)) :=
  ((↑T : Set (Fin q)) ≃ (↑S : Set (Fin q))) ×
  (((↑T : Set (Fin q))ᶜ : Set (Fin q)) ≃ ((↑S : Set (Fin q))ᶜ : Set (Fin q)))

private def split {q : ℕ} {T S : Finset (Fin q)}
    (π : Equiv.Perm (Fin q)) (hπ : pull π S = T) : SplitMaps T S :=
  (π.subtypeEquiv (fun i => by change i ∈ T ↔ π i ∈ S; rw [← hπ]; exact mem_pull),
    π.subtypeEquiv (fun i => by
      change i ∉ T ↔ π i ∉ S
      rw [← hπ]
      exact not_congr mem_pull))

private noncomputable def glue {q : ℕ} {T S : Finset (Fin q)} (p : SplitMaps T S) : Equiv.Perm (Fin q) := by
  classical
  exact ((Equiv.Set.sumCompl (T : Set (Fin q))).symm.trans (p.1.sumCongr p.2)).trans
    (Equiv.Set.sumCompl (S : Set (Fin q)))

private theorem glue_inside {q : ℕ} {T S : Finset (Fin q)} (p : SplitMaps T S) {i : Fin q} (hi : i ∈ T) :
    glue p i = (p.1 ⟨i,hi⟩).val := by
  classical
  simp only [glue, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem (s := (T : Set (Fin q))) hi,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]

private theorem glue_outside {q : ℕ} {T S : Finset (Fin q)} (p : SplitMaps T S) {i : Fin q} (hi : i ∉ T) :
    glue p i = (p.2 ⟨i,hi⟩).val := by
  classical
  simp only [glue, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem (s := (T : Set (Fin q))) hi,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]

private theorem glue_pull {q : ℕ} {T S : Finset (Fin q)} (p : SplitMaps T S) : pull (glue p) S = T := by
  ext i
  rw [mem_pull]
  by_cases hi : i ∈ T
  · rw [glue_inside p hi]
    exact ⟨fun _ => hi, fun _ => (p.1 ⟨i,hi⟩).property⟩
  · rw [glue_outside p hi]
    exact ⟨fun hm => False.elim ((p.2 ⟨i,hi⟩).property hm), fun hm => False.elim (hi hm)⟩

private noncomputable def transportEquiv {q : ℕ} (T S : Finset (Fin q)) :
    {π : Equiv.Perm (Fin q) // pull π S = T} ≃ SplitMaps T S where
  toFun p := split p.1 p.2
  invFun p := ⟨glue p, glue_pull p⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ T
    · exact glue_inside (split p.1 p.2) hi
    · exact glue_outside (split p.1 p.2) hi
  right_inv p := by
    apply Prod.ext
    · apply Equiv.ext
      intro x
      exact Subtype.ext (glue_inside p x.property)
    · apply Equiv.ext
      intro x
      exact Subtype.ext (glue_outside p x.property)

theorem transporter_card {q : ℕ} (S T : Finset (Fin q)) (card_eq : S.card = T.card) :
    (univ.filter (fun π : Equiv.Perm (Fin q) => pull π S = T)).card =
      S.card.factorial * (q-S.card).factorial := by
  classical
  let Sset : Set (Fin q) := S
  let Tset : Set (Fin q) := T
  have card_S : Fintype.card Sset = S.card := Fintype.card_coe S
  have card_T : Fintype.card Tset = T.card := Fintype.card_coe T
  have card_Sc : Fintype.card (↥Ssetᶜ : Type) = q-S.card := by
    rw [Fintype.card_compl_set, Fintype.card_fin, card_S]
  have card_Tc : Fintype.card (↥Tsetᶜ : Type) = q-T.card := by
    rw [Fintype.card_compl_set, Fintype.card_fin, card_T]
  let e : Tset ≃ Sset := Fintype.equivOfCardEq (by rw [card_S,card_T,card_eq])
  let ec : (↥Tsetᶜ : Type) ≃ (↥Ssetᶜ : Type) :=
    Fintype.equivOfCardEq (by rw [card_Sc,card_Tc,card_eq])
  rw [← Fintype.card_subtype, Fintype.card_congr (transportEquiv T S)]
  change Fintype.card ((Tset ≃ Sset) × ((↥Tsetᶜ : Type) ≃ (↥Ssetᶜ : Type))) = _
  rw [Fintype.card_prod, Fintype.card_equiv e, Fintype.card_equiv ec, card_T, card_Tc, ← card_eq]

end CycleExpansion

end

section

namespace CycleExpansion

open Finset

private theorem central_lower (r : ℕ) : 2^r ≤ (r+r).choose r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have mono : (r+r).choose r ≤ (r+r+1).choose r := Nat.choose_le_choose r (by omega)
    have symmetric : (r+r+1).choose (r+1) = (r+r+1).choose r :=
      Nat.choose_symm_of_eq_add (by omega)
    have pair_count : ((r+1)+(r+1)).choose (r+1) =
        (r+r+1).choose r + (r+r+1).choose (r+1) := by
      rw [show (r+1)+(r+1) = (r+r+1)+1 by omega, Nat.choose_succ_succ]
    rw [pair_count,symmetric,pow_succ]
    omega

theorem balanced_choose {q : ℕ} (S : Finset (Fin q)) (balanced : Balanced q S) :
    2^(q/3) ≤ q.choose S.card := by
  let r := q/3
  have hs := balanced.1
  have ht := balanced.2
  have card_le : S.card ≤ q := by simpa using S.card_le_univ
  have large : r ≤ S.card := by dsimp [r]; omega
  have room : r+S.card ≤ q := by dsimp [r]; omega
  calc
    2^r ≤ (r+r).choose r := central_lower r
    _ ≤ (r+S.card).choose r := Nat.choose_le_choose r (by omega)
    _ = (r+S.card).choose S.card := Nat.choose_symm_add
    _ ≤ q.choose S.card := Nat.choose_le_choose S.card room

theorem exists_cut (q : ℕ) (large : 64 ≤ q) :
    ∃ π : Equiv.Perm (Fin q), ∀ S : Finset (Fin q), q ≤ 3*S.card → q ≤ 3*(q-S.card) →
      q/32 < cut 1 S + cut π S := by
  classical
  let r := 2^(q/3)
  let bad := badPairs q
  let fibers (z : Finset (Fin q) × Finset (Fin q)) :=
    (univ : Finset (Equiv.Perm (Fin q))).filter (fun π => pull π z.1 = z.2)
  let badPerms := bad.biUnion fibers
  have count_fiber (z : Finset (Fin q) × Finset (Fin q)) (hz : z ∈ bad) :
      r*(fibers z).card ≤ q.factorial := by
    obtain ⟨bal, same, _⟩ := mem_badPairs.mp hz
    have card_le : z.1.card ≤ q := by simpa using z.1.card_le_univ
    dsimp only [fibers]
    rw [transporter_card z.1 z.2 same]
    calc
      _ ≤ q.choose z.1.card * (z.1.card.factorial*(q-z.1.card).factorial) :=
        Nat.mul_le_mul_right _ (balanced_choose z.1 bal)
      _ = _ := by
        simpa only [← Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial card_le
  have count : r*badPerms.card ≤ bad.card*q.factorial := by
    calc
      _ ≤ r*(∑ z ∈ bad, (fibers z).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ z ∈ bad, r*(fibers z).card := Finset.mul_sum ..
      _ ≤ ∑ _z ∈ bad, q.factorial := sum_le_sum count_fiber
      _ = _ := by simp
  have too_few : badPerms.card < (univ : Finset (Equiv.Perm (Fin q))).card := by
    have small : r*badPerms.card < r*q.factorial :=
      count.trans_lt (Nat.mul_lt_mul_of_pos_right (bad_pairs_lt q large) (Nat.factorial_pos q))
    have h : badPerms.card < q.factorial := Nat.lt_of_mul_lt_mul_left small
    simpa [Fintype.card_perm] using h
  have some_perm : ∃ π, π ∉ badPerms := by
    by_contra! none
    exact (not_lt_of_ge (card_le_card (fun π _ => none π))) too_few
  obtain ⟨π,hπ⟩ := some_perm
  refine ⟨π,fun S left right => ?_⟩
  by_contra! bad_cut
  rw [cut_identity,cut_pull] at bad_cut
  have belongs : (S,pull π S) ∈ bad :=
    mem_badPairs.mpr ⟨⟨left,right⟩,(pull_card π S).symm,bad_cut⟩
  exact hπ (mem_biUnion.mpr ⟨(S,pull π S),belongs,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

end CycleExpansion

end

section

namespace SwitchFamily
open Finset

variable {q : ℕ}

private def phasePerm (π : Equiv.Perm (Fin q)) (p : Fin 2) : Equiv.Perm (Fin q) :=
  if p = 0 then 1 else π

def cycleOwner (π : Equiv.Perm (Fin q)) (i : Fin (2*q)) (s : Bool) : Fin q :=
  let z : Fin 2 × Fin q := finProdFinEquiv.symm i
  phasePerm π z.1 (if s then finRotate q z.2 else z.2)

private def bankPerm (π : Equiv.Perm (Fin q)) (p : Fin 2) (s : Bool) : Equiv.Perm (Fin q) :=
  if s then (finRotate q).trans (phasePerm π p) else phasePerm π p

private theorem owner_port (π : Equiv.Perm (Fin q)) (p : Fin 2) (s : Bool) (i : Fin q) :
    cycleOwner π (finProdFinEquiv (p,i)) s = bankPerm π p s i := by
  cases s <;> simp [cycleOwner,bankPerm]

theorem card_selected_singleton (π : Equiv.Perm (Fin q)) (b : Fin q) :
    (selected (cycleOwner π) {b}).card = 4 := by
  rw [selected, ← Fintype.card_subtype]
  let label (x : {z : Port (2*q) // cycleOwner π z.1 z.2 ∈ ({b} : Finset (Fin q))}) :=
    ((finProdFinEquiv.symm x.val.1).1, x.val.2)
  let decode (p : Fin 2 × Bool) :
      {z : Port (2*q) // cycleOwner π z.1 z.2 ∈ ({b} : Finset (Fin q))} :=
    ⟨(finProdFinEquiv (p.1,(bankPerm π p.1 p.2).symm b),p.2),by simp [owner_port]⟩
  let portEquiv : {z : Port (2*q) // cycleOwner π z.1 z.2 ∈ ({b} : Finset (Fin q))}
      ≃ Fin 2 × Bool := by
    refine ⟨label,decode,?_,?_⟩
    · rintro ⟨⟨i,s⟩,hi⟩
      let p : Fin 2 × Fin q := finProdFinEquiv.symm i
      have ep : finProdFinEquiv p = i := Equiv.apply_symm_apply _ _
      have he : cycleOwner π (finProdFinEquiv p) s = b := by
        rw [ep]
        exact mem_singleton.mp hi
      rw [owner_port] at he
      have inverse : (bankPerm π p.1 s).symm b = p.2 := by
        rw [← he, Equiv.symm_apply_apply]
      apply Subtype.ext
      change (finProdFinEquiv (p.1,(bankPerm π p.1 s).symm b),s) = (i,s)
      rw [inverse,Prod.eta,ep]
    · rintro ⟨p,s⟩
      simp only [label,decode,Equiv.symm_apply_apply]
  rw [Fintype.card_congr portEquiv]
  decide

theorem card_cross (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    (univ.filter (fun i => ¬(cycleOwner π i false ∈ S ↔ cycleOwner π i true ∈ S))).card =
      CycleExpansion.cut 1 S + CycleExpansion.cut π S := by
  classical
  let p (z : Fin 2 × Fin q) := ¬(phasePerm π z.1 z.2 ∈ S ↔ phasePerm π z.1 (finRotate q z.2) ∈ S)
  have transfer : Fintype.card {z : Fin 2 × Fin q // p z} =
      (univ.filter (fun i => ¬(cycleOwner π i false ∈ S ↔ cycleOwner π i true ∈ S))).card := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv finProdFinEquiv ?_
    intro z
    simp [p,cycleOwner]
  rw [← transfer,Fintype.card_subtype, Finset.card_filter]
  change (∑ z : Fin 2 × Fin q, if p z then 1 else 0) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  unfold CycleExpansion.cut
  rw [Finset.card_filter, Finset.card_filter]
  simp [p,phasePerm]

end SwitchFamily

end

section

namespace ProtocolDuration

open Finset

private theorem pow_ge_linear (s : ℕ) (pos : 0 < s) : 4*s ≤ (4:ℕ)^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero => decide
    | succ s =>
      rw [pow_succ]
      have h := Nat.mul_le_mul_right 4 (ih (by omega))
      omega

private theorem scalar (m t : ℕ) :
    8 * ((4:ℚ)^m * (1/(4:ℚ)^t)) + 15*((t:ℚ)-m) ≥
      8 + 9*(if t ≠ m then (1:ℚ) else 0) := by
  rcases lt_trichotomy t m with low | same | high
  · have base : (4:ℚ)^m = (4:ℚ)^(m-t)*(4:ℚ)^t := by
      rw [← pow_add, Nat.sub_add_cancel low.le]
    have pow_eq : (4:ℚ)^m * (1/(4:ℚ)^t) = (4:ℚ)^(m-t) := by
      rw [base]
      field_simp
    have diff : (t:ℚ)-m = -((m-t:ℕ):ℚ) := by rw [Nat.cast_sub low.le]; ring
    have pos : 0 < m-t := Nat.sub_pos_of_lt low
    have lower : 4*((m-t:ℕ):ℚ) ≤ (4:ℚ)^(m-t) := by
      exact_mod_cast pow_ge_linear (m-t) pos
    have one : (1:ℚ) ≤ ((m-t:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ m-t by omega)
    rw [pow_eq, diff, ite_eq_left low.ne]
    linarith
  · subst t
    have h : (4:ℚ)^m * (1/(4:ℚ)^m) = 1 := by field_simp
    rw [h]
    norm_num
  · have base : (4:ℚ)^t = (4:ℚ)^(t-m)*(4:ℚ)^m := by
      rw [← pow_add, Nat.sub_add_cancel high.le]
    have pow_eq : (4:ℚ)^m * (1/(4:ℚ)^t) = 1/(4:ℚ)^(t-m) := by
      rw [base]
      field_simp
    have diff : (t:ℚ)-m = ((t-m:ℕ):ℚ) := (Nat.cast_sub high.le).symm
    rw [pow_eq, diff, ite_eq_left high.ne.symm]
    by_cases one : t-m = 1
    · norm_num [one]
    · have two : (2:ℚ) ≤ ((t-m:ℕ):ℚ) := by exact_mod_cast (show 2 ≤ t-m by omega)
      have positive : 0 ≤ 1/(4:ℚ)^(t-m) := by positivity
      linarith

theorem duration_statistics {X : Type*} (H : Finset X) (time : X → ℕ) (m : ℕ)
    (moment : (4:ℚ)^m * (∑ x ∈ H, (1:ℚ)/(4:ℚ)^(time x)) ≤ (H.card:ℚ)) :
    5*m*H.card + 3*(H.filter (fun x => time x ≠ m)).card ≤ 5*(∑ x ∈ H, time x) := by
  have hs : (∑ x ∈ H, (4:ℚ)^m * (1/(4:ℚ)^time x)) =
      (4:ℚ)^m*(∑ x ∈ H, (1:ℚ)/(4:ℚ)^time x) := by rw [Finset.mul_sum]
  have ht : (∑ x ∈ H, ((time x:ℚ)-m)) =
      ((∑ x ∈ H, time x : ℕ):ℚ) - (H.card:ℚ)*m := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  have hb : (∑ x ∈ H, (8+9*(if time x ≠ m then (1:ℚ) else 0))) =
      8*(H.card:ℚ) + 9*((H.filter (fun x => time x ≠ m)).card:ℚ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum H (fun x => if time x ≠ m then 1 else 0) (9:ℚ),
      Finset.sum_boole]
    simp [nsmul_eq_mul, mul_comm]
  have h := Finset.sum_le_sum (s := H) (fun x _ => scalar m (time x))
  rw [hb, Finset.sum_add_distrib,
    ← Finset.mul_sum H (fun x => (4:ℚ)^m * (1/(4:ℚ)^time x)) (8:ℚ),
    ← Finset.mul_sum H (fun x => (time x:ℚ)-m) (15:ℚ), hs, ht] at h
  have result : 5*(m:ℚ)*(H.card:ℚ) + 3*((H.filter (fun x => time x ≠ m)).card:ℚ) ≤
      5*((∑ x ∈ H, time x : ℕ):ℚ) := by nlinarith only [h, moment]
  exact_mod_cast result

theorem duration_equality {X : Type*} (H : Finset X) (time : X → ℕ) (m : ℕ)
    (moment : (4:ℚ)^m * (∑ x ∈ H, (1:ℚ)/(4:ℚ)^(time x)) ≤ (H.card:ℚ))
    (equality : m*H.card = ∑ x ∈ H, time x) :
    ∀ x ∈ H, time x = m := by
  have h := duration_statistics H time m moment
  rw [← equality] at h
  simp only [Nat.mul_assoc] at h
  have no_deviation : (H.filter (fun x => time x ≠ m)).card = 0 := by omega
  intro x hx
  by_contra hne
  have member : x ∈ H.filter (fun x => time x ≠ m) := Finset.mem_filter.mpr ⟨hx, hne⟩
  rw [Finset.card_eq_zero.mp no_deviation] at member
  exact Finset.notMem_empty _ member

theorem crossing_even {X : Type*} [Fintype X] [DecidableEq X]
    (left right : Equiv.Perm X) (S : Finset X) :
    Even (univ.filter (fun x => ¬ (left x ∈ S ↔ right x ∈ S))).card := by
  let A := univ.filter (fun x => left x ∈ S)
  let B := univ.filter (fun x => right x ∈ S)
  have ha : A.card = S.card := Finset.card_equiv left (by intro x; simp [A])
  have hb : B.card = S.card := Finset.card_equiv right (by intro x; simp [B])
  have disjoint : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have cover : univ.filter (fun x => ¬ (left x ∈ S ↔ right x ∈ S)) =
      (A \ B) ∪ (B \ A) := by
    ext x
    simp only [A, B, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    tauto
  have sizes : (B \ A).card = (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    omega
  exact ⟨(A \ B).card, by rw [cover, card_union_of_disjoint disjoint, sizes]⟩

theorem even_statistics {X : Type*} (H : Finset X) (time : X → ℕ) (r : ℕ)
    (even : Even r)
    (moment : (2:ℚ)^r * (∑ x ∈ H, (1:ℚ)/(4:ℚ)^(time x)) ≤ (H.card:ℚ)) :
    5*(r/2)*H.card + 3*(H.filter (fun x => time x ≠ r/2)).card ≤ 5*(∑ x ∈ H, time x) ∧
    r*H.card ≤ 2*(∑ x ∈ H, time x) ∧
    (r*H.card = 2*(∑ x ∈ H, time x) → ∀ x ∈ H, 2*time x = r) := by
  have hr : r = 2*(r/2) := by obtain ⟨k, hk⟩ := even; omega
  have powers : (2:ℚ)^r = (4:ℚ)^(r/2) := by
    conv_lhs => rw [hr, pow_mul]
    norm_num
  rw [powers] at moment
  have stat := duration_statistics H time (r/2) moment
  have product : r*H.card = 2*((r/2)*H.card) := by
    conv_lhs => rw [hr]
    rw [Nat.mul_assoc]
  have hle : (r/2)*H.card ≤ ∑ x ∈ H, time x := by
    simp only [Nat.mul_assoc] at stat
    omega
  refine ⟨stat, ?_, ?_⟩
  · rw [product]
    exact Nat.mul_le_mul_left 2 hle
  · intro eq x hx
    have tied : (r/2)*H.card = ∑ x ∈ H, time x := by rw [product] at eq; omega
    rw [duration_equality H time (r/2) moment tied x hx]
    exact hr.symm

end ProtocolDuration

end

section

namespace BankExtension

open Finset

theorem extend {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} (hq : 0 < q)
    (reserved : Finset E) (owner : E → Fin q)
    (room : 2*(reserved.card+q) ≤ Fintype.card E) :
    ∃ bank : E → Fin q,
      (∀ e ∈ reserved, bank e = owner e) ∧
      ∀ b, Fintype.card E ≤ 2*q*(univ.filter (fun e => bank e = b)).card := by
  classical
  let free := reservedᶜ
  let count := free.card
  let rounds := count/q
  let index : ↥free ≃ Fin count := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin])
  let bank (e : E) : Fin q :=
    if he : e ∈ reserved then owner e
    else ⟨(index ⟨e, mem_compl.mpr he⟩).val % q, Nat.mod_lt _ hq⟩
  refine ⟨bank, fun e he => dite_eq_left he, fun b => ?_⟩
  let time (j : Fin rounds) : Fin count := ⟨j.val*q+b.val, by
    have next : (j.val+1)*q ≤ rounds*q :=
      Nat.mul_le_mul_right q (Nat.succ_le_iff.mpr j.isLt)
    calc
      j.val*q+b.val < j.val*q+q := Nat.add_lt_add_left b.isLt _
      _ = (j.val+1)*q := by ring
      _ ≤ rounds*q := next
      _ ≤ count := Nat.div_mul_le_self _ _⟩
  have time_injective : Function.Injective time := by
    intro i j proof
    have h := Nat.add_right_cancel (congrArg Fin.val proof)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq h)
  let bucket := univ.filter (fun e => bank e = b)
  let encode (i : Fin rounds) : ↥bucket := ⟨(index.symm (time i)).val, by
    have he : (index.symm (time i)).val ∉ reserved :=
      mem_compl.mp (index.symm (time i)).property
    refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
    simp only [bank, dite_eq_right he]
    have apply_index : index ⟨(index.symm (time i)).val, mem_compl.mpr he⟩ = time i :=
      index.apply_symm_apply (time i)
    rw [apply_index]
    simp [time, Nat.add_mod, Nat.mod_eq_of_lt b.isLt]⟩
  have injective_code : Function.Injective encode := by
    intro i j proof
    have h : index.symm (time i) = index.symm (time j) :=
      Subtype.ext (congrArg (fun x : ↥bucket => x.val) proof)
    exact time_injective (index.symm.injective h)
  have slots : rounds ≤ bucket.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective encode injective_code
  have total : count+reserved.card = Fintype.card E := by
    rw [show count = free.card by rfl, show free = reservedᶜ by rfl, card_compl]
    exact Nat.sub_add_cancel (card_le_univ reserved)
  have div_mod : count % q+q*rounds = count := Nat.mod_add_div _ _
  have enough : Fintype.card E ≤ 2*q*rounds := by
    nlinarith only [room, total, div_mod, (Nat.mod_lt count hq).le]
  exact enough.trans (Nat.mul_le_mul_left _ slots)

end BankExtension

end

section

namespace SwitchFamily
open Finset SpanningPathFrame XorDialogue

def Oracle := ∀ q : ℕ, 64 ≤ q → ∃ (π : Equiv.Perm (Fin q)) (owner : Fin (2*q) → Bool → Fin q),
  (∀ S : Finset (Fin q), q ≤ 3*S.card → q ≤ 3*(q-S.card) → q/32 < CycleExpansion.cut 1 S + CycleExpansion.cut π S) ∧
  (∀ b, (selected owner {b}).card = 4) ∧
  ∀ S : Finset (Fin q), Nonempty (NormalCut owner S ((CycleExpansion.cut 1 S + CycleExpansion.cut π S)/2))

private theorem normalizedChoice {α : Type} (b : Bool) (inst : Decidable (b=true)) (x y : α) :
    @ite α (b=true) inst x y = cond b x y := by cases b <;> simp

theorem cycle_layout : Oracle := by
  intro q hq
  obtain ⟨π,hπ⟩ := CycleExpansion.exists_cut q hq
  refine ⟨π,SwitchFamily.cycleOwner π,hπ,SwitchFamily.card_selected_singleton π,?_⟩
  intro S
  have ev (σ : Equiv.Perm (Fin q)) : Even (CycleExpansion.cut σ S) :=
    ProtocolDuration.crossing_even σ ((finRotate q).trans σ) S
  obtain ⟨w,hw⟩ := (ev 1).add (ev π)
  exact ⟨SwitchFamily.normalCut (SwitchFamily.cycleOwner π) S (by
    rw [SwitchFamily.card_cross]
    omega)⟩

end SwitchFamily

end

end PEqualNP.Outside.L_lib_3158_aux

open Finset in
open PEqualNP.Outside.L_lib_3158_aux in
open PEqualNP.Outside.L_lib_3158_aux.SwitchFamily PEqualNP.Outside.L_lib_3158_aux.SpanningPathFrame PEqualNP.Outside.L_lib_3158_aux.XorDialogue in
theorem PEqualNP.Outside.L_lib_3158 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    let cut := fun (π : Equiv.Perm B) (S : Finset B) => (Finset.univ.filter
      (fun i : B => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card
    ∃ (π : Equiv.Perm B) (bank : E → B) (H : Finset (Finset E)),
      H ⊆ F ∧ H.card = 16^q ∧
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun e : E => bank e = name)).card) ∧
      (∀ name, (H.image (fun D => D.filter (fun e => bank e = name))).card = 16) ∧
      (∀ S : Finset B, q ≤ 3*S.card → q ≤ 3*(q-S.card) → q/32 < cut 1 S + cut π S) ∧
      ∀ S : Finset B,
        let first := fun D : Finset E => D.filter (fun e => bank e ∈ S)
        let second := fun D : Finset E => D.filter (fun e => bank e ∉ S)
        let crossing := cut 1 S + cut π S
        let size := 2^crossing
        let localBit := List Bool → Finset E → Bool
        let exactTime := fun (time : Finset E → ℕ) =>
          ∃ (cap : ℕ) (stop : List Bool → Bool) (sendL sendR outL outR : localBit),
            ∀ D ∈ H,
              let tr := (List.range cap).foldl (fun prev _ =>
                if stop prev then prev else
                  Bool.xor (sendL prev (first D)) (sendR prev (second D)) :: prev) []
              stop tr = true ∧ time D = tr.length ∧
                (Bool.xor (outL tr (first D)) (outR tr (second D)) = true ↔ good D)
        let fast := fun time : Finset E → ℕ => (H.filter (fun D => time D ≤ 1)).card
        (∀ time, exactTime time →
          (size : ℚ)*(∑ D ∈ H, (1:ℚ)/4^(time D)) ≤ (H.card : ℚ) ∧
          5*(crossing/2)*H.card + 3*(H.filter (fun D => time D ≠ crossing/2)).card ≤
            5*(∑ D ∈ H, time D) ∧
          crossing*H.card ≤ 2*(∑ D ∈ H, time D) ∧
          (crossing*H.card = 2*(∑ D ∈ H, time D) → ∀ D ∈ H, 2*time D = crossing) ∧
          (3 ≤ crossing → size*size*fast time ≤ 2*(size-1)*H.card)) ∧
        exactTime (fun _ => crossing/2) ∧
        (3 ≤ crossing → ∃ time, exactTime time ∧
          size*size*fast time = 2*(size-1)*H.card ∧ ∀ D ∈ H, time D ≤ crossing/2+1)) := by
  intro m len n V E s l t r hs ht F good q hq hn B cut
  classical
  obtain ⟨π,owner,expands,four,normal⟩ := cycle_layout q hq
  obtain ⟨base,enc,clean,physical⟩ := clean_paths m (2*q) (by change 48*q+8 ≤ 2*m+1+1 at hn; omega) s l t r hs ht
  let reserved := univ.image enc
  let tag (e : E) : Fin q := if h : ∃ z, enc z=e then
    let z := Classical.choose h
    owner z.1 (decide (z.2.1=2)) else ⟨0,by omega⟩
  have tag_at (z : Key (2*q)) : tag (enc z) = owner z.1 (decide (z.2.1=2)) := by
    unfold tag
    have h : ∃ w, enc w=enc z := ⟨z,rfl⟩
    simp only [dite_eq_left h,enc.injective (Classical.choose_spec h)]
  have room : 2*(reserved.card+q) ≤ Fintype.card E := by
    have hc : reserved.card = 24*q := by simp [reserved,card_image_of_injective _ enc.injective,Key,Fintype.card_prod]; ring
    rw [hc]
    change 2*(24*q+q) ≤ Fintype.card (Fin n × Fin n)
    simp only [Fintype.card_prod,Fintype.card_fin]
    have h : 2 ≤ n := by omega
    nlinarith [Nat.mul_le_mul_left n h]
  obtain ⟨bank,hname,hbal⟩ := BankExtension.extend (by omega : 0 < q) reserved tag room
  have named (z : Key (2*q)) : bank (enc z) = owner z.1 (decide (z.2.1=2)) :=
    (hname _ (mem_image_of_mem _ (mem_univ _))).trans (tag_at z)
  let fam := H base enc
  have good_eq (v : Symbol (2*q)) : decide (good (familyMember base enc v)) = productParity v := by
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (physical v).2)
  have cut_eq (σ : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : cut σ S = CycleExpansion.cut σ S := by
    apply congrArg card
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and]
  refine ⟨π,bank,fam,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd
    simp only [F,mem_filter,mem_univ,true_and]
    have hphys := (physical v).1
    simpa only [familyMember,PairPaths,Traverses,Prod.forall,Joins,before,after,len] using hphys
  · change (H base enc).card = _
    rw [card_H base enc clean, pow_mul]
    norm_num
  · intro b
    convert! hbal b using 2
    · simp [V,n,len,Fintype.card_prod]
    · congr 2
  · intro b
    have h := card_view base enc clean owner bank named ({b}:Finset B)
    rw [four] at h
    convert! h using 3
    funext D
    apply Finset.ext
    intro e
    simp only [mem_filter,mem_singleton]
  · intro S h1 h2
    rw [cut_eq,cut_eq]
    exact expands S h1 h2
  · intro S firstView secondView crossing size localBit exactTime fast
    let c := (normal S).some
    let result := all_protocols base enc clean owner bank named S c (fun D => decide (good D)) good_eq
    have cross_eq : crossing = CycleExpansion.cut 1 S + CycleExpansion.cut π S := by dsimp only [crossing]; rw [cut_eq,cut_eq]
    have evenCut (σ : Equiv.Perm (Fin q)) : Even (CycleExpansion.cut σ S) :=
      ProtocolDuration.crossing_even σ ((finRotate q).trans σ) S
    have even : Even crossing := cross_eq ▸ (evenCut 1).add (evenCut π)
    have twice : 2*((CycleExpansion.cut 1 S+CycleExpansion.cut π S)/2) = crossing := by
      obtain ⟨j,hj⟩ := even
      omega
    have first_eq : firstView = first bank S := by funext D; apply Finset.ext; intro e; simp [firstView,first]
    have second_eq : secondView = second bank S := by funext D; apply Finset.ext; intro e; simp [secondView,second]
    have bridge (tm : Finset E → ℕ) : exactTime tm ↔
        OnFamily fam (first bank S) (second bank S) (fun D => decide (good D)) tm := by
      unfold exactTime OnFamily
      apply exists_congr
      intro cap
      apply exists_congr
      intro st
      apply exists_congr
      intro ls
      apply exists_congr
      intro rs
      apply exists_congr
      intro lo
      apply exists_congr
      intro ro
      apply forall_congr'
      intro D
      apply forall_congr'
      intro _
      rw [first_eq,second_eq]
      dsimp only
      simp only [normalizedChoice]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      exact (Bool.eq_iff_iff.trans (by rw [decide_eq_true_eq])).symm
    have fast_eq (tm : Finset E → ℕ) : fast tm = ((H base enc).filter (fun d => tm d ≤ 1)).card := by
      apply congrArg card
      apply Finset.ext
      intro d
      simp only [mem_filter]
      rfl
    change (∀ tm, _ → _ ∧ _) ∧ _ ∧ _
    obtain ⟨all,fix,tagged⟩ := result
    have hm : (CycleExpansion.cut 1 S + CycleExpansion.cut π S)/2 = crossing/2 := by omega
    constructor
    · intro tm ht
      have pair := all tm ((bridge tm).mp ht)
      rw [twice] at pair
      have moment : (2:ℚ)^crossing*(∑ d ∈ fam, (1:ℚ)/4^tm d) ≤ (fam.card:ℚ) := by simpa using pair.1
      obtain ⟨stat,mean,tied⟩ := ProtocolDuration.even_statistics fam tm crossing even moment
      refine ⟨moment,?_,mean,tied,?_⟩
      · convert! stat using 2
        congr 2
        exact filter_congr_decidable ..
      · intro hr
        have ub := pair.2 hr
        have natural : 1 ≤ 2^crossing := Nat.one_le_pow _ _ (by decide)
        rw [fast_eq]
        unfold size
        simpa [Nat.cast_sub natural] using (Nat.cast_le (α:=ℚ)).mpr ub
    · constructor
      · apply (bridge _).mpr
        simpa only [hm] using fix
      · intro hlarge
        obtain ⟨tm,ht,eq,endAt⟩ := tagged (by omega)
        rw [twice] at eq
        refine ⟨tm,(bridge _).mpr ht,?_,fun d hd => (endAt d hd).trans (by omega)⟩
        have natural : 1 ≤ 2^crossing := Nat.one_le_pow _ _ (by decide)
        rw [fast_eq]
        unfold size
        simpa [Nat.cast_sub natural] using congrArg (Nat.cast : ℕ → ℚ) eq
