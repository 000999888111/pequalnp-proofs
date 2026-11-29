import PEqualNP.Defs
import Mathlib.Order.Extension.Linear

namespace PEqualNP.Outside.L_lib_1794
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

abbrev clash {n k : Nat} (c : Fin n → Fin k → Bool) (i : Fin n)
    (A : Finset (Fin k)) (z : Fin n) (B : Finset (Fin k)) :=
  ∃ j ∈ A, j ∈ B ∧ c i j ≠ c z j

noncomputable def word {n k : Nat} (c : Fin n → Fin k → Bool) (i : Fin n) (A : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun l : Fin k × Bool => l.1 ∈ A ∧ l.2 = c i l.1)

theorem word_mem {n k} (c : Fin n → Fin k → Bool) (i A) (l : Fin k × Bool) :
    l ∈ word c i A ↔ l.1 ∈ A ∧ l.2 = c i l.1 := by simp [word]

theorem reverse_clash {n k} {c : Fin n → Fin k → Bool} {i A z B}
    (h : clash c i A z B) : clash c z B i A := by
  obtain ⟨j,ha,hb,hd⟩ := h
  exact ⟨j,hb,ha,Ne.symm hd⟩

theorem enlarge {n k} {c : Fin n → Fin k → Bool} {i A A' z B B'}
    (h : clash c i A z B) (a : A ⊆ A') (b : B ⊆ B') : clash c i A' z B' := by
  obtain ⟨j,ha,hb,hd⟩ := h
  exact ⟨j,a ha,b hb,hd⟩

theorem word_conflict {n k} {c : Fin n → Fin k → Bool} {i A z B}
    (h : clash c i A z B) : word c i A ≠ word c z B := by
  obtain ⟨j,ha,_,hd⟩ := h
  intro eq
  have hh : (j,c i j) ∈ word c z B := eq ▸ (word_mem c i A _).mpr ⟨ha,rfl⟩
  exact hd ((word_mem c z B _).mp hh).2

def run (gs : List Gate) (xs : List Bool) := gs.foldl
  (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs

theorem run_prefix (gs : List Gate) (xs : List Bool) :
    ∃ ys, run gs xs = xs ++ ys := by
  induction gs generalizing xs with
  | nil => exact ⟨[],by simp [run]⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => xs.getD j false)
    obtain ⟨ys,hy⟩ := ih (xs ++ [b])
    exact ⟨b :: ys,by simpa [run,b,List.append_assoc] using hy⟩

theorem raw_wire (C : Circuit) (xs : List Bool) {w : Nat} (lt : w < xs.length) :
    (C.wires xs).getD w false = xs.getD w false := by
  obtain ⟨ys,hy⟩ := run_prefix C.gates xs
  change (run C.gates xs).getD w false = _
  rw [hy,List.getD_eq_getElem _ false (by simp; omega),List.getD_eq_getElem _ false lt]
  exact List.getElem_append_left lt

theorem raw_index {α : Type} [DecidableEq α] {stock : List (Finset α)} {T : Finset α}
    (mem : T ∈ stock) : ∃ p < stock.length, ∀ l : α,
    (stock.map (fun t => decide (l ∈ t))).getD p false = decide (l ∈ T) := by
  obtain ⟨p,hp,he⟩ := List.mem_iff_getElem.mp mem
  exact ⟨p,hp,fun l => by rw [List.getD_eq_getElem _ false (by simpa using hp)]; simp [he]⟩

theorem raw_side {n k} (c : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (m : Fin n → Finset (Fin k))
    (unique : ∀ i j, (∀ z, z ≠ i → c z j ≠ c i j) → j ∈ keep false i ∨ j ∈ keep true i)
    (separate : ∀ i z, i ≠ z → clash c i (m i) z (m z))
    (i : Fin n) (raw : (∃ l : Fin k × Bool, word c i (m i) = {l}) ∨
      ∃ b z, word c i (m i) = word c z (keep b z)) :
    ∃ b, m i ⊆ keep b i := by
  classical
  rcases raw with ⟨⟨j,v⟩,eq⟩ | ⟨b,z,eq⟩
  · have only : ∀ a ∈ m i, a = j := by
      intro a ha
      have h := (word_mem c i (m i) (a,c i a)).mpr ⟨ha,rfl⟩
      rw [eq,Finset.mem_singleton] at h
      exact congrArg Prod.fst h
    have du : ∀ z, z ≠ i → c z j ≠ c i j := by
      intro z hz
      obtain ⟨a,ha,_,hd⟩ := separate i z (Ne.symm hz)
      simpa [only a ha] using Ne.symm hd
    rcases unique i j du with h | h
    · exact ⟨false,fun a ha => only a ha ▸ h⟩
    · exact ⟨true,fun a ha => only a ha ▸ h⟩
  · have same : z = i := by
      by_contra ne
      obtain ⟨j,hj,_,hd⟩ := separate i z (Ne.symm ne)
      have h := (word_mem c i (m i) (j,c i j)).mpr ⟨hj,rfl⟩
      exact hd ((word_mem c z (keep b z) _).mp (eq ▸ h)).2
    subst z
    exact ⟨b,fun j hj => ((word_mem c i (keep b i) (j,c i j)).mp
      (eq ▸ (word_mem c i (m i) (j,c i j)).mpr ⟨hj,rfl⟩)).1⟩

theorem paid_direction {n k} (c : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (unique : ∀ i j, (∀ z, z ≠ i → c z j ≠ c i j) → j ∈ keep false i ∨ j ∈ keep true i)
    (stock : List (Finset (Fin k × Bool)))
    (supplied : ∀ T ∈ stock, (∃ l : Fin k × Bool, T = {l}) ∨
      ∃ b i, T = word c i (keep b i))
    (m : Fin n → Finset (Fin k)) (C : Circuit)
    (separate : ∀ i z, i ≠ z → clash c i (m i) z (m z))
    (outputs : ∀ i, ∃ w < stock.length + C.size, ∀ l : Fin k × Bool,
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word c i (m i))) :
    ∃ (D : Finset (Fin n)) (side : Fin n → Bool), D.card ≤ C.size ∧
      ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
        clash c i (keep (side i) i) z (keep (side z) z) := by
  classical
  choose w hw he using outputs
  have inj : Function.Injective w := by
    intro i z eq
    by_contra ne
    apply word_conflict (separate i z ne)
    ext l
    have hh := (he i l).symm.trans ((congrArg (fun j =>
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD j false) eq).trans (he z l))
    simpa using hh
  let D := Finset.univ.filter (fun i => stock.length ≤ w i)
  have mem (i) : i ∈ D ↔ stock.length ≤ w i := by simp [D]
  have cost : D.card ≤ C.size := by
    apply (Finset.card_le_card_of_injOn (s := D) (t := Finset.range C.size)
      (fun i => w i - stock.length) ?_ ?_).trans_eq (Finset.card_range _)
    · intro i hi
      have := (mem i).mp hi
      have := hw i
      apply Finset.mem_range.mpr
      change w i - stock.length < C.size
      omega
    · intro i hi z hz eq
      apply inj
      have := (mem i).mp hi
      have := (mem z).mp hz
      change w i - stock.length = w z - stock.length at eq
      omega
  have exists_side (i : Fin n) : ∃ b, i ∉ D → m i ⊆ keep b i := by
    by_cases inside : i ∈ D
    · exact ⟨false,fun no => (no inside).elim⟩
    have lt : w i < stock.length := Nat.lt_of_not_ge (fun h => inside ((mem i).mpr h))
    have eq : stock[w i] = word c i (m i) := by
      ext l
      have h := he i l
      rw [raw_wire C _ (by simpa using lt),List.getD_eq_getElem _ false (by simpa using lt)] at h
      simpa using h
    obtain ⟨b,hb⟩ := raw_side c keep m unique separate i
      (eq ▸ supplied (stock[w i]) (List.getElem_mem lt))
    exact ⟨b,fun _ => hb⟩
  choose side hs using exists_side
  exact ⟨D,side,cost,fun i hi z hz ne _ => enlarge (separate i z ne) (hs i hi) (hs z hz)⟩

def pairGate (p : Nat × Nat) : Gate := ⟨.or,[p.1,p.2]⟩
def bankCircuit (pairs : List (Nat × Nat)) : Circuit := ⟨pairs.map pairGate,0⟩

theorem bank_wires (xs : List Bool) (pairs : List (Nat × Nat))
    (ok : ∀ p ∈ pairs, p.1 < xs.length ∧ p.2 < xs.length) :
    (bankCircuit pairs).wires xs =
      xs ++ pairs.map (fun p => xs.getD p.1 false || xs.getD p.2 false) := by
  induction pairs generalizing xs with
  | nil => simp [bankCircuit,Circuit.wires]
  | cons p ps ih =>
    let b := xs.getD p.1 false || xs.getD p.2 false
    have lt (q) (hq : q ∈ ps) := ok q (List.mem_cons_of_mem p hq)
    have longer (q) (hq : q ∈ ps) :
        q.1 < (xs ++ [b]).length ∧ q.2 < (xs ++ [b]).length := by
      have := lt q hq
      simpa using (show q.1 < xs.length + 1 ∧ q.2 < xs.length + 1 by omega)
    have old {w : Nat} (hw : w < xs.length) : (xs ++ [b]).getD w false = xs.getD w false := by
      rw [List.getD_eq_getElem _ false (by simp; omega),List.getD_eq_getElem _ false hw]
      exact List.getElem_append_left hw
    have first : (pairGate p).op.eval ((pairGate p).inputs.map (fun i => xs.getD i false)) = b := by
      simp [pairGate,GateOp.eval,b]
    change (bankCircuit ps).wires (xs ++ [(pairGate p).op.eval
      ((pairGate p).inputs.map (fun i => xs.getD i false))]) = _
    rw [first]
    rw [ih _ longer]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]
    have same := List.map_congr_left (l := ps) (f := fun q : Nat × Nat =>
        (xs ++ [b]).getD q.1 false || (xs ++ [b]).getD q.2 false)
      (g := fun q => xs.getD q.1 false || xs.getD q.2 false)
      (fun q hq => by rw [old (lt q hq).1,old (lt q hq).2])
    rw [same]

theorem bank_reads (pairs : List (Nat × Nat)) (n : Nat)
    (bounded : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n) : ReadsBack n (bankCircuit pairs) := by
  intro j hj i hi
  have hj' : j < pairs.length := by simpa [bankCircuit] using hj
  have eq : gateAt (bankCircuit pairs) j = pairGate pairs[j] := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ hj]
    simp [bankCircuit]
  rw [eq] at hi
  have hp := bounded pairs[j] (List.getElem_mem hj')
  simp only [pairGate,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h | h <;> omega

theorem bank_tap (xs : List Bool) (pairs : List (Nat × Nat))
    (ok : ∀ p ∈ pairs, p.1 < xs.length ∧ p.2 < xs.length) (j : Nat) (hj : j < pairs.length) :
    ((bankCircuit pairs).wires xs).getD (xs.length + j) false =
      (xs.getD pairs[j].1 false || xs.getD pairs[j].2 false) := by
  rw [bank_wires xs pairs ok,List.getD_eq_getElem _ false (by simp; omega),
    List.getElem_append_right (by omega)]
  simp

def joinedMask {n k} (keep : Bool → Fin n → Finset (Fin k))
    (D : Finset (Fin n)) (side : Fin n → Bool) (i : Fin n) :=
  if i ∈ D then keep false i ∪ keep true i else keep (side i) i

theorem cross_sides {n k} {c : Fin n → Fin k → Bool} {keep : Bool → Fin n → Finset (Fin k)}
    (cross : ∀ i z, i ≠ z → clash c i (keep false i) z (keep true z))
    {i z} (ne : i ≠ z) (a b : Bool) (diff : a ≠ b) : clash c i (keep a i) z (keep b z) := by
  cases a <;> cases b
  · exact (diff rfl).elim
  · exact cross i z ne
  · exact reverse_clash (cross z i (Ne.symm ne))
  · exact (diff rfl).elim

theorem joined_separation {n k} (c : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (cross : ∀ i z, i ≠ z → clash c i (keep false i) z (keep true z))
    (D : Finset (Fin n)) (side : Fin n → Bool)
    (inside : ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
      clash c i (keep (side i) i) z (keep (side z) z)) :
    ∀ i z, i ≠ z → clash c i (joinedMask keep D side i) z (joinedMask keep D side z) := by
  intro i z ne
  have both (a) (ha : a ∈ D) (s : Bool) : keep s a ⊆ joinedMask keep D side a := by
    cases s <;> simp [joinedMask,ha]
  by_cases hi : i ∈ D
  · by_cases hz : z ∈ D
    · exact enlarge (cross i z ne) (both i hi false) (both z hz true)
    · rw [show joinedMask keep D side z = keep (side z) z by simp [joinedMask,hz]]
      exact enlarge (cross_sides cross ne (!(side z)) (side z) (by cases side z <;> decide))
        (both i hi _) (Finset.Subset.rfl)
  · by_cases hz : z ∈ D
    · rw [show joinedMask keep D side i = keep (side i) i by simp [joinedMask,hi]]
      exact enlarge (cross_sides cross ne (side i) (!(side i)) (by cases side i <;> decide))
        (Finset.Subset.rfl) (both z hz _)
    · simp only [joinedMask,hi,hz,ite_false]
      by_cases e : side i = side z
      · exact inside i hi z hz ne e
      · exact cross_sides cross ne _ _ e

theorem word_union {n k} (c : Fin n → Fin k → Bool) (i) (A B : Finset (Fin k))
    (l : Fin k × Bool) : decide (l ∈ word c i (A ∪ B)) =
      (decide (l ∈ word c i A) || decide (l ∈ word c i B)) := by
  by_cases a : l.1 ∈ A <;> by_cases b : l.1 ∈ B <;>
    by_cases v : l.2 = c i l.1 <;> simp [word,a,b,v]

theorem build_direction {n k} (c : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (cross : ∀ i z, i ≠ z → clash c i (keep false i) z (keep true z))
    (stock : List (Finset (Fin k × Bool))) (supplied : ∀ b i, word c i (keep b i) ∈ stock)
    (D : Finset (Fin n)) (side : Fin n → Bool)
    (inside : ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
      clash c i (keep (side i) i) z (keep (side z) z)) :
    ∃ (m : Fin n → Finset (Fin k)) (C : Circuit),
      (∀ i z, i ≠ z → clash c i (m i) z (m z)) ∧ C.size = D.card ∧
      ReadsBack stock.length C ∧ (∀ g ∈ C.gates, g.op = .or ∧ g.inputs.length = 2) ∧
      ∀ i, ∃ w < stock.length + C.size, ∀ l : Fin k × Bool,
        (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word c i (m i)) := by
  classical
  choose wire bound value using fun b i => raw_index (supplied b i)
  let pair := fun i => (wire false i,wire true i)
  let pairs := D.toList.map pair
  have bounded : ∀ p ∈ pairs, p.1 < stock.length ∧ p.2 < stock.length := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨bound false i,bound true i⟩
  have count : (bankCircuit pairs).size = D.card := by simp [bankCircuit,Circuit.size,pairs]
  refine ⟨joinedMask keep D side, bankCircuit pairs, joined_separation c keep cross D side inside,
    count,bank_reads pairs _ bounded,?_,?_⟩
  · intro g hg
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨rfl,rfl⟩
  · intro i
    by_cases hi : i ∈ D
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hi)
      have hj' : j < pairs.length := by simpa [pairs] using hj
      have get : pairs[j] = pair i := by simp [pairs,he]
      have jc : j < (bankCircuit pairs).size := by simpa [bankCircuit,Circuit.size] using hj'
      refine ⟨stock.length + j, by omega, fun l => ?_⟩
      let xs := stock.map (fun T => decide (l ∈ T))
      have len : xs.length = stock.length := by simp [xs]
      have tap := bank_tap xs pairs (fun p hp => len ▸ bounded p hp) j hj'
      rw [len,get] at tap
      change ((bankCircuit pairs).wires xs).getD (stock.length + j) false = _
      rw [tap]
      change (xs.getD (wire false i) false || xs.getD (wire true i) false) = _
      rw [show xs.getD (wire false i) false = _ from value false i l,
        show xs.getD (wire true i) false = _ from value true i l]
      simpa [joinedMask,hi] using (word_union c i (keep false i) (keep true i) l).symm
    · have lt := bound (side i) i
      refine ⟨wire (side i) i,by omega,fun l => ?_⟩
      rw [raw_wire _ _ (by simpa using lt)]
      simpa [joinedMask,hi] using value (side i) i l

namespace Implications

def Edge {ι : Type*} (bad : ι → ι → Bool → Prop) (x y : ι × Bool) :=
  y.2 = !x.2 ∧ bad x.1 y.1 x.2

abbrev Reach {ι : Type*} (bad : ι → ι → Bool → Prop) :=
  Relation.ReflTransGen (Edge bad)

def Consistent {ι : Type*} (bad : ι → ι → Bool → Prop) (side : ι → Bool) :=
  ∀ i z b, bad i z b → ¬ (side i = b ∧ side z = b)

theorem choices_iff_paths {ι : Type*} (bad : ι → ι → Bool → Prop)
    (swap : ∀ i z b, bad i z b → bad z i b) :
    (∃ side, Consistent bad side) ↔
      ∀ i, ¬ (Reach bad (i,false) (i,true) ∧ Reach bad (i,true) (i,false)) := by
  classical
  constructor
  · rintro ⟨side,valid⟩
    have step {x y : ι × Bool} (e : Edge bad x y) (h : side x.1 = x.2) : side y.1 = y.2 := by
      rcases x with ⟨i,b⟩
      rcases y with ⟨z,t⟩
      rcases e with ⟨rfl,forbid⟩
      have diff : side z ≠ b := fun eq => valid i z b forbid ⟨h,eq⟩
      cases b <;> cases hv : side z <;> simp_all
    have along {x y : ι × Bool} (p : Reach bad x y) (h : side x.1 = x.2) : side y.1 = y.2 := by
      induction p with
      | refl => exact h
      | tail _ e ih => exact step e ih
    rintro i ⟨a,b⟩
    cases h : side i with
    | false => exact Bool.noConfusion (h.symm.trans (along a h))
    | true => exact Bool.noConfusion (h.symm.trans (along b h))
  · intro paths
    let pred := fun x : ι × Bool => {z | Reach bad z x}
    let rank := fun x : ι × Bool => toLinearExtension (pred x)
    have monotone_edge {x y} (e : Edge bad x y) : rank x ≤ rank y :=
      toLinearExtension.monotone (show pred x ⊆ pred y from fun _ h => h.tail e)
    have different (i : ι) : rank (i,false) ≠ rank (i,true) := by
      intro same
      change pred (i,false) = pred (i,true) at same
      apply paths i
      constructor
      · exact (show (i,false) ∈ pred (i,true) from same ▸ (show (i,false) ∈ pred (i,false) from .refl))
      · exact (show (i,true) ∈ pred (i,false) from same.symm ▸ (show (i,true) ∈ pred (i,true) from .refl))
    let side := fun i => decide (rank (i,false) < rank (i,true))
    have chosen (i : ι) (b : Bool) (h : side i = b) : rank (i,!b) < rank (i,b) := by
      cases b with
      | false =>
        have hn : ¬ rank (i,false) < rank (i,true) := by simpa [side] using h
        exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (different i))
      | true => simpa [side] using h
    refine ⟨side,fun i z b forbid ⟨hi,hz⟩ => ?_⟩
    have iz := monotone_edge (x := (i,b)) (y := (z,!b)) ⟨rfl,forbid⟩
    have zi := monotone_edge (x := (z,b)) (y := (i,!b)) ⟨rfl,swap i z b forbid⟩
    exact (not_lt_of_ge iz) (((chosen z b hz).trans_le zi).trans (chosen i b hi))

def forbidden {n k} (c : Fin n → Fin k → Bool) (keep : Bool → Fin n → Finset (Fin k))
    (D : Finset (Fin n)) (i z : Fin n) (b : Bool) : Prop :=
  i ∉ D ∧ z ∉ D ∧ i ≠ z ∧ ¬ clash c i (keep b i) z (keep b z)

theorem mask_choices_iff_paths {n k} (c : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k)) (D : Finset (Fin n)) :
    (∃ side : Fin n → Bool, ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
      clash c i (keep (side i) i) z (keep (side z) z)) ↔
    ∀ i, ¬ (Reach (forbidden c keep D) (i,false) (i,true) ∧
            Reach (forbidden c keep D) (i,true) (i,false)) := by
  have sw : ∀ i z b, forbidden c keep D i z b → forbidden c keep D z i b :=
    fun _ _ _ ⟨hi,hz,ne,no⟩ => ⟨hz,hi,Ne.symm ne,fun h => no (reverse_clash h)⟩
  rw [← choices_iff_paths _ sw]
  constructor
  · rintro ⟨side,v⟩
    refine ⟨side,fun i z b ⟨hi,hz,ne,no⟩ ⟨si,sz⟩ => ?_⟩
    have h := v i hi z hz ne (si.trans sz.symm)
    exact no (by simpa only [si,sz] using h)
  · rintro ⟨side,v⟩
    refine ⟨side,fun i hi z hz ne eq => ?_⟩
    by_contra no
    apply v i z (side i) ⟨hi,hz,ne,?_⟩ ⟨rfl,eq.symm⟩
    simpa only [eq] using no

def Fits {n k} (c : Fin n → Fin k → Bool) (stock : List (Finset (Fin k × Bool))) (d : Nat) :=
  ∃ (m : Fin n → Finset (Fin k)) (C : Circuit), (∀ i z, i ≠ z → clash c i (m i) z (m z)) ∧
    C.size ≤ d ∧ ReadsBack stock.length C ∧ (∀ g ∈ C.gates, g.op = .or ∧ g.inputs.length = 2) ∧
    ∀ i, ∃ w < stock.length + C.size, ∀ l : Fin k × Bool,
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word c i (m i))

theorem gate_budget_iff_paths {n k} (c : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (cross : ∀ i z, i ≠ z → clash c i (keep false i) z (keep true z))
    (unique : ∀ i j, (∀ z, z ≠ i → c z j ≠ c i j) → j ∈ keep false i ∨ j ∈ keep true i)
    (stock : List (Finset (Fin k × Bool)))
    (hs : ∀ T, T ∈ stock ↔ (∃ l : Fin k × Bool, T = {l}) ∨ ∃ b i, T = word c i (keep b i))
    (d : Nat) :
    Fits c stock d ↔ ∃ D : Finset (Fin n), D.card ≤ d ∧
      ∀ i, ¬ (Reach (forbidden c keep D) (i,false) (i,true) ∧
              Reach (forbidden c keep D) (i,true) (i,false)) := by
  constructor
  · rintro ⟨m,C,sep,size,_,_,out⟩
    obtain ⟨D,side,card,h⟩ := paid_direction c keep unique stock (fun T h => (hs T).mp h) m C sep out
    exact ⟨D,card.trans size,(mask_choices_iff_paths c keep D).mp ⟨side,h⟩⟩
  · rintro ⟨D,card,paths⟩
    obtain ⟨side,h⟩ := (mask_choices_iff_paths c keep D).mpr paths
    obtain ⟨m,C,sep,size,back,ops,out⟩ := build_direction c keep cross stock
      (fun b i => (hs _).mpr (Or.inr ⟨b,i,rfl⟩)) D side h
    exact ⟨m,C,sep,size.le.trans card,back,ops,out⟩

end Implications

end PEqualNP.Outside.L_lib_1794

open PEqualNP.Outside.L_lib_1794 PEqualNP.Outside.L_lib_1794.Implications in
theorem PEqualNP.Outside.L_lib_1794 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, let I := Fin n
  let V := Fin k
  ∀ (code : I → V → Bool) (keep : Bool → I → Finset V),
  let clash := fun (i : I) (A : Finset V) (z : I) (B : Finset V) =>
    ∃ j ∈ A, j ∈ B ∧ code i j ≠ code z j
  let word := fun (i : I) (A : Finset V) => Finset.univ.filter
    (fun l : V × Bool => l.1 ∈ A ∧ l.2 = code i l.1)
  let supplied := fun (T : Finset (V × Bool)) =>
    (∃ l : V × Bool, T = {l}) ∨ ∃ b i, T = word i (keep b i)
  (∀ i z, i ≠ z → clash i (keep false i) z (keep true z)) →
  (∀ i j, (∀ z, z ≠ i → code z j ≠ code i j) → j ∈ keep false i ∨ j ∈ keep true i) →
  ∀ stock : List (Finset (V × Bool)), (∀ T, T ∈ stock ↔ supplied T) →
  ∀ d : Nat, (∃ (m : I → Finset V) (C : PEqualNP.CircuitLowerBounds.Circuit),
    (∀ i z, i ≠ z → clash i (m i) z (m z)) ∧ C.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack stock.length C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ i : I, ∃ w < stock.length + C.size, ∀ l : V × Bool,
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word i (m i))) ↔
  ∃ (D : Finset I) (side : I → Bool), D.card ≤ d ∧
    ∀ i ∉ D, ∀ z ∉ D, i ≠ z → side i = side z →
      clash i (keep (side i) i) z (keep (side z) z)
) := by
  dsimp only
  intro n k c keep cross unique stock hs d
  have canonical (l : Fin k × Bool) (T : Finset (Fin k × Bool)) :
      @decide (l ∈ T) (Classical.propDecidable _) = @decide (l ∈ T) (Finset.decidableMem l T) := by
    rw [Subsingleton.elim (Classical.propDecidable (l ∈ T)) (Finset.decidableMem l T)]
  have criterion := gate_budget_iff_paths c keep cross unique stock (fun T => hs T) d
  constructor
  · intro feasible
    have fit : Fits c stock d := by
      simpa only [Fits,word,canonical,Finset.mem_filter,Finset.mem_univ,true_and] using feasible
    obtain ⟨D,card,paths⟩ := criterion.mp fit
    obtain ⟨side,h⟩ := (mask_choices_iff_paths c keep D).mpr paths
    exact ⟨D,side,card,h⟩
  · rintro ⟨D,side,card,h⟩
    have fit := criterion.mpr ⟨D,card,(mask_choices_iff_paths c keep D).mp ⟨side,h⟩⟩
    simpa only [Fits,word,canonical,Finset.mem_filter,Finset.mem_univ,true_and] using fit
