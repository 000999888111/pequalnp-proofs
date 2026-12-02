import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130312__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0x3333333333333333,0xffffffff,0xffffccccffffcccc,0xf0f0f0f0f0f0f0f,0xff00cc00ff00cc00,0xff00aa00ff00aa00,0x555500005555,0x5555555555555555,0xc0c0c0c0c0c0c0c0],[0xffff0000ffff,0xcccc8888cccc8888,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xffffeeeeffffeeee,0xffffaaaa00000000,0x3030303030303030,0x333300003333,0xffffffffcccccccc,0xff33ff00ff33ff,0xffffccccffff0000,0xff00ff00ff00ff,0x3f3f3f3f3f3f3f3f,0xffffc0c0ffffc0c0,0xff55ff00ff55ff,0xff00cc00ff000000],[0xf0f0f0f000000000,0xff00ee00ff00ee00,0xffffcccc00000000,0xbbbbbbbbbbbbbbbb,0xf0f0a0a0f0f0a0a0,0x3333333300000000,0xffff3333ffff3333,0xfcfcfcfcfcfcfcfc,0xffffffffaaaaaaaa,0xff008800ff008800,0xffff8888ffff8888,0xffffffff30303030,0xeaeaeaeaeaeaeaea,0x3333222233332222,0xccccddddccccdddd,0xf0f0c0c0f0f0c0c0],[0x3333777733337777,0xfcfcf8f8fcfcf8f8,0xffffffffffffaaaa,0xaa00aa00aa00aa00,0xc0c0c0c0f0f0f0f0,0x33333333ffffffff,0xcc008800cc008800,0xeeeeeeee00000000,0x1111111111111111,0xffffeaeaffffeaea,0xeeeeeeeeaaaaaaaa,0xaaaaaaaaffffffff,0xccccccccffffffff,0xc0c08080c0c08080,0xff000000ff000000,0xfffff0f0fffff0f0],[0xffffeeeecccccccc,0xe0e0e0e0e0e0e0e0,0xffffbbbbffffbbbb,0x3030707030307070,0xc0c0c0c000000000,0xffffffff33333333,0xcfcf8f8fcfcf8f8f,0xa0a0a0a0a0a0a0a0,0xf0f0e0e0f0f0e0e0,0xffff0000ffffffff,0xaaaa0000aaaa0000,0xf0f0f0f030303030,0xffffaaaacccc8888,0x33330000ffff,0xff00aa0000000000,0xffcceeccffcceecc],[0xf0f00000f0f00000,0xfff0fff0fff0fff0,0x444400004444,0xff00bb00ff00bb00,0xffffffffffffcccc,0xf000f000f000f000,0xff00cc0000000000,0xff33ff00ffffff,0x3f3f00003f3f,0xffffeeee00000000,0xffffeeeeffffaaaa,0xcccc888800000000,0xff00ff00ff000000,0xffccffccffccffcc,0x505000005050,0xff11ff00ff11ff],[0xcccccccc88888888,0xffaaeeaaffaaeeaa,0xcccccccccccc8888,0xff00ff0033003300,0xf000f000f000f00,0x555500000000,0xff00ff00ff00aa00,0xf0f5f5f0f0f5f5f,0x5555ffffffff,0x3f3f3f3f0f0f0f0f,0xfcfcececfcfcecec,0xcfcfcfcfcfcfcfcf,0xfcfcccccfcfccccc,0xffffeeaaffffeeaa,0xffffffffff00cc00,0xfcccfcccfcccfccc],[0xffff8888ffffcccc,0xffffccccffff8888,0x88888888cccccccc,0xff00ee00ff00aa00,0xffffaaaaffffffff,0x8888888888888888,0xfffffafaf0f0f0f0,0xff00ea00ff00ea00,0xffffffffff00aa00,0xb0b0b0b0b0b0b0b0,0xbabababababababa,0xffff3333ffff0000,0xffffff00ffffff,0xfafafafafafafafa,0xf0f0fffff0f0ffff,0xff00cc00ff008800],[0xffffafaf0f0f0f0f,0xffff1111ffff1111,0xffffc0c0ffff0000,0xf000c000f000c000,0xf000a000f000a000,0xbbbbbbbbaaaaaaaa,0xffff3030ffff3030,0xffffffffffff0000,0xa0a0a0a0a0a0a0a,0x5050f0f0f0f0,0x111100001111,0xf0f03030f0f03030,0xf0f00000f0f0000,0xcc00cc00cc00cc00,0xa8a8a8a8a8a8a8a8,0xaaaa0000aaaa],[0xaaaabbbbaaaabbbb,0xf0f0a0a000000000,0xbbbbbbbb00000000,0xffff333300000000,0xf0fff0fff0fff0ff,0xff00dd55ff00dd55,0xffffaaaa33332222,0xfafaeaeafafaeaea,0xf0f3f3f0f0f3f3f,0xff00aa00ff00ff00,0xf0f0c0c0f0f00000,0xcccccccccccc0000,0xf0f00000f0f,0xc0c0d5d5c0c0d5d5,0xffffeeeeaaaaaaaa,0xff00ff00ff00cc00],[0x3333ffffffff,0xffffffff00005555,0x30303030ffffffff,0x55ff55ff55ff55ff,0x303030303030303,0xaaffaaffaaffaaff,0xcccccfcfcccccfcf,0xfafaf0f0fafaf0f0,0xff005500ff005500,0xf5f5f5f5f5f5f5f5,0xffff5555ffff5555,0xff008800ff00cc00,0xffffccccaaaa8888,0xffffffffcccc8888,0xff00ff00ffffff,0x1f1f1f1f1f1f1f1f],[0x3333333322222222,0xe0e0e0e0a0a0a0a0,0xf3f3f3f3f0f0f0f0,0x1111111155555555,0xff000000ff00,0xcccc0000cccc0000,0xeecceecceecceecc,0xaa88aa88aa88aa88,0x5555ffff5555ffff,0xaaaaa0a0aaaaa0a0,0xf0f00000f0f0,0xaaaaffffaaaaffff,0x3f3f2a2a3f3f2a2a,0xff00ee00ff000000,0xffff4444ffff4444,0xffffe0e0ffffe0e0],[0xffffffffeeeeeeee,0xffffeeeeffff0000,0x1515151515151515,0x3333333333330000,0xfff0f0f0fff0f0f0,0xffffa0a0ffffa0a0,0xfc00fc00fc00fc00,0x303333303033333,0xffffeaeac0c0c0c0,0xf0f0c0c0f0f0f0f0,0xffffbbbb33333333,0xffffffff00005050,0xffffaaaaffffeeee,0xf0f0c0c000000000,0x3300220033002200,0xccffddffccffddff],[0x777700007777,0xffffccccffffffff,0xf030f000f030f0,0xff33ff00000000,0xff00cc00ffffffff,0xc0c0d0d0c0c0d0d0,0xcccc8888cccccccc,0x33333333cccccccc,0xffff5050ffff5050,0xffff5555ffff0000,0xcc00cc00cc000000,0xff33bb33ff33bb33,0xcc44cc00cc44cc,0xf050f000f050f0,0xff55ff00000000,0xff00aa00ffffffff],[0xcccc8888ffffaaaa,0x30303030f0f0f0f0,0x3030303000000000,0xffff3f3fffff3f3f,0xeaeaeaeaaaaaaaaa,0xa0a0ffffa0a0ffff,0xccccc0c0ccccc0c0,0xafaaafaaafaaafaa,0xaaa0aaa0aaa0aaa0,0xff0fff0fff0fff0f,0xccffccffccffccff,0xaa00ff00aa00ff00,0xfafa0000fafa0000,0xcf0f8f0fcf0f8f0f,0xf0f0e0e0c0c0c0c0,0x4444cccccccc],[0xff00bb0033003300,0xff77ff00ff77ff,0x3333666633336666,0xff00aa0033002200,0x555533337777,0xfcf0f8f0fcf0f8f0,0xffcceecccccccccc,0xcccccccccc008800,0xff22aa00ff22aa,0xccccdcdcccccdcdc,0xccccddddcccccccc,0x5555555511111111,0xff00ffccffccff,0xffff00003333,0x333333333333ffff,0xeeeeeeeeeeee0000],[0x1010101010101010,0x3333333377777777,0xccccdddd00005555,0xf0f0b0b0f0f0b0b0,0xffffc0c000000000,0xbfbfbfbfbfbfbfbf,0x3f3f3f3f00000000,0x303000003030,0xeeeeeeeeeeeeaaaa,0xfff0fff0fff0fff,0x30f030f030f030f,0xfcf0fcf0fcf0fcf0,0xecececececececec,0xfaf0faf0faf0faf0,0x2222222222222222,0xf3f3f3f3f3f3f3f3],[0x3300330033003300,0xc0c0c0c0c0c0c0c,0x33003300330033,0xf000f000f000f0,0xfdfdccccfdfdcccc,0xfafa0000fafa,0xf5f50000f5f50000,0xffff0a0affff0a0a,0xa0a0f0f0a0a0f0f0,0xffffffff30307070,0xcfcf8f8f00000000,0x505030307070,0x30f070f030f070f0,0xffffffff00f030f0,0xff00dc50ff00dc50,0xf000d050f000d050],[0xff00dd5500000000,0xff00dd55ff00cc00,0x333300007777,0xf0a0e0a0f0a0e0a0,0xffaaeeaa00000000,0x55115500551155,0xfaaaeaaafaaaeaaa,0xffaaeeaaaaaaaaaa,0xffaaeeaaffaaaaaa,0xff0faf0f0f0f0f0f,0xffffffff00f050f0,0x5555ffffaaaa,0xff00ba00ff00ba00,0xff44ff00ff44ff,0xff00bb00ff00aa00,0x3f3f7f7f3f3f7f7f],[0x3f3f0000ffff,0xc0008000c0008000,0x3333444433334444,0xff00aa00cc008800,0xf0f08080f0f08080,0x33ff77ff33ff77ff,0xff00bb33ff00bb33,0xffff888800000000,0xffffeeaaffffaaaa,0x3333333333337777,0xff00cc00ff00ff00,0xffff8888ffff0000,0xffff8800ffff8800,0x777700003333,0xffffffffff00ee00,0x11111111ffffffff],[0xffc0eac0ffc0eac0,0xfcfcececf0f0a0a0,0xffcceeccff00aa00,0x33332222ffffaaaa,0xf0c0e0c0f0c0e0c0,0xffcceecc00000000,0x33113300331133,0xfcccecccfccceccc,0xffffbabaffffbaba,0xffffbbbbffffaaaa,0xffff8080ffff8080,0xffffffff00003333,0x3030202030302020,0xf3f3b3b3f3f3b3b3,0x3333333333332222,0xffff3333aaaa2222],[0xffff3333ffff2222,0xaaaa8888ffffcccc,0xbbbbbbbbbbbb0000,0xffffb0b0ffffb0b0,0x2222222233333333,0xeaeaeaeafafafafa,0xffffc0c0fffff0f0,0xeaeaeaea00000000,0xaaaaffaaaaaaffaa,0xf0ff00fff0ff00ff,0xccc0c0c0ccc0c0c0,0xc0c0ccccc0c0cccc,0xc8c8c8c8c8c8c8c8,0xff00f000ff00f000,0xcc000000cc000000,0xf0000000f0000000],[0xa0ffa0ffa0ffa0ff,0xc0ffc0ffc0ffc0ff,0xa0aaa0aaa0aaa0aa,0xf8f8f8f8f8f8f8f8,0x8800880088008800,0x7777777777777777,0x33ff33ff33ff33ff,0xa8fca8fca8fca8fc,0xa800a800a800a800,0x5757575757575757,0xa888a888a888a888,0x333033303330333,0x3330333033303330,0xaa0aaa0aaa0aaa0a,0xffa0ffa0ffa0ffa0,0xf0c0f0c0f0c0f0c0],[0xaa00aa00aa00aa,0x303303003033030,0xfcfccfcffcfccfcf,0x5555aaaa5555aaaa,0xf0f00f0ff0f00f0f,0xa0a0f0f0a0a0f0f,0x5f5f00005f5f,0x505ffff0505ffff,0xfefeeeeefefeeeee,0xf0f0fafaf0f0fafa,0xa0a0aaaaa0a0aaaa,0xff33ff00ff22aa,0xffffffff00ff22aa,0xff00dc00ff00dc00,0xff00dd00ff00cc00,0x11111111eeeeeeee],[0xff15ff00ff15ff,0xccccbbbbccccbbbb,0xfff0eca0fff0eca0,0xffffccccff008800,0xff44cc00ff44cc,0xffffeaaaffffeaaa,0xf0f0e0a0f0f0e0a0,0xffffeeaa00000000,0x115500001155,0xffffaaaaff008800,0xffffeeaaff00cc00,0x440000004400,0xffffdcdcffffdcdc,0xffffddddffffcccc,0xffffaaaa00002222,0xcfcf8f8f0f0f0f0f],[0xcccc9999cccc9999,0xff008800ff000000,0xff11ff00ff55ff,0xffff1133ffff1133,0xf050f0f0f0f0f0,0xffffccccffff8800,0xffff44ccffff44cc,0xffff50f0ffff50f0,0xffff55ffffff0000,0x5555ccccdddd,0x555500001111,0xbbbb0000bbbb,0xafaf0000afaf,0x5050ffffffff,0xaaaa0000ffff,0xff55ff00ff00ff],[0x3333ffffcccc,0xffff5555ffff1111,0xff00bb00ff000000,0xbfbfbfbf0f0f0f0f,0xffff3f3f0f0f0f0f,0x7070707030303030,0x1f1f00001f1f,0x11110000ffff,0x111111111111ffff,0xffff1010ffff1010,0xe0e0e0e0f0f0f0f0,0xffffeeccffffeecc,0xf0f1f1f0f0f1f1f,0xf000e000f000e000,0xff00ee0000000000,0xf0f0e0e0f0f0a0a0],[0xcc00880000000000,0x303131303031313,0xfcfcececcccccccc,0xc0c4c4c0c0c4c4c,0xcfcfdfdfcfcfdfdf,0xf000a00000000000,0xfff5fff0fff5fff,0xfff0faf0f0f0f0f0,0xff55ffffffffff,0xffffffff00ff55ff,0x111133333333,0x3333222200000000,0xffffbbbb00000000,0xccccdddd00000000,0xcccccccc00004444,0x333355557777],[0xffff1515ffff1515,0xffffe0e0ffffa0a0,0xffff1111ffff5555,0xffff3030fffff0f0,0xbabababaaaaaaaaa,0xffff3030ffff0000,0xeeaaeeaaeeaaaaaa,0x3300330033000000,0xbbbbbbbbbbbbaaaa,0x4f4f4f4f4f4f4f4f,0xffffbbbbffff0000,0x4545454545454545,0xcfcf0000cfcf,0xfafababafafababa,0xf0fcfcf0f0fcfcf,0xffffbbbbaaaaaaaa],[0xb0b0b0b0a0a0a0a0,0x4444444455555555,0xf0f03030f0f00000,0xcccc0000ffff,0x7777777733333333,0xe0e0e0e000000000,0xffffffff11111111,0xeeeeeeeeffffffff]]

def s0_T : Nat := 9476562641788044163
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,128]
def s0_QM : List Nat := [4,8,16,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,5,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 473 [0x36ff2,0x36f8b,0xa48f4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10014469530089851642
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SlicePropA s2_R s2_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s2_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_3 : List (List Nat) := decSt W_tab 473 [0x659083c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 473 [0x7745ad0,0x193e68af,0x19454218,0x659074e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 1) (nx := s2_x_3) (decHints s2_P 1 [1]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 4 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 4) (nx := s2_x_4) (decHints s2_P 8 [0x83088000]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 795741901218843403
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8]
def s3_QM : List Nat := [4,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 38844139500601482
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[1,3,7],[0,2,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,128]
def s4_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 8191 3 13 8192 67117057 549755813887 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 9262356915991249034
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,128,32768]
def s5_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 4095 4 12 4096 68736258049 281474976710655 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 9272771649045758127
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[0,1,2,3,5,7,15],[4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,8,32,128,32768]
def s6_QM : List Nat := [16,64,256,512,1024,2048,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68e8,0x193e68af,0x19454218,0x659074e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 4 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 8 [0x83020080]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 10055284024492657547
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,8,128]
def s7_QM : List Nat := [4,16,32,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 4 := lowSearchA s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 10068795029536345019
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[0,1,3,4,5,7,8,9,11,15],[2,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,2,8,16,32,128,256,512,2048,32768]
def s8_QM : List Nat := [4,64,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 12948046500200494
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9262443777409863562
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (217020518514230019,4,[0,3,4]) := mkSliceA (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (6124988953138320640,4,[1,2,4]) := mkSliceA (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (6148914691236517205,5,[3,1,2,4]) := mkSliceA (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SlicePropA s10_R s10_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SlicePropA s10_R s10_T (18374966859414961920,6,[1,0,2,4]) := mkSliceA (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SlicePropA s10_R s10_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SlicePropA s10_R s10_T (12297829382473034410,5,[1,2,3,4]) := mkSliceA (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SlicePropA s10_R s10_T (3689348814741910323,5,[0,3,4,2]) := mkSliceA (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SlicePropA s10_R s10_T (12297641735351828480,4,[1,2,3]) := mkSliceA (w := 17) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SlicePropA s10_R s10_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceDA := [(14757395258967641292,6,[0,2,3,4]),(217020518514230019,4,[0,3,4]),(6124988953138320640,4,[1,2,4]),(6148914691236517205,5,[3,1,2,4]),(18446462603027742720,5,[0,1,2,3]),(18374966859414961920,6,[1,0,2,4]),(12249977906276641280,4,[1,2,4]),(12297829382473034410,5,[1,2,3,4]),(3689348814741910323,5,[0,3,4,2]),(12297641735351828480,4,[1,2,3]),(868082074056920076,4,[0,3,4])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(2,4,0)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,3,0)]),(0,[]),(6,[]),(7,[]),(8,[]),(9,[]),(5,[(0,0,2)]),(5,[]),(0,[(0,2,3)]),(5,[(2,0,0)]),(5,[(2,2,0)]),(0,[(2,0,0)]),(0,[(2,2,0)]),(0,[(2,3,0)]),(10,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[1,7,8,9,11,14,17,19,23,31],[0,5,6,12,13,16,18,21,22,24,25,26,27,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,256,512,2048,16384,131072,524288,8388608,2147483648]
def s10_QM : List Nat := [1,32,64,4096,8192,65536,262144,2097152,4194304,16777216,33554432,67108864,134217728,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 20 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,6,12,3,4,9,2,8,10,7,5,11,20,14,15,23],[25,28,29,30,33,34,35,13,18,19,21,22,26,27,31,32],[36,38,39,41,42,44,50,51,52,54,55,56,57,58,17,59],[24,37,40,43,45,46,47,16,53,60,61,62,63,64,67,68],[48,49,65,66,69,70,72,73,74,76,80,81,82,83,86,87],[88,89,90,91,92,93,94,95,96,99,100,105,106,107,108,109],[0,71,75,77,78,79,84,85,97,98,101,102,103,104,110,111],[112]]
def s10_d_4 : List (List Nat) := decSt W_tab 473 [0x2f02f6c88a,0x65b7a0a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 2 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 473 [0x2ea44f5b9c,0x3f201a1bec,0x8f7fdb5ba2e,0x302b5aaf0b,0x302b5a9c9f,0x302b8dd1ac,0x2ea47bbc70,0x3a5eb2674e,0x3a5ee59c5b,0x3a4bf96191,0x2ea47bcca5,0x3a4bd75805,0x2ea459c319,0x3aaa745d0a,0x2f02f6c81e,0xc0c7e28e4,0x2ea47bbca8,0x42cbe48691,0x302b5c3c41,0x3a4ed74a57,0x302b5d1295,0x302b5aad2b,0x302b618110,0x2ea44f6bd4,0x302b6bb1f4,0x2ea4599cb8,0x562d969eaf16,0x302cc7e448,0x2eb0f71ed5,0xbba7f330c,0x3a5ee2257b,0x3a4bf5eab1,0x2ea47855c5,0x3a601faef7,0x3a58936cce,0x2eb115d7e2,0xbba9d38a8,0x3a6b67c212,0x2ec3ea2d26,0xbcd718dec,0x2ea4599cf0,0x3a601f9ed4,0x3a601f9eb0,0x3a601f9ed8,0x3ceec0bf46,0x3147432a5a,0x3a5ebacc0f,0x231c76f581,0x2eb0f71f0d,0x2ea8e92090]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 2) (nx := s10_x_4) (decHints s10_P 5 [0x84983d4949]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 50 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 473 [0x562d969f745d,0x903a45f8eac,0x562d969f1f5f,0x6bdc0be3e596,0x3a5eb4d055,0x6bdc0be3d31e,0x6bdc0beaa703,0x6bd8f7a41ec4,0x6bd8f782502c,0x6bd9041fccc1,0x562d969efa6b,0x6bd8f7a41edb,0x6bd8f7827aab,0x6bd9041ff740,0x96f59feaf31f,0x96f59feae0a7,0x96f59ff1b48c,0x59001a610bf5,0x6bd8f777cfdc,0x6bb60dc8dc9b,0x562d96c0c8d7,0x6bd8f807315d,0x2863851a4b8be,0x5625820b75750,0x6bda7e83119f,0x302b5aaf02,0x6bd8f7a41e9f,0x3a5eb26919,0x3a5eb256ad,0x3a5ee58bba,0x3a4bf950f0,0x6bd8f7a41ea1,0x2ea47bbc04,0x6bd8f778b8aa,0x562d986eed75,0x59001a623eab,0x6bd8f7790292,0x6bb60fff8ee1,0x562d98f77b1d,0x6bd8f89310fa,0x562fa21c1945,0x59001b6b3b5e,0x6bd8f881ff45,0x6bb7f99a759c,0x562f829261d8,0x3a5eb3f64f,0x5624ded5f853d,0x6be190ca4d71,0x5625820b744d8,0x5625820be18bd,0x562580dd1ddf3,0x74a2500a5c68,0x6bda7e82f9a3,0x6bda7e82ff27,0x6bda7e89d30c,0x6bd8f777bdd0,0x59001a60f986,0x59001a6376ec,0x59001f08617d,0x109233c491c45a,0x302b5a9706,0x302b5a9c8a,0x59001a60f980,0x302b61706f,0x59001a60f9f2,0x2ea44f5b33,0x6bd8f7820bcf,0x6bd9041f8864,0x3a5eb26739,0x6bd8f777cdff,0x3a5eb93b1e,0x3a4bcd0054,0x2ea44f6b68,0x3a5ec36c02,0x3a4bd73138,0x6bd8f781fee9,0x2ea4599c4c,0x6bd8f777bdb8,0x6bd8f777bde0,0x6bb60da6c26e,0x562d969eaeaa,0x6bd9041f817e,0x3a601f9e56,0x6bd9041f815a,0x6bd9041f8182,0x3a5874b355,0x6bd9041f8106,0x2eb0f71e69,0x6bb60da6e1cc,0xbba7e7f2f,0x6bdc12328bda,0x5be9f9c631c6,0x2ea44f5b6b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 50) (nx := s10_x_5) (decHints s10_P 228 [0x889b399b7b011b4b0888829eb4800880,0x991891086a05a180d158885a1ab3988,0x82990d62180b0bb9180b0b0ba91398c9,0xba2796a0d3a4252aaa0129a4aa05099a,0x92b0bca2698d0dabf95981bba289b688,0xd88ea13ba9b290b80bb0d24a8491d46,0x83b9090b1bfa23a9682bea03ca01dabf,0x10a80b4bfa211b5985bea01da081b00d,0xd0008821d21d1aeb0aeb9b11784b00d4,0x10d2051d6941d1a31d1a8851d001d1e0,0xd56b1b30d42e9297b1b20d40a1d88b1b,0x296b11d092298a4b4c1]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 93 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 473 [0x6bd8f777bdc9,0x6bd8f777bd9b,0x6bdc0be3cd91,0x6bd8f777bd87,0x6bd8f777bd9e,0x96f59feadb1a,0x6bd8f777cfd3,0x3a5eb26910,0x6bd8f778b8a1,0x6bd8f7790289,0x6bd8f89310f1,0x6bd8f881ff3c,0x5625820b73f4b,0x6bda7e82f99a,0x302b5a96fd,0x6bd8f777bd62,0x3a5eb25114,0x3a5eb25698,0x6bd8f777bd5e,0x3a5eb92a7d,0x3a4bccefb3,0x6bd8f777bd64,0x2ea44f5ac7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 93) (nx := s10_x_6) (decHints s10_P 521 [0xfb833223313498013861558011832303,0x9709281eb75790303a8003866b800803,0x3b928993322db22832b3131b1978fb81,0x91970415d9836b687a3866a886235b31,0xa015890d1515114525187374198e9721,0x988b0d08b0ca50b51b6a392b790ba58a,0xd22115450587388ea3991d081d58d0d3,0x73840d015820d011525087310d201501,0xd40221e0187311d200070d2224000156,0x28b1d401a1d450b0d73409841d000821,0xb21d93d0f920d15da3b6273448871d09,0xf96b90d2223b63b63b612d2888e1d223,0x371722888832df922d6228c3d22f9b3d,0xa373737376b6862d6d0d737373733727,0x1866be1d0931d670d0930d601df0d7b9,0xb01b7a591b8906e1c2d09b2d68882d8b,0x87388e2d59d2d00b62d11596b3b71d0b,0x5bbbc1d0cb0091d004a0414d204d110,0x1a01bc9698b1a0054d0834d0008813d,0xb66e28833d69d2d01b72d10697b02d1a,0xdb2d6125b41d60d40d60d9baa3b63b63,0x1d45bfa4092464d4187381b4b3be2d60,0xb2984d474d4cb44b40b9bf2d4b412d45,0x2b142911d0a10d0aaba0d09b909ab09d,0x73d295b2b03d0ac2d]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 23 = s10_d_7.length := by decide +kernel
def s10_d_8 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelNA s10_T 8 s10_d_8 := levelStepA_fast (nl := 23) (nx := s10_x_7) (decHints s10_P 32 [0x8e928886a2b91a91991888ab288db149,0x88a0d28890d1]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 9 := lowSearchA s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 16999940616948018155
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[],[1]],[0,1,3,5,6,7],[2,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [1,2,8,32,64,128]
def s11_QM : List Nat := [4,16]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,5,2]]
def s11_d_2 : List (List Nat) := decSt W_tab 473 [0xe8e2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelNA s11_T 2 s11_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 1 = s11_d_2.length := by decide +kernel
def s11_d_3 : List (List Nat) := decSt W_tab 473 [0x1ae2a2f,0x36f8b,0xa48f4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [0]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 3 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 3) (nx := s11_x_3) (decHints s11_P 5 [0x43801]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12144986137916319883
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceDA := [(1085102592571150095,4,[0,1,3]),(71777214294589695,4,[0,1,2]),(3689348814741910323,5,[0,2,3]),(12297829382473034410,5,[1,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,2,0)]),(3,[]),(3,[(2,2,0)]),(2,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[],[2]],[0,1,3,7,11,13,15],[2,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,128,2048,8192,32768]
def s12_QM : List Nat := [4,16,32,64,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,5,0,1,2,6,4,9,7]]
def s12_d_4 : List (List Nat) := decSt W_tab 473 [0x1300caf0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 473 [0x3bbbf7818b8,0x659074e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 7 [0x5488882]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 2 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 2) (nx := s12_x_5) (decHints s12_P 14 [0x4b3721100523e13e0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 197568495662
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (71777214294589695,5,[0,1,2,4]) := mkSliceA (w := 0) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceDA := [(71777214294589695,5,[0,1,2,4])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,2,5],[0,4,6,8,9,16,17])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,32]
def s13_QM : List Nat := [1,16,64,256,512,65536,131072]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 127 3 7 128 16513 2097151 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 11212726789901884315
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [1,2,8,16,128]
def s14_QM : List Nat := [4,32,64]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_2 : List (List Nat) := decSt W_tab 473 [0x61a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelNA s14_T 2 s14_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_2 : 1 = s14_d_2.length := by decide +kernel
def s14_d_3 : List (List Nat) := decSt W_tab 473 [0xa4931,0x889339,0x36f8b,0x3750f,0xa48f4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelNA s14_T 3 s14_d_3 := levelStepA_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 1 [0]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 5 = s14_d_3.length := by decide +kernel
def s14_d_4 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 5 [0x88880]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12153993474612111531
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[0,1,3,5,7,11,13,15],[2,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,8,32,128,2048,8192,32768]
def s15_QM : List Nat := [4,16,64,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9836011714754152586
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (12297829382473034410,5,[1,2,3,4]) := mkSliceA (w := 1) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(12297829382473034410,5,[1,2,3,4])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[1,3,7,11],[0,5,9,16,17,19])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,2048]
def s16_QM : List Nat := [1,32,512,65536,131072,524288]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 63 4 6 64 266305 16777215 s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelNA_nil s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9478532996690248586
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SlicePropA s17_R s17_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SlicePropA s17_R s17_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(18374966859414961920,5,[0,1,2]),(1085102592571150095,4,[0,3,1])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[(2,1,0)]),(1,[]),(1,[(2,0,0)]),(2,[]),(1,[(2,2,0)]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(1,1,2)]),(0,[(2,2,0)])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[1,3,7,8,9,15],[0,2,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,128,256,512,32768]
def s17_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 11 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,5,0,2,7,6,12,4,18,19,21,22,11,13,15,20],[23,29,32,8,14,16,17,24,25,27,28,30,33,26,31,35],[9,10,34,36,38,39,40,42,44,46,47,49,50,51,52,53],[54,55,56,57,58,59,63,64,70,71,72,77,82,1,37,41],[43,45,48,60,61,62,65,66,67,68,69,73,74,75,76,78],[79,80,81,83]]
def s17_d_3 : List (List Nat) := decSt W_tab 473 [0x1971a455]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelNA s17_T 3 s17_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := decSt W_tab 473 [0x6590893,0x3abdf09ae,0x1ccdff06,0x65b8a34,0xfc5804b6,0xfe4a6a3e,0x2ea44f5bc1,0x2053c7912,0x205434cf7,0x2054d7ddb,0x196e3d16,0x682024c,0x6591838,0x131f84b2,0x131f8469,0x3abd83008,0x663491c,0x25f3d9f6,0x25f3d9ad,0x3abd8358c,0x65aa929,0x3abdf0971,0x130171a7,0x160451fb,0x3abd8315c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 2 [0x4949]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 25 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := decSt W_tab 473 [0x37637a608a,0x2ea44f5c1b,0x2f9a478469,0x2ea629e107,0x3bbac92b7ba,0x2ea44f5c1c,0x2ea45a6781,0x2eb0f7e416,0xbba7f2584,0x2ea7db699b,0x2f9a4e581d,0x2ea45a1283,0xbba7ed086,0x2ea6b5d2a5,0x3545067404,0x2ea44f5b5a,0x2ea459ed8f,0x2eb0f76a24,0x2f9a4e6a55,0x2ea629f311,0x2ea44f6d3f,0x2ea47bbbfb,0xbbaa079fe,0x2ea44f5b45,0x2f9b69ab73,0x3bca28adafc,0x33852fadc5,0x2f9a477e77,0x2f9a4783fb,0x2f9a4e57e0,0x2ea44f5b5b,0x1d231f84a76,0x353868f772,0x2ea450560d,0x2ea44f5c1d,0x2ea629e099,0x2eb2c75d2e,0x31606d02f6,0x2ea56aae5d,0x2ea56ab3e1,0x2053c62ed,0x3bbac92b74c,0x2053c6871,0x205433c56,0x2ea44f6b5f,0x193e7ed4,0x2ea44f6b62,0x194552b9,0x65917ef,0x2ea44f5bc5,0x3551a3f096,0x2ea44f5bc7,0x2eb0f718d8,0xbba7e5a46,0x2ea4599d4a,0x2ea4599c52,0x3551a3f623,0x2ea4599d4c,0x2ea44f5abe,0x2ea4599c46,0x194f839d,0x66348d3,0x2ea44f5b3f,0x2ea44f5bc8,0x2ea44f5b1b,0x6590797,0xbba7e5fd1,0x2eb0f71ee1,0x2eb0f71f6a,0x2eb0f71ebd,0x1300cb39,0x1300caf0,0x3abd82fff]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := levelStepA_fast (nl := 25) (nx := s17_x_4) (decHints s17_P 104 [0x8378db07cb005988b1ab378b0087b882,0x82beb123b1988cb42ab58eb058130bdb,0x25b390486beb146b791a4343201b3902,0x2bf91a914aaab98a9012b8908b1056a5,0x10b2b8bd97a62b0a015]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 73 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := decSt W_tab 473 [0x2ea44f5b2c,0x2ea44f5afe,0x2ea44f5aea,0x2ea44f6d36,0x2f9a477e6e,0x2ea4505604,0x2ea56aae54,0x2053c62e4,0x193e68af,0x2ea44f5abe,0x193e6e33,0x2ea44f5ac1,0x19454218,0x659074e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelNA s17_T 6 s17_d_6 := levelStepA_fast (nl := 73) (nx := s17_x_5) (decHints s17_P 232 [0x11292220011db188fb2888bb1e2084b1,0x99001121081a25a00220a1ab68913921,0x888ca0887a1992bb6b594a1a916a13a1,0x7aa1d1121088800d0003a81d10cb268,0xd18850d4b000ba1002b18aab011830d0,0xd788890d2250d730d74b5b6a3e20080,0xf1d4886b1b60d35b5ba94cb08c1d128d,0x2821d38cba0d42eb70d340d41a439388,0x2d185bbb1b80d811ea11b10852d1142d,0xd56b3bc0d6b21520db92ab9bb1892d18,0xb6b3bd0d8b207b4a9abb9a19b2d3e041,0x3b3]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 14 = s17_d_6.length := by decide +kernel
def s17_d_7 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelNA s17_T 7 s17_d_7 := levelStepA_fast (nl := 14) (nx := s17_x_6) (decHints s17_P 21 [0xf908888192db0cb088cb2bb26249]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 8 := lowSearchA s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 12442509728149187756
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceDA := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,128]
def s18_QM : List Nat := [1,2,16,64]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := decSt W_tab 473 [0x36f82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelNA s18_T 3 s18_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelNA_nil s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 4 := lowSearchA s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12164126728394877135
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SlicePropA s19_R s19_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SlicePropA s19_R s19_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SlicePropA s19_R s19_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(6148914691236517205,4,[1,2,3]),(3689348814741910323,5,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[]),(2,[]),(0,[]),(2,[(0,0,2)]),(0,[(2,2,0)]),(3,[]),(2,[(0,0,1)]),(0,[(1,0,1)]),(2,[(2,0,0)]),(2,[(2,1,0)]),(2,[(2,2,0)]),(0,[(1,0,2)]),(0,[(2,0,0)]),(0,[(2,1,0)])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[[]],[0,1,2,3,6,7,11,13,15],[4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [1,2,4,8,64,128,2048,8192,32768]
def s19_QM : List Nat := [16,32,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 15 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,2,6,1,5,10,4,11,16,17,18,21,25,26,34,9],[14,15,19,20,23,24,27,28,30,33,42,8,45,13,64,66],[22,29,31,32,35,37,38,39,40,41,44,48,52,53,56,57],[58,60,61,63,65,69,71,0,36,43,46,47,49,12,50,51],[55,59,62,67,68,70,7,54,72,73,74,75,76,77,78,79],[80,81,82,85,86,90,91,83,84,87,88,89,92,93,94,95],[96,97,98,99,100]]
def s19_d_3 : List (List Nat) := decSt W_tab 473 [0xcd717,0x2c287d005]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelNA s19_T 3 s19_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelNA_nil s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 2 = s19_d_3.length := by decide +kernel
def s19_d_4 : List (List Nat) := decSt W_tab 473 [0x19c4d8f1,0x19c4d91f,0x19c38dc0,0x250f7d0ae,0x19c38cfb,0x194597b0,0xfc58596b,0x1ab954a1,0x193f9221,0x19466606,0x65a2b3c,0x19ec8ceb,0x7005221,0xbbb1b691f,0x1aabb08f,0x139dd43e,0x250f788fa,0x65a046f,0x1ab95473,0x19c455c2,0x250f7d109,0x19c38dc1,0xfc59018e,0x250f7d132,0x25173dc2b,0x250f7d089,0x250f7924d,0x2517277a8,0x19c392f5,0x19455353,0xfc58150e,0x1301e77a,0xfc592c0d,0x19468afa,0x65a5030,0x1ab955d8,0x205476a1c,0x1ab9547c,0x1ab95db5,0x193e6f97,0x2c276b513,0x3ea5730ce86,0x1940119e,0x65aaab9,0x193e6f98,0x196e3d16,0x682024c,0x1aabb06a,0x131f8469,0x25f3d9ad,0x8857f73,0xaa71f231cf8,0x2a9428fd1,0x1947db40,0x15230190,0x6595c4c,0x97104b5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 5 [0xe8dbf0df0d]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 57 = s19_d_4.length := by decide +kernel
def s19_d_5 : List (List Nat) := decSt W_tab 473 [0x2ea7db699b,0x10b53646d735,0x2f9a4e581d,0x3bbbf7ef267,0x2ea45a1283,0x2eb0f78f18,0xbba7ed086,0x2ea6b5d2a5,0x2f9a4e5809,0x2ea459ed8f,0x2eb0f76a24,0xbba7eab92,0x2ea6b5d2d3,0x3545067432,0x2f9a477e9c,0x19c38c8b,0x447995b1372,0x2ea56aae82,0x3bbbf7818e6,0x193e6944,0x193ec331,0x2ea44fafbf,0x19459716,0x2ea44fafd0,0x6595c4c,0x193e692f,0x44799e03349,0x2f9b69ab73,0x33852fadc5,0x2f9a477e77,0x1d231f84a76,0x2f9a4e5864,0x19c38ce6,0x250f7d080,0x2f9ceb6ed4,0x19c38c66,0x194542b2,0x2f9a4e57f1,0xfc58046d,0x447995b13f6,0x193e6958,0x2ea92d61ce,0x447995b134d,0x4479961ecb6,0x4478675b1ec,0x2ea44f5bc9,0x31606d02f6,0x31606d9c51,0x1ab95473,0x3bbc09a45bd,0x2ea56aae5d,0x2ea56ab3e1,0x2ea44f5bc0,0x30bc7488fe,0xdc5fbca6c,0x193e6989,0x3bbbf7818c1,0x3bbbf781e45,0x3bbac92b760,0x193e7ed4,0x2ea44f6b62,0x194552b9,0x2ea44f6b73,0x65917ef,0x2ea4599c46,0x194f839d,0x2ea4599c57,0x66348d3,0x2ea5b5c90a,0xaa732087e50,0x562d969eaeb5,0xbba7e5fd1,0x314738e344,0x1aabb061,0xaa7320f57c2,0x2eb0f71e74,0x1300caf0,0x2ea4508272,0x2ea7675799,0x2ea44f5bca,0xbba7e808f,0x65a2eee,0x1171d08ae9,0xbba7e8032,0x6c88270ae43,0x2ea44f5ad2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelNA s19_T 5 s19_d_5 := levelStepA_fast (nl := 57) (nx := s19_x_4) (decHints s19_P 234 [0xeb0362b298eb6888db36bb099cb3383,0xb80b490390402b0bd908881bc90688c9,0x2ca19ba0211a380baaba24b32aa22330,0x3bfb198884b698eaf0d29cada2e1d01d,0xa21d520d110d8b522820d5b100d3a0b2,0xd1a830d63630ea21d74a1da73b2a3913,0xbab8a61d169311d02a41d51d6b00d051,0xb080d270d320881d1b50d11871d8888f,0x9431b90d20898890d102b797870d91d4,0xd417c0dcb5a2b90d21eb50ba0d404a4,0xdeb898b1d15a1d59a560df97a7a321ba,0x40b2bc0d4031d44e0d04b8b0d42b1dd0,0xd1d07a]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 86 = s19_d_5.length := by decide +kernel
def s19_d_6 : List (List Nat) := decSt W_tab 473 [0x2ea44f5afe,0x2ea44f5aea,0x193e68d4,0x2f9a477e6e,0x19c38c5d,0x447995b1344,0x2ea56aae54,0x3bbbf7818b8,0x193e68af,0x193e6e33,0x2ea44f5ac1,0x19454218,0x2ea44f5ad2,0x659074e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelNA s19_T 6 s19_d_6 := levelStepA_fast (nl := 86) (nx := s19_x_5) (decHints s19_P 258 [0xc9000303238a188eb038eb3003db3bb1,0x98888ca669388aa689a6f93e9388d903,0xd114a22120d211d2810d119a000d2321,0xa18871d21161d0b2830d113a5bfb2821,0x38880d170d260d115b10d108f1d351da,0x2120d1d23db29888886a22a88a0d1ba0,0x4b6b70d794b20d4b4e0212d285b6a221,0x8b814b7a5a9b9b5afb4e1888822d4b00,0x2d2c1d2501d2b903d2f2d1038883b22d,0x280d589ab9b2b533d2813d26b284b2b3,0xd48ab592853d10043d388b82d542d9b0,0x478893d783d43b3b2b2b2b2b8b91d740,0x3b2ba2d762d40c3d6b4a74eb]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 14 = s19_d_6.length := by decide +kernel
def s19_d_7 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelNA s19_T 7 s19_d_7 := levelStepA_fast (nl := 14) (nx := s19_x_6) (decHints s19_P 22 [0x8888d91c9088b918eb108bb0ab81]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 8 := lowSearchA s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 17001066534034992111
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[0,1,2,3,5,6,7,8,9,11,13,14,15],[4,10,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [1,2,4,8,32,64,128,256,512,2048,8192,16384,32768]
def s20_QM : List Nat := [16,1024,4096]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 7 13 3 8 78536544841 549755813887 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelNA s20_T 5 s20_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x6e0]) s20_cfg (LevelNA_nil s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 6 := lowSearchA s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12306273760625339080
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceDA := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_4 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelNA s21_T 4 s21_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelNA_nil s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 5 := lowSearchA s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 12153754738854907786
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SlicePropA s22_R s22_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SlicePropA s22_R s22_T (12297829382473034410,6,[1,4,2,3]) := mkSliceA (w := 1) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SlicePropA s22_R s22_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SlicePropA s22_R s22_T (3689348814741910323,8,[0,4,2,3]) := mkSliceA (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SlicePropA s22_R s22_T (2459565876494606882,5,[4,2,3]) := mkSliceA (w := 1) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SlicePropA s22_R s22_T (217020518514230019,4,[0,3,4]) := mkSliceA (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SlicePropA s22_R s22_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SlicePropA s22_R s22_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SlicePropA s22_R s22_T (12249977906276641280,5,[1,2,4]) := mkSliceA (w := 9) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SlicePropA s22_R s22_T (6124988953138320640,4,[1,2,4]) := mkSliceA (w := 8) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SlicePropA s22_R s22_T (6148914691236517205,5,[3,1,2,4]) := mkSliceA (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceDA := [(18374966859414961920,8,[0,1,2,4]),(12297829382473034410,6,[1,4,2,3]),(1085102592571150095,6,[0,1,3,4]),(3689348814741910323,8,[0,4,2,3]),(2459565876494606882,5,[4,2,3]),(217020518514230019,4,[0,3,4]),(17361641481138401520,5,[0,1,3,4]),(17294086455919964160,4,[0,1,4]),(12249977906276641280,5,[1,2,4]),(6124988953138320640,4,[1,2,4]),(6148914691236517205,5,[3,1,2,4])]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,0),(2,3,0)]),(1,[]),(2,[(2,3,0)]),(3,[(2,2,0),(2,1,0)]),(4,[]),(3,[(2,1,0)]),(0,[(0,0,3),(2,3,0)]),(3,[(0,2,1),(1,2,1)]),(0,[(0,2,3),(1,1,4),(1,2,3)]),(3,[(0,2,1),(2,0,0)]),(0,[(0,2,3),(1,1,4),(2,0,0)]),(2,[]),(2,[(2,0,0)]),(5,[]),(0,[(0,2,3),(1,1,4),(2,5,0)]),(0,[(0,2,3),(1,1,4),(2,3,0)]),(3,[(0,2,1),(2,1,0)]),(3,[(2,0,0),(2,2,0)]),(3,[(2,0,0),(2,1,0)]),(6,[]),(7,[]),(3,[(1,2,1)]),(0,[]),(3,[(2,0,0),(1,4,1),(0,3,5)]),(8,[]),(9,[]),(3,[(2,0,0),(2,2,0),(2,1,0)]),(1,[(2,1,0)]),(0,[(2,0,0),(2,2,0),(2,3,0)]),(0,[(2,2,0),(2,3,0)]),(0,[(2,3,0),(1,4,0)]),(3,[(2,1,0),(1,4,0),(0,5,2)]),(0,[(2,3,0),(1,4,0),(0,5,2)]),(3,[(2,1,0),(1,4,0),(0,5,3)]),(8,[(2,2,0)]),(0,[(2,3,0)]),(10,[]),(3,[(0,0,2),(1,4,1)]),(3,[]),(0,[(0,0,2),(1,4,3)]),(3,[(0,0,2),(1,2,1)]),(0,[(0,0,2),(1,2,3)]),(3,[(0,0,2),(2,1,0)]),(0,[(0,0,2),(2,3,0)]),(3,[(2,2,0)]),(1,[(2,2,0)]),(3,[(1,0,2),(2,2,0)]),(3,[(1,0,2),(2,1,0)]),(0,[(1,0,2),(2,3,0)]),(3,[(0,0,1),(1,4,2)]),(3,[(0,0,1),(2,4,0)]),(3,[(0,0,1),(2,2,0)]),(0,[(0,0,3),(2,2,0)]),(3,[(0,0,1),(2,1,0)]),(3,[(1,0,1),(2,2,0)]),(0,[(1,0,3),(2,2,0)]),(3,[(1,0,1),(2,1,0)]),(3,[(2,1,0),(0,4,0)]),(0,[(1,0,3),(2,3,0)]),(0,[(0,2,3),(1,1,4)]),(3,[(0,2,1)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(2,0,0)]),(3,[(2,1,0),(1,4,2)]),(0,[(0,2,3),(2,3,0)]),(3,[(1,2,1),(0,0,4)]),(3,[(1,2,1),(2,0,0)]),(0,[(1,2,3),(2,0,0)]),(3,[(1,2,1),(2,2,0)]),(3,[(1,2,1),(2,1,0)]),(0,[(1,2,3),(2,3,0)]),(3,[(1,2,1),(2,4,0)]),(0,[(2,0,0),(2,2,0)]),(3,[(2,2,0),(0,4,0)]),(3,[(2,2,0),(0,4,1)]),(0,[(2,3,0),(0,4,0)]),(3,[(2,1,0),(1,4,0)]),(3,[(2,1,0),(0,4,2)]),(0,[(2,3,0),(0,4,2)]),(0,[(2,3,0),(1,4,2)]),(3,[(0,0,2)]),(0,[(0,0,2)]),(3,[(0,0,1)]),(0,[(0,0,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(3,[(2,0,0)]),(0,[(2,0,0)]),(0,[(2,2,0)])]
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[[]],[1,3,7,8,9,10,14,15,17,21,27,29],[0,2,5,6,12,13,16,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,256,512,1024,16384,32768,131072,2097152,134217728,536870912]
def s22_QM : List Nat := [1,4,32,64,4096,8192,65536,16777216,33554432,67108864,268435456,1073741824]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 89 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[11,1,19,4,24,36,2,5,27,35,38,22,20,12,18,13],[45,3,29,0,17,44,88,21,25,72,90,92,93,95,57,59],[60,89,94,97,101,108,84,6,7,96,98,100,104,105,107,109],[111,63,82,83,91,99,102,106,110,112,113,114,119,127,134,137],[69,139,147,85,9,16,23,37,40,52,115,116,117,118,123,125],[126,128,130,65,131,132,133,66,135,138,144,145,148,156,158,73],[74,75,80,86,103,30,33,42,51,53,54,56,120,121,122,124],[129,67,136,70,140,142,143,146,150,151,153,154,155,157,159,166],[76,77,87,10,14,15,26,31,39,41,47,48,50,55,58,62],[64,71,141,149,152,160,162,163,165,167,169,170,171,173,174,175],[178,180,183,78,79,81,8,28,32,34,43,46,49,61,68,161],[164,168,172,176,177,179,181,182,184]]
def s22_d_4 : List (List Nat) := decSt W_tab 473 [0x1f976bb9,0x1f9a0cb2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelNA_nil s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 2 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := decSt W_tab 473 [0x3a60e9091e,0x3a60243394,0x3a5eb25279,0x2e9fefd60e5,0x2e9fefca34f,0x2e9fa145828,0x3a602308d9,0x3a5eb267f9,0x314d80de52,0x2ea45aff0c,0x3a5fc49b5f,0x3a63a8433f,0x3a5eb38018,0x2ea67f392b,0x3a6260852d,0x3e6f79cf8a,0x7b198404fcc,0x3a62608536,0x3e6f79e02b,0x7b19840606d,0x32bb69052d,0x2eb0f9bd1c,0x231f76f2e9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelNA s22_T 5 s22_d_5 := levelStepA_fast (nl := 2) (nx := s22_x_4) (decHints s22_P 3 [0xe89a]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 23 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := decSt W_tab 473 [0x10a7c66ef1922a,0x10a7bab48e9bdd,0x6bd8f777beca,0x5625820be92b3,0x5624c72fc7d5e,0x6bd9041ff247,0x562d97800630,0x6bd8f777be39,0x562d96a0434d,0x6bdec80f28aa,0x6bd8f777becb,0x60ebf1bc2a74,0x5bde5ef06087,0x6bd8f777be69,0x562d969ebac5,0x6bdd15e020db,0x6bdd14cf0594,0x5dc7cce309cf,0x96f59feadbcd,0x96f59ff23409,0x96e9e5886453,0x6bdba0a93088,0x6bd90420c27e,0x562d969ff028,0x6bd9050b1659,0x562d978a4403,0x5644f971a13c,0x562d978a4834,0x96f5a15b8914,0x96f59feadbce,0x96e9f22fa878,0x6be23c890d1e,0x2e9fefd60dc,0x6bdba0a9304c,0x3a6022ff0e,0x3a5eb25758,0x6bdba0a9304e,0x314d80cdb1,0x5625821c85aa4,0x5624e5eefbfd7,0x6bdaf01334c0,0x562f82927279,0x6bd90420c457,0x562d969ff201,0x5625822f82f6d,0x5625820be295e,0x5624c665459a8,0x6bd8f777ce91,0x5624c72fc0ca9,0x5624f8115f0f5,0x562d969eba4c,0x3a5eb3800f,0x6bdfd0f38732,0x5ddf1bde3391,0x3e6f72f618,0xe6261e11e5710,0xe625626b4875a,0x6bd9043e3af7,0x5644f8a4ccc0,0x562d96bd73b8,0x6bdfd0f3873b,0x6bdd21736c30,0x5ddf1bde4432,0x3e6f72f621,0xe6261e11e67b1,0xe625626b497fb,0x6bd8f777ce81,0x562d96bd6823,0x6bd9043e3afb,0x6bd9043e3a7f,0x2eb115d7e2,0x6bdc12328be3,0x562d9901c991,0x562d96bd73e3,0x5be9f9c64267,0x178d7c8f87e363,0x562d969f9778,0x562d969f9edc,0x5bea066df568,0x178d7c8f8ebcd5,0x5644f8980dca,0x5644f898152e,0x6bd9041f8185,0x5644f897309e,0x5644f8973091,0x564974815b2d,0x6bd8f7790e29,0x6bd9042173e4,0x6bb60da8621c,0x6bdc123965fc,0x675731e72a61,0x562d990c0b95,0x2eb0f91147,0xbba7fff7f,0x5bea066e0128,0x562d96a1569a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelNA s22_T 6 s22_d_6 := levelStepA_fast (nl := 23) (nx := s22_x_5) (decHints s22_P 122 [0x8aae7d83a00d8872ac0d832a8688b99a,0x87910d0c5d4a79bab5d10d88b5d3ac1d,0x90b5a83b0b3ad5d20d6ba08bb6aa020d,0x918e0d82f90bd0d829ae0d799ca8eb8b,0xe1d8e1d41f0db9840d50d0a40de1d883,0xda970d490be5d6db59e5d860dda0a60d,0x918d14b094b0982b098184b480d9901,0x1980d4b]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 96 = s22_d_6.length := by decide +kernel
def s22_d_7 : List (List Nat) := decSt W_tab 473 [0x10a7c66ef19221,0x5625820be18fa,0x6bd8f7783754,0xc743e13c3d5374,0x562d969f1f5f,0x6bdec8084f38,0x6bdc0beaa703,0xc74991f7e6d0fa,0x5bde52489ce5,0xc74b7b72813e1e,0x6bdd14cf058b,0x96f59feadb5f,0xc743e328309627,0x9f2b4d47293f1de,0x6bd8f777be0c,0x6bd8f7783cdf,0xc743e13c3d58f9,0x6bd9041ff740,0xc743e13c3d58ff,0x562d969f24ea,0x116ebd479f914f3,0x9f2dff11b070f5a,0x116ebd478eed315,0x96f59ff1b48c,0x116ebd478eed31b,0x96e9e587e4d6,0x3a6022ff05,0x5625821c85a9b,0xc743e3283095eb,0x6bd8f881ff45,0xc743e3283095ed,0x562f829261d8,0x9f2b4d47293f24d,0x6bd8f777be0d,0x9f2b4d47293f1a2,0x5625820b73f54,0x5625820be18bd,0x9f2b4d47293f1a4,0x5624c66544907,0x6bd8f777bdf0,0x6bdd216c821d,0xe6261e1177d9e,0xc743e13c3cea1d,0x6bd9041f8864,0xc743e13c3cea23,0x562d969eb60e,0x6bdd216c8226,0xe6261e1177da7,0x6bd8f777cdff,0x3a5eb93b1e,0x6bd8f777ce05,0x2ea44f6b68,0x6bd8f777bddc,0x6bd8f777bde0,0xc743e13c3ce2bf,0x562d969eaeaa,0x6bd9041f817e,0x6bd9041f8182,0x6bd9041f8106,0x2eb0f71e69,0xc743e13c3cee54,0x6bd8f777bde3,0xc743e13eaa2ad8,0xc743e13c3cee7f,0xc7499d9f6465db,0x6bdc12328bda,0x562d969eba3f,0x562d990bf6c3,0x562d969eba6a,0x5be9f9c631c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelNA s22_T 7 s22_d_7 := levelStepA_fast (nl := 96) (nx := s22_x_6) (decHints s22_P 1021 [0xa06d0f1d9a3906d0100f1d8f1df1d155,0x33515184a802d3a0802d02d100002d82,0xa61b2a619010d05a46b3513a439a51e4,0x1128d6f3d5a816f3d609191966f3d76b,0xd92795000530d4820d31439422032931,0xd60909c3d0930d718ca828891220d282,0x21553536d09ca26d0911936d09709726,0xd13f0d82248d50d010b4940d8229229,0x390a5050b5530401d140d10170d4da36,0x335145111d0a80dcb510a46d60d50a15,0x4d7904d02200531d421d351434450d5,0x970d5122d804d0b80d112dda8912d498,0xd0b11d114dfa19faf0d614d73b132d10,0xdda890224d2012100352d442dfa22d14,0x34d09570d518941d87b891498b897924,0x966d41d34d0911966d09609734d58,0x8a797a7954d1e08a005b01d7a7a44d0b,0xd54d000d0872d7a7a74d0b00864d0e7a,0x351464d1551892d58d000d51d0000d00,0x591bc1d076d51d5944591bc1d62d1b3b,0x69b709686d26290d92d1972d02a2d76d,0xd29b2d2086d66d1da2d0191966d1d82d,0x2d0ac2db2d550ab2d52d4b20139521b2,0xd51d598f2d3f2d3f2d51e2d3153a512d,0x92792c2d2002202803d94d61df2d0494,0xd4a0613d092d702271d4968d61d0282d,0xd71d81d03d019b4d881d781d781d09d2,0x84d282aa021b222c4d96d2291591db4,0x2315a6d394243293511591d8296da4d,0x533d423d3139e4d5445032935115d4d4,0x23d8949892b793b59f4d028959201501,0x1d33d091551a1d1aeb18921d891a89c9,0x95a7b696b09d4d6bb70943d11d09093,0xd315b6d44e2d433318b9a1dfb16909b9,0x535d425d314c6d54456b3331115d4505,0x61d591a593b5905d595945d41a6b351,0x89c9895955d591a3b593b598953d1a4b,0x63d1a1ac94b0891591a1a1ec925d891a,0xb9b93ba2d0e6935d1b4b9d6d59cb3518,0xd7b6909b9b98e6d696978d09b963dbb7,0x9b91b53d69bb709169b9b92e69b90915,0x507dcb073d512025088d53951573d29b,0xd200275d7b083d45d22021b20283d291,0xa9686ca64ba967607d17d660b71d6675,0x973df4d020200098d28273d2a99953d0,0xd0237d4983d55d020008283d289227d4,0x7a9a999992b22d637d9949a999798947,0xa9868627da9a99999857d6a8da99963d,0xd77d094ba9a99999aba1d7602ea99986,0xa0a47d6a510a6a5515393955206a2932,0x29215613d87d687d81dfa8b8d70977d6,0xd93dd8d66a790d7b0290dd6d020b8222,0xd93d57d6a43d533d6a93d0997d191993,0x19f8d1b0909e8d6090977090985d0997,0xd6a7d19695d7096d3d67d85d0909185d,0x790d0909d6a7db7d695de6d06695d6b7,0xc7d75d17d90df6d219eb90d]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 70 = s22_d_7.length := by decide +kernel
def s22_d_8 : List (List Nat) := decSt W_tab 473 [0x6bd8f777bd9b,0x6bdc0be3cd91,0x6bd8f777bd9e,0x96f59feadb1a,0x6bd8f881ff3c,0x5625820b73f4b,0x6bd8f777bd62,0x3a5eb25114,0x6bd8f777bd5e,0x3a5eb92a7d,0x6bd8f777bd64,0x2ea44f5ac7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelNA s22_T 8 s22_d_8 := levelStepA_fast (nl := 70) (nx := s22_x_7) (decHints s22_P 496 [0x3d001514011139a000399b1e0a3d0290,0xd7d400a3d3c0d1004d7d2a2e0a3d343a,0x914120401e3112912913301e101e189b,0xa0da0d293810d44115a033114411aa13,0xda0d330d11b0d141513394b0d5820d05,0xa0d340d1c3d54b0db0d8ca48a0d343a0,0x870d44112915e330d5e1860db0d4850d,0x8aab11821d44880d331139141441101,0x98a798a0022d08a02906bfbeaea00100,0xa1e08a79842d0eea32d1e0399b1e08a7,0x201289b6be0d49b1d22a0f9f9841deae,0x9b1d32d002b1d00b2fbf9fb0e849f90b,0xd2882db1d4972d0f9f9862d1b2b1d494,0xc0d11131a2d1113911184d1113129192,0x448c2d33444b42d444e31140d1114111,0xd48b3d343b3db3d3a4d14103d1318e2d,0xa6d0891da5d4871db3d32914a5d4b52,0xd49e95a000d90b00d4d09b0e90002901,0x49e972d000e9000d9795b79d90004b50,0x90f4d0e9d90d9088e4de949d9794bc2d,0x4bd2d290e9e9d9d9e9e94bf0de9e9d9d,0xe19825d0c6d7729718888a1de9e9d9d9,0xb841d19196e783b860d19192b3a77390,0x855d77845d19192be4d774be2d1e1984,0xd774b61d29719192e719192b4a771919,0x19192b23]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_x_8 := toC16 s22_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_8 : 12 = s22_d_8.length := by decide +kernel
def s22_d_9 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_9 : LevelNA s22_T 9 s22_d_9 := levelStepA_fast (nl := 12) (nx := s22_x_8) (decHints s22_P 26 [0x5a393984a39394e298c0d393989a2929,0x8d0d39398ba29298]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 10 := lowSearchA s22_B s22_l_9 (by decide +kernel)

def s23_T : Nat := 9836038261947015343
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (12297829382473034410,8,[1,2,3,4]) := mkSliceA (w := 1) s23_B s19_B s19_L (by decide +kernel)
def s23_Z : List SliceDA := [(12297829382473034410,8,[1,2,3,4])]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[],[0,5,15,23,27],[4,8,11,16,19,21,25,26])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [1,32,32768,8388608,134217728]
def s23_QM : List Nat := [16,256,2048,65536,524288,2097152,33554432,67108864]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 1 255 5 8 256 4311810305 1099511627775 s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_8 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelNA s23_T 8 s23_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 2 [0xffe0]) s23_cfg (LevelNA_nil s23_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 9 := lowSearchA s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 9227735631286730922
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (14757395258967641292,8,[0,2,3,4]) := mkSliceA (w := 2) s24_B s17_B s17_L (by decide +kernel)
def s24_Z : List SliceDA := [(14757395258967641292,8,[0,2,3,4])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[1,7,15,16,31],[0,9,11,13,20,23,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,128,32768,65536,2147483648]
def s24_QM : List Nat := [1,512,2048,8192,1048576,8388608,16777216,134217728,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 1023 5 10 1024 1100586419201 1125899906842623 s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_8 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelNA s24_T 8 s24_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x10fe0]) s24_cfg (LevelNA_nil s24_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 9 := lowSearchA s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 9836067953055939504
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (1085102592571150095,5,[3,0,1,4]) := mkSliceA (w := 0) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceDA := [(1085102592571150095,5,[3,0,1,4])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[4,5,7,27],[0,6,19,20,21])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,128,134217728]
def s25_QM : List Nat := [1,64,524288,1048576,2097152]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 1 31 4 5 32 33825 1048575 s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelNA s25_T 5 s25_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelNA_nil s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 6 := lowSearchA s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 9838289859897761920
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceDA := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[7,13,19,31],[3,5,9,12,18,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide)) (by decide +kernel)
def s26_PM : List Nat := [128,8192,524288,2147483648]
def s26_QM : List Nat := [8,32,512,4096,262144,536870912]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 0 63 4 6 64 266305 16777215 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_5 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelNA s26_T 5 s26_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelNA_nil s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 6 := lowSearchA s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 12144986344074750139
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s27_B s12_B s12_L (by decide +kernel)
def s27_Z : List SliceDA := [(18446462603027742720,7,[0,1,2,3])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[],[0,3,4,5,11,13,16,17,23,29],[2,8,9,12,20,21,22])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [1,8,16,32,2048,8192,65536,131072,8388608,536870912]
def s27_QM : List Nat := [4,256,512,4096,1048576,2097152,4194304]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 1 127 10 7 128 (ofL [72624976668147841,8]) (ofL [1152921504606846975,1023]) s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelNA s27_T 7 s27_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x11fe0]) s27_cfg (LevelNA_nil s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 8 := lowSearchA s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 39125618772344971
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SlicePropA s28_R s28_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SlicePropA s28_R s28_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceDA := [(12297829382473034410,4,[1,2,3]),(71777214294589695,4,[0,1,2]),(1085102592571150095,4,[0,1,3])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[[]],[0,1,3,7],[2,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [1,2,8,128]
def s28_QM : List Nat := [4,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 3 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,1,0,4,5,2]]
def s28_d_3 : List (List Nat) := decSt W_tab 473 [0xdf222]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelNA s28_T 3 s28_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelNA_nil s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_3 : 1 = s28_d_3.length := by decide +kernel
def s28_d_4 : List (List Nat) := decSt W_tab 473 [0x193e6916,0x19c38c5d,0x193e6e33]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelNA s28_T 4 s28_d_4 := levelStepA_fast (nl := 1) (nx := s28_x_3) (decHints s28_P 2 [0]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 3 = s28_d_4.length := by decide +kernel
def s28_d_5 : List (List Nat) := decSt W_tab 473 [0x193e68a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelNA s28_T 5 s28_d_5 := levelStepA_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 9 [0x154211320]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 6 := lowSearchA s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 141330193875082
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SlicePropA s29_R s29_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceDA := [(12297829382473034410,6,[1,2,3,4])]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[],[1,3,7,15],[0,5,6,9,11,13,14,17,23,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,128,32768]
def s29_QM : List Nat := [1,32,64,512,2048,8192,16384,131072,8388608,2147483648]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 1 1023 4 10 1024 1074791425 1099511627775 s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelNA s29_T 6 s29_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xce0]) s29_cfg (LevelNA_nil s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 7 := lowSearchA s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 9836011852193106090
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,19,23),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceDA := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[1,3,5,11,23],[0,9,17,19])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,2048,8388608]
def s30_QM : List Nat := [1,512,131072,524288]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 0 15 5 4 16 69905 1048575 s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_5 : List (List Nat) := decSt W_tab 473 [0x3a5eb2510b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelNA s30_T 5 s30_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelNA_nil s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 6 := lowSearchA s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 18374859193996808208
def s31_R : List Nat := [0,1,2,3,4,5]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,20,28),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (263882790727680,5,[5,0,1]) := mkSliceA (w := 12) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SlicePropA s31_R s31_T (6148914691236517205,9,[5,3,4,2,1]) := mkSliceA (w := 0) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SlicePropA s31_R s31_T (17361641477096079360,7,[3,4,0,1]) := mkSliceA (w := 36) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SlicePropA s31_R s31_T (71777214294589695,6,[5,2,1,0,4]) := mkSliceA (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SlicePropA s31_R s31_T (280375465082880,5,[1,0,2]) := mkSliceA (w := 40) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SlicePropA s31_R s31_T (14757395258967641292,6,[5,3,0,4,2]) := mkSliceA (w := 2) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SlicePropA s31_R s31_T (280375465148160,8,[5,1,0,2]) := mkSliceA (w := 8) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SlicePropA s31_R s31_T (18374966859414961920,10,[5,4,0,2,1]) := mkSliceA (w := 8) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SlicePropA s31_R s31_T (17361641481138401520,9,[3,5,4,0,1]) := mkSliceA (w := 4) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SlicePropA s31_R s31_T (264913582817280,5,[3,0,1]) := mkSliceA (w := 36) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SlicePropA s31_R s31_T (281470681808895,9,[5,3,1,0,2]) := mkSliceA (w := 0) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SlicePropA s31_R s31_T (3689348814741910323,6,[3,4,2,5,0]) := mkSliceA (w := 0) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SlicePropA s31_R s31_T (12297829382473034410,6,[3,5,4,2,1]) := mkSliceA (w := 1) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SlicePropA s31_R s31_T (17294086455919964160,8,[5,4,0,1]) := mkSliceA (w := 12) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SlicePropA s31_R s31_T (17294086451893370880,5,[4,0,1]) := mkSliceA (w := 44) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SlicePropA s31_R s31_T (18446744069414584320,8,[3,4,1,0,2]) := mkSliceA (w := 32) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_16 : SlicePropA s31_R s31_T (4294967295,7,[2,3,4,0,1]) := mkSliceA (w := 0) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_17 : SlicePropA s31_R s31_T (1085102592571150095,6,[5,3,1,4,0]) := mkSliceA (w := 0) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceDA := [(263882790727680,5,[5,0,1]),(6148914691236517205,9,[5,3,4,2,1]),(17361641477096079360,7,[3,4,0,1]),(71777214294589695,6,[5,2,1,0,4]),(280375465082880,5,[1,0,2]),(14757395258967641292,6,[5,3,0,4,2]),(280375465148160,8,[5,1,0,2]),(18374966859414961920,10,[5,4,0,2,1]),(17361641481138401520,9,[3,5,4,0,1]),(264913582817280,5,[3,0,1]),(281470681808895,9,[5,3,1,0,2]),(3689348814741910323,6,[3,4,2,5,0]),(12297829382473034410,6,[3,5,4,2,1]),(17294086455919964160,8,[5,4,0,1]),(17294086451893370880,5,[4,0,1]),(18446744069414584320,8,[3,4,1,0,2]),(4294967295,7,[2,3,4,0,1]),(1085102592571150095,6,[5,3,1,4,0])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_17
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,4,2),(0,1,5)]),(1,[(0,1,2)]),(2,[(1,2,1),(1,3,1),(0,0,5)]),(3,[(1,3,4)]),(4,[]),(5,[(1,2,3)]),(6,[(2,1,0),(0,4,2)]),(7,[(1,2,1),(1,4,1),(2,5,0)]),(8,[(1,3,2),(1,4,2),(0,0,6),(2,4,0)]),(9,[]),(10,[(0,2,3),(2,5,0),(0,6,4)]),(1,[(0,4,3),(1,5,2),(0,1,2)]),(7,[(1,2,1),(0,4,3),(1,6,5),(0,4,5)]),(8,[(1,3,2),(1,4,2),(0,4,1),(0,0,6)]),(1,[(0,1,2),(0,3,4),(2,6,0)]),(1,[(2,2,0),(0,3,4),(0,1,2)]),(1,[(2,0,0),(0,3,4),(0,1,2)]),(1,[(0,4,3),(0,1,2)]),(8,[(1,3,2),(1,4,2),(0,0,6),(0,6,1)]),(8,[(1,3,2),(1,4,2),(0,0,6),(0,7,1)]),(8,[(1,3,2),(1,4,2),(0,0,6),(0,5,1)]),(1,[(0,3,4),(2,1,0),(0,6,2)]),(8,[(1,3,2),(1,4,2),(0,0,6),(2,7,0)]),(1,[(0,3,4),(2,2,0),(1,6,1)]),(8,[(1,3,2),(1,4,2),(0,0,6),(2,5,0)]),(1,[(0,4,3),(2,5,0),(2,2,0)]),(8,[(1,3,2),(1,4,2),(0,0,5),(0,7,6)]),(8,[(1,3,2),(0,4,1),(1,6,2),(0,0,7)]),(1,[(0,2,4),(2,1,0),(0,6,2)]),(1,[(0,2,4),(2,2,0),(1,6,1)]),(6,[(2,2,0),(0,4,1)]),(6,[(2,1,0),(1,4,2)]),(8,[(1,3,2),(1,4,2),(0,4,5)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,7,0),(0,8,3)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,3,0),(1,8,7)]),(10,[(0,1,3),(0,2,5)]),(6,[(2,1,0)]),(10,[(0,1,2),(2,3,0)]),(1,[(0,2,3),(2,1,0),(0,6,2)]),(1,[(0,2,3),(2,2,0),(1,6,1)]),(6,[]),(7,[(1,2,1),(1,4,1),(2,4,0),(0,7,5)]),(7,[(1,2,1),(1,4,1),(2,5,0),(1,7,4)]),(1,[(0,1,2),(0,0,2),(1,6,4)]),(1,[(0,1,2),(2,4,0),(0,6,3)]),(1,[(0,1,2),(2,4,0),(2,3,0)]),(1,[(0,1,2),(2,4,0),(2,2,0)]),(1,[(0,1,2),(2,4,0),(2,0,0)]),(1,[(0,1,2),(2,3,0),(2,2,0)]),(1,[(0,1,2),(2,3,0),(2,0,0)]),(7,[(1,2,1),(1,4,1),(0,4,5)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,5,0)]),(1,[(0,1,2),(2,5,0)]),(1,[(0,1,2),(2,2,0),(2,0,0)]),(1,[(0,1,2),(2,4,0)]),(1,[(0,1,2),(2,3,0)]),(1,[(2,1,0),(0,5,2)]),(1,[(2,2,0),(1,5,1)]),(1,[(0,1,2),(2,2,0)]),(1,[(0,1,2),(2,0,0)]),(1,[(0,1,2),(2,2,0),(1,6,1)]),(1,[(0,0,2),(2,1,0),(0,6,2)]),(1,[(0,0,2),(2,2,0),(1,6,1)]),(6,[(2,1,0),(0,4,3)]),(6,[(2,1,0),(0,0,1)]),(6,[(2,1,0),(2,3,0)]),(1,[(2,4,0),(2,2,0),(1,6,1)]),(6,[(2,2,0),(2,1,0)]),(6,[(2,1,0),(2,0,0)]),(1,[(2,3,0),(2,1,0),(0,6,2)]),(7,[(1,2,1),(1,4,1),(2,6,0)]),(1,[(2,3,0),(2,2,0),(1,6,1)]),(6,[(2,1,0),(1,1,2)]),(1,[(2,2,0),(2,1,0),(0,6,2)]),(1,[(2,2,0),(0,1,2),(2,6,0)]),(1,[(2,0,0),(2,1,0),(0,6,2)]),(1,[(2,0,0),(2,2,0),(1,6,1)]),(9,[(2,1,0)]),(1,[(0,4,2),(1,5,3),(0,1,2)]),(11,[(1,2,3)]),(1,[(1,4,2)]),(7,[(1,2,4),(1,2,1),(1,4,1)]),(1,[(2,3,0)]),(1,[(2,0,0)]),(8,[(1,3,4),(1,3,2),(0,0,6)]),(1,[(2,4,0),(1,5,2)]),(1,[(2,4,0)]),(12,[]),(8,[(1,3,4),(1,3,2),(0,4,6)]),(1,[]),(8,[(1,3,4),(1,3,2),(0,6,1)]),(7,[(1,2,4),(1,2,1),(0,4,6)]),(10,[(0,1,3),(2,2,0)]),(10,[(0,1,3),(2,5,0)]),(10,[(2,2,0),(2,4,0)]),(10,[(2,2,0),(2,0,0)]),(7,[(1,2,4),(1,2,1),(2,5,0),(1,7,1)]),(10,[]),(10,[(1,3,2)]),(5,[]),(7,[]),(7,[(1,2,1),(1,4,5),(2,4,0)]),(1,[(1,4,2),(0,1,5),(2,4,0)]),(10,[(1,3,2),(0,1,5),(2,2,0)]),(8,[(1,3,2),(1,4,5),(0,0,6)]),(1,[(1,4,2),(0,1,5),(2,3,0)]),(10,[(1,3,2),(0,1,5),(2,4,0)]),(7,[(1,2,1),(1,4,5),(2,6,0)]),(1,[(1,4,2),(0,1,5),(2,6,0)]),(10,[(1,3,2),(0,1,5),(2,6,0)]),(7,[(1,2,1),(1,4,5),(2,0,0)]),(1,[(1,4,2),(0,1,5),(2,0,0)]),(10,[(1,3,2),(0,1,5),(2,0,0)]),(13,[]),(14,[]),(15,[]),(10,[(1,3,2),(0,5,0),(0,1,6)]),(1,[(0,4,0),(1,5,2),(0,1,6)]),(3,[]),(16,[(0,1,2)]),(8,[]),(8,[(2,4,0)]),(10,[(2,2,0)]),(15,[(2,2,0)]),(11,[]),(16,[]),(7,[(1,2,1),(0,4,3),(1,2,6),(0,4,5)]),(10,[(0,2,4),(1,3,5),(0,2,3)]),(10,[(0,2,4),(1,3,5),(0,1,3)]),(1,[(0,4,3),(1,5,2)]),(7,[(1,2,1),(0,4,3),(1,6,1)]),(8,[(1,3,2),(1,4,2),(0,0,5)]),(8,[(1,3,2),(1,4,2),(0,5,1)]),(8,[(1,3,4),(1,5,2),(0,0,6)]),(10,[(0,2,4),(1,5,3),(0,1,6)]),(2,[]),(1,[(0,4,3),(1,4,2),(0,1,6)]),(8,[(1,3,2),(1,4,2),(0,0,6)]),(1,[(0,4,3)]),(1,[(0,4,3),(2,0,0)]),(8,[(1,3,2),(0,4,1),(0,0,5)]),(1,[(1,4,2),(0,1,2)]),(10,[(1,3,2),(0,1,2)]),(7,[(1,2,1),(1,4,1),(1,2,6)]),(1,[(1,4,2),(2,3,0)]),(1,[(1,4,2),(2,0,0)]),(10,[(2,2,0),(1,5,3)]),(1,[(1,4,2),(0,3,5)]),(7,[(1,2,1),(0,4,3),(1,4,1)]),(1,[(1,4,2),(0,1,5),(2,2,0)]),(1,[(0,2,0),(1,4,5)]),(1,[(1,2,0),(0,1,5)]),(1,[(1,4,2),(0,5,0)]),(1,[(1,4,2),(1,5,0),(0,1,6)]),(10,[(0,2,3)]),(10,[(0,2,3),(2,2,0)]),(8,[(1,3,2),(1,4,2),(2,4,0)]),(1,[(2,4,0),(0,5,3)]),(1,[(2,4,0),(2,3,0)]),(1,[(2,4,0),(2,0,0)]),(1,[(2,3,0),(2,0,0)]),(1,[(2,2,0)]),(8,[(1,3,2),(0,0,5),(2,4,0)]),(8,[(1,3,2),(0,0,5),(2,6,0)]),(2,[(1,2,1),(0,0,4)]),(1,[(0,4,2),(1,5,3),(2,0,0)]),(17,[]),(7,[(1,2,1),(0,4,5),(2,6,0),(0,7,3)]),(1,[(0,4,2),(2,5,0),(0,6,3)]),(2,[(2,3,0)]),(10,[(0,2,3),(2,4,0),(1,6,5)]),(1,[(0,4,2),(2,3,0),(1,6,5)]),(8,[(1,3,2),(0,4,5)]),(7,[(1,2,1),(0,4,5),(2,3,0),(1,7,6)]),(7,[(1,2,1),(2,5,0),(0,6,4)]),(7,[(1,2,1),(2,4,0)]),(16,[(1,3,2)]),(10,[(0,2,0),(1,5,3),(0,1,6)]),(7,[(1,2,1),(2,5,0),(0,6,0)]),(7,[(2,4,0)]),(7,[(1,2,1),(2,4,0),(2,3,0)]),(10,[(0,1,3),(2,2,0),(2,4,0)]),(7,[(1,2,1),(2,4,0),(2,5,0)]),(1,[(0,1,2),(2,4,0),(2,5,0)]),(10,[(0,1,3),(2,2,0),(2,5,0)]),(7,[(1,2,1),(2,4,0),(2,0,0)]),(10,[(0,1,3),(2,2,0),(2,0,0)]),(7,[(1,2,1),(2,3,0),(2,5,0)]),(1,[(0,1,2),(2,3,0),(2,5,0)]),(10,[(0,1,3),(2,4,0),(2,5,0)]),(7,[(1,2,1),(2,3,0),(2,0,0)]),(10,[(0,1,3),(2,4,0),(2,0,0)]),(7,[(1,2,1),(2,5,0),(2,0,0)]),(1,[(0,1,2),(2,5,0),(2,0,0)]),(10,[(0,1,3),(2,5,0),(2,0,0)]),(1,[(0,2,0),(2,3,0),(1,6,5)]),(7,[(1,2,1),(0,5,0),(2,3,0),(1,7,6)]),(10,[(2,2,0),(1,5,3),(0,1,6)]),(8,[(1,3,2),(2,4,0)]),(10,[(2,3,0),(2,2,0)]),(2,[(1,2,1),(2,3,0)]),(7,[(1,2,1),(2,4,0),(1,6,5)]),(1,[(2,4,0),(1,5,2),(0,1,6)]),(7,[(2,4,0),(2,3,0)]),(7,[(2,4,0),(2,0,0)]),(10,[(0,2,4),(0,5,3)]),(8,[(1,3,2),(1,4,2),(0,4,1)]),(10,[(0,2,4),(2,5,0)]),(10,[(0,2,4),(2,3,0)]),(7,[(1,2,1),(0,4,3),(1,6,1),(0,4,5)]),(8,[(1,3,2),(1,4,2),(0,6,1)]),(7,[(1,2,1),(0,4,3),(1,6,1),(2,4,0)]),(7,[(1,2,1),(0,4,3),(1,6,1),(2,5,0)]),(8,[(1,3,2),(1,4,2),(2,5,0)]),(10,[(2,3,0)]),(8,[(1,3,2),(1,4,2),(2,6,0)]),(7,[(1,2,1),(0,4,3),(1,6,1),(2,7,0)]),(7,[(1,2,1),(0,4,3),(1,6,1),(2,0,0)]),(7,[(1,2,1),(0,4,3),(0,6,5),(1,4,1)]),(8,[(1,3,2),(0,4,5),(1,4,5)]),(8,[(1,3,2),(1,4,5),(0,0,5)]),(7,[(1,2,1),(0,4,3),(1,6,5)]),(8,[(1,3,2),(1,4,5),(0,5,1)]),(7,[(1,2,1),(0,4,3),(0,6,0),(1,7,1)]),(10,[(2,2,0),(0,5,4)]),(7,[(1,2,1),(0,4,3),(1,4,1),(2,6,0)]),(0,[(2,2,0)]),(1,[(0,4,3),(2,5,0)]),(1,[(0,4,3),(2,2,0)]),(7,[(1,2,1),(0,4,3),(1,4,1),(2,5,0)]),(7,[(1,2,1),(0,4,3),(1,4,1),(2,7,0)]),(9,[(2,2,0)]),(7,[(1,2,1),(0,4,3),(1,4,1),(2,0,0)]),(8,[(1,3,2),(1,4,2),(0,5,6)]),(8,[(1,3,2),(0,4,5),(0,6,1)]),(8,[(1,3,2),(0,4,1),(1,6,2)]),(7,[(1,2,1),(0,4,3),(0,4,0),(1,7,1)]),(8,[(1,3,2),(0,4,1),(2,4,0)]),(8,[(1,3,2),(0,4,1),(2,6,0)]),(8,[(1,3,2),(2,5,0)]),(8,[(1,3,2),(0,4,1),(2,5,0)]),(7,[(1,2,1),(0,4,3),(0,4,5)]),(1,[(0,4,2),(0,1,2)]),(10,[(2,3,0),(0,5,2)]),(7,[(1,2,1),(1,4,1),(0,4,5),(1,7,3)]),(6,[(0,1,2)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,7,0)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,3,0)]),(10,[(2,3,0),(1,5,2)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,6,0)]),(7,[(1,2,1),(1,4,1),(0,4,5),(2,0,0)]),(1,[(0,4,0),(1,5,2)]),(1,[(0,4,0),(0,1,2)]),(7,[(1,2,1),(1,4,1),(0,4,0)]),(1,[(1,4,0),(0,1,2)]),(2,[(1,2,1),(1,3,1),(0,0,4)]),(7,[(1,2,1),(1,4,1),(1,4,0),(2,5,0)]),(7,[(1,2,1),(1,4,1),(1,4,0),(2,6,0)]),(1,[(0,3,2),(0,1,2)]),(7,[(1,2,1),(1,4,1),(0,3,6)]),(10,[(0,2,4),(2,2,0)]),(1,[(0,3,0),(0,1,2)]),(1,[(0,1,2),(0,4,5)]),(1,[(0,1,2),(1,4,5)]),(1,[(0,1,2),(0,3,5)]),(1,[(0,1,2),(0,5,0)]),(1,[(0,1,2),(1,5,0)]),(1,[(0,1,2),(0,2,0)]),(1,[(1,0,2),(0,1,2)]),(7,[(1,2,1),(1,4,1),(0,5,6)]),(10,[(0,2,0),(0,1,2)]),(7,[(1,2,1),(1,4,1),(0,6,0)]),(7,[(1,2,1),(1,4,1),(2,3,0)]),(7,[(1,2,1),(1,4,1),(2,0,0)]),(10,[(0,1,2),(0,5,0)]),(7,[(1,2,1),(1,4,1),(2,4,0)]),(1,[(1,4,2),(2,4,0)]),(1,[(1,4,2),(2,2,0)]),(10,[(0,2,3),(2,3,0)]),(10,[(0,2,3),(2,0,0)]),(7,[(1,2,1),(1,4,1),(0,5,0),(1,4,7)]),(7,[(1,2,1),(1,4,1),(2,4,0),(0,7,3)]),(10,[(0,2,0),(2,2,0)]),(7,[(1,2,1),(1,4,1),(2,4,0),(2,3,0)]),(10,[(0,2,3),(2,5,0)]),(1,[(2,4,0),(2,2,0)]),(7,[(1,2,1),(1,4,1),(2,4,0),(2,5,0)]),(7,[(1,2,1),(1,4,1),(2,4,0),(2,0,0)]),(1,[(2,3,0),(2,2,0)]),(7,[(1,2,1),(1,4,1),(2,3,0),(2,5,0)]),(7,[(1,2,1),(1,4,1),(2,3,0),(2,6,0)]),(7,[(1,2,1),(1,4,1),(2,3,0),(2,0,0)]),(1,[(1,4,2),(1,5,0)]),(1,[(2,2,0),(2,0,0)]),(7,[(1,2,1),(1,4,1),(2,5,0),(2,6,0)]),(7,[(1,2,1),(1,4,1),(2,5,0),(2,0,0)]),(7,[(1,2,1),(1,4,1),(2,6,0),(2,0,0)]),(7,[(1,2,1),(0,4,5),(1,6,3),(1,6,1)]),(1,[(0,4,2),(1,5,3)]),(1,[(1,4,2),(2,5,0)]),(8,[(1,3,2),(0,0,5),(2,5,0)]),(8,[(1,3,2),(2,4,0),(2,5,0)]),(2,[(1,2,1),(2,4,0)]),(7,[(1,2,1),(0,4,5),(1,4,5)]),(7,[(1,2,1),(1,4,5),(0,6,0)]),(7,[(1,2,1),(1,4,5)]),(7,[(1,2,1),(1,4,5),(2,3,0)]),(7,[(1,2,1),(1,4,5),(2,5,0)]),(10,[(1,2,3),(0,1,5),(2,3,0)]),(16,[(1,3,2),(0,1,2)]),(7,[(1,2,1),(0,4,0),(1,6,1)]),(10,[(0,2,0),(0,1,5)]),(7,[(1,2,1),(0,4,0),(1,6,1),(2,4,0)]),(7,[(1,2,1),(0,4,0),(1,6,1),(2,3,0)]),(7,[(1,2,1),(0,4,0),(1,6,1),(2,5,0)]),(7,[(1,2,1),(0,4,0),(1,6,1),(2,7,0)]),(7,[(1,2,1),(0,4,0),(1,6,5)]),(7,[(1,2,1),(0,4,5),(0,6,0)]),(15,[(1,3,1),(2,2,0)]),(7,[(1,2,1),(0,4,5),(1,6,3)]),(7,[(1,2,1),(0,4,5)]),(7,[(1,2,1),(2,4,0),(0,6,5)]),(7,[(1,2,1),(0,4,5),(2,6,0)]),(7,[(1,2,1),(0,4,5),(2,4,0)]),(7,[(1,2,1),(0,4,5),(2,3,0)]),(7,[(1,2,1),(2,5,0),(1,6,4)]),(7,[(1,2,1),(0,4,5),(2,5,0)]),(7,[(1,2,1),(0,4,5),(2,0,0)]),(7,[(1,2,1),(2,5,0)]),(7,[(1,2,1),(0,5,0),(1,3,6)]),(7,[(1,2,1),(0,5,0),(2,4,0)]),(7,[(1,2,1),(0,5,0),(2,3,0)]),(7,[(1,2,1),(0,5,0),(2,6,0)]),(7,[(1,2,1),(0,5,0),(2,5,0)]),(10,[(0,1,3),(2,3,0)]),(10,[(0,1,3),(2,2,0),(2,3,0)]),(10,[(0,1,3),(2,4,0),(2,3,0)]),(1,[(0,1,2),(1,2,3)]),(10,[(0,1,3),(2,3,0),(2,0,0)]),(8,[(1,3,2),(0,5,1)]),(8,[(1,3,2),(0,5,1),(2,6,0)]),(7,[(1,2,1),(0,5,0),(2,6,0),(0,7,3)]),(10,[(0,3,0),(2,5,0),(0,6,4)]),(7,[(1,2,1),(1,5,0),(2,4,0)]),(4,[(2,0,0)]),(7,[(1,2,1),(1,5,0),(2,5,0)]),(4,[(2,1,0)]),(10,[(2,3,0),(2,4,0)]),(10,[(2,3,0),(2,0,0)]),(10,[(2,2,0),(0,5,4),(1,6,0)]),(7,[(1,2,1),(2,4,0),(2,3,0),(2,5,0)]),(1,[(2,4,0),(2,3,0),(2,2,0)]),(10,[(2,3,0),(2,2,0),(2,4,0)]),(10,[(2,2,0),(2,4,0),(2,0,0)]),(7,[(1,2,1),(2,4,0),(2,3,0),(2,0,0)]),(1,[(2,4,0),(1,2,3)]),(1,[(1,2,0),(2,4,0)]),(7,[(1,2,1),(2,4,0),(2,5,0),(2,0,0)]),(1,[(2,4,0),(2,2,0),(2,0,0)]),(10,[(2,3,0),(2,2,0),(2,0,0)]),(1,[(2,3,0),(1,0,2)]),(7,[(1,2,1),(2,3,0),(2,5,0),(2,0,0)]),(1,[(2,3,0),(2,2,0),(2,0,0)]),(10,[(2,3,0),(2,4,0),(2,0,0)]),(1,[(1,2,3)]),(1,[(2,0,0),(1,2,3)]),(7,[(1,2,1),(2,5,0),(0,6,4),(1,7,1)]),(1,[(2,2,0),(1,2,3)]),(1,[(2,2,0),(1,0,2)]),(8,[(1,3,2),(2,5,0),(1,6,2)]),(7,[(1,2,1),(2,5,0),(0,6,3),(1,7,1)]),(10,[(2,3,0),(0,5,4)]),(7,[(1,2,1),(2,5,0),(0,6,0),(1,7,1)]),(7,[(1,2,1),(2,0,0),(1,6,4),(0,7,3)]),(2,[(1,3,1),(0,0,4)]),(2,[(1,2,3)]),(8,[(1,4,2),(0,4,1),(0,0,5)]),(8,[(1,4,2),(0,0,5),(0,5,1)]),(8,[(1,4,2),(0,0,5),(0,6,1)]),(8,[(1,4,2),(0,0,5),(2,3,0)]),(10,[(0,2,4),(0,1,2),(2,3,0)]),(10,[(0,2,4),(0,1,2),(2,5,0)]),(8,[(1,4,2),(0,0,5),(2,4,0)]),(10,[(0,2,4),(0,1,2),(2,6,0)]),(8,[(1,4,2),(0,0,5),(2,6,0)]),(10,[(0,2,4),(0,1,2),(2,0,0)]),(15,[(1,2,1),(2,3,0)]),(8,[(1,4,2),(0,5,1),(2,3,0)]),(8,[(1,4,2),(0,5,1),(2,4,0)]),(8,[(0,4,1),(1,5,2),(0,0,6)]),(10,[(0,2,4),(0,2,0),(0,1,6)]),(8,[(0,4,1),(2,3,0),(2,4,0)]),(8,[(0,4,1),(2,3,0),(2,5,0)]),(8,[(2,3,0),(2,2,0)]),(8,[(0,4,1),(2,3,0),(2,2,0)]),(8,[(0,4,1),(2,4,0),(2,2,0)]),(8,[(0,4,1),(2,5,0),(2,2,0)]),(2,[(2,2,0)]),(8,[(2,3,0)]),(1,[(0,4,3),(2,5,0),(0,6,3),(1,7,0)]),(7,[(0,4,3),(2,5,0),(0,6,3),(1,7,0)]),(7,[(0,4,3),(2,4,0),(0,6,3),(1,7,0)]),(7,[(0,4,3),(1,4,1),(2,6,0)]),(6,[(2,1,0),(0,4,0)]),(7,[(2,2,0)]),(10,[(0,1,2),(2,3,0),(2,4,0)]),(10,[(0,1,2),(2,3,0),(2,0,0)]),(10,[(0,1,2),(2,2,0),(0,6,4)]),(10,[(0,1,2),(2,2,0)]),(10,[(0,1,2),(2,2,0),(2,4,0)]),(10,[(0,1,2),(2,2,0),(2,0,0)]),(10,[(0,1,2),(2,4,0),(2,0,0)]),(7,[(2,2,0),(2,3,0)]),(7,[(2,2,0),(2,0,0)]),(16,[(1,4,2)]),(10,[(0,2,0),(0,1,5),(2,3,0)]),(10,[(0,2,0),(0,1,5),(2,4,0)]),(10,[(0,2,0),(0,1,5),(2,6,0)]),(7,[(0,4,0),(1,4,0),(2,5,0),(0,7,6)]),(15,[(2,3,0),(2,2,0)]),(15,[(2,2,0),(1,5,1)]),(15,[(2,2,0),(2,1,0)]),(1,[(1,2,0),(0,1,5),(2,4,0)]),(2,[(2,2,0),(2,3,0)]),(1,[(1,2,0),(0,1,5),(2,6,0)]),(14,[(2,1,0)]),(14,[(2,2,0)]),(15,[(2,3,0),(2,1,0)]),(16,[(2,3,0)]),(1,[(2,4,0),(0,5,3),(1,6,0)]),(7,[(2,2,0),(2,4,0),(0,6,3),(1,7,0)]),(8,[(2,3,0),(2,4,0)]),(8,[(2,3,0),(2,4,0),(2,2,0)]),(7,[(2,2,0),(2,4,0),(1,6,0),(0,5,7)]),(1,[(2,4,0),(1,5,0),(0,3,6)]),(7,[(2,2,0),(2,4,0),(1,6,0),(0,3,7)]),(1,[(2,4,0),(1,5,0),(0,1,6)]),(7,[(2,2,0),(2,4,0),(2,3,0),(2,1,0)]),(1,[(2,4,0),(2,3,0),(2,0,0)]),(7,[(2,2,0),(2,4,0),(2,3,0),(2,0,0)]),(7,[(2,2,0),(2,4,0),(2,1,0),(2,0,0)]),(7,[(2,2,0),(2,3,0),(2,1,0),(2,0,0)]),(1,[(2,0,0),(1,5,4),(0,6,3)]),(7,[(2,2,0),(2,0,0),(1,6,4),(0,7,3)]),(16,[(2,2,0)]),(7,[(2,4,0),(0,5,0),(2,3,0),(1,7,6)]),(7,[(2,4,0),(2,0,0),(1,6,4),(0,7,3)]),(8,[(2,4,0),(2,2,0)]),(2,[(2,3,0),(1,4,1)]),(2,[(2,3,0),(2,1,0)]),(7,[(2,4,0),(0,5,3),(2,0,0),(1,7,6)]),(7,[(2,4,0),(2,3,0),(2,1,0),(2,0,0)]),(7,[(2,1,0),(2,0,0),(1,6,4),(0,7,3)]),(1,[(2,0,0),(0,5,4),(1,6,2)]),(2,[(0,2,3),(1,4,1)]),(7,[(2,0,0),(1,5,2),(0,6,4),(1,7,1)]),(7,[(2,0,0),(1,5,4),(0,6,3),(2,7,0)]),(8,[(1,3,4),(1,3,2)]),(10,[(1,3,2),(0,2,3)]),(1,[(0,4,2)]),(10,[(1,3,2),(0,5,4)]),(7,[(1,2,4),(1,2,1),(0,5,3)]),(16,[(1,3,4)]),(10,[(1,3,2),(0,5,0)]),(8,[(1,3,4),(1,3,2),(0,5,1)]),(7,[(1,2,4),(1,2,1),(0,5,0)]),(7,[(1,2,4),(1,2,1)]),(10,[(1,3,2),(0,1,3)]),(10,[(1,3,2),(0,3,0)]),(7,[(1,2,4),(1,2,1),(0,6,0)]),(7,[(1,2,4),(1,2,1),(2,4,0)]),(10,[(1,3,2),(2,2,0)]),(10,[(1,3,2),(2,5,0)]),(7,[(1,2,4),(1,2,1),(2,5,0)]),(7,[(1,2,4),(1,2,1),(2,3,0)]),(10,[(1,3,2),(2,4,0)]),(7,[(1,2,4),(1,2,1),(2,6,0)]),(7,[(1,2,4),(1,2,1),(2,0,0)]),(10,[(1,3,2),(2,0,0)]),(8,[(1,3,4)]),(8,[(1,3,4),(0,4,1)]),(15,[(1,3,2)]),(8,[(1,3,4),(0,5,1)]),(8,[(2,4,0),(0,5,3)]),(8,[(2,3,0),(1,5,4)]),(7,[(1,2,4),(1,4,1)]),(8,[(1,3,4),(1,5,2)]),(10,[(1,3,2),(0,2,0)]),(1,[(2,0,0),(0,5,4)]),(1,[(2,4,0),(1,5,0)]),(1,[(0,4,0),(1,4,0)]),(7,[(1,2,4),(1,4,0),(0,5,0)]),(8,[(1,3,4),(2,5,0)]),(8,[(1,3,4),(2,2,0)]),(7,[(1,2,4),(0,5,3),(1,6,1)]),(7,[(1,2,4),(0,5,3),(2,4,0)]),(8,[(1,3,4),(2,4,0)]),(1,[(0,4,3),(2,4,0)]),(16,[(2,4,0)]),(7,[(1,2,4),(0,5,3),(2,6,0)]),(7,[(1,2,4),(0,5,3),(2,1,0)]),(7,[(1,2,4),(0,5,3),(2,0,0)]),(7,[(1,2,4),(1,5,1)]),(10,[(1,3,2),(0,1,5)]),(7,[(1,2,4),(1,5,1),(0,3,6)]),(7,[(1,2,4),(1,5,1),(2,4,0)]),(7,[(1,2,4),(1,5,1),(2,3,0)]),(16,[(2,0,0)]),(7,[(1,2,4),(1,5,1),(2,6,0)]),(7,[(1,2,4),(1,5,1),(2,0,0)]),(7,[(1,2,4),(0,5,0),(1,5,0)]),(7,[(1,2,4),(0,5,0),(1,6,1)]),(1,[(0,4,0),(2,4,0)]),(8,[(1,3,4),(0,5,1),(2,4,0)]),(7,[(1,2,4),(0,5,0),(2,4,0)]),(1,[(0,4,0),(2,3,0)]),(7,[(1,2,4),(0,5,0),(2,3,0)]),(10,[(0,2,0),(1,3,5)]),(1,[(0,4,0),(2,2,0)]),(8,[(1,3,4),(0,5,1),(2,2,0)]),(7,[(1,2,4),(0,5,0),(2,1,0)]),(7,[(1,2,4),(1,1,0),(0,4,6)]),(1,[(1,2,0),(0,4,5)]),(7,[(1,2,4),(1,1,0),(0,5,6)]),(10,[(1,3,2),(0,1,0)]),(7,[(1,2,4),(2,4,0),(1,6,2)]),(10,[(2,2,0),(0,5,3)]),(7,[(1,2,4),(2,4,0),(2,3,0)]),(7,[(1,2,4),(2,4,0),(2,1,0)]),(7,[(2,4,0),(2,1,0)]),(7,[(1,2,4),(2,4,0),(2,0,0)]),(7,[(1,2,4),(2,5,0),(1,6,2)]),(7,[(1,2,4),(2,5,0),(0,6,3)]),(7,[(1,2,4),(2,5,0),(1,6,1)]),(8,[(2,4,0),(1,5,3)]),(7,[(1,2,4),(2,5,0),(2,3,0)]),(7,[(1,2,4),(2,5,0),(2,1,0)]),(7,[(1,2,4),(2,5,0),(2,0,0)]),(7,[(1,2,4),(2,3,0),(2,1,0)]),(7,[(1,2,4),(2,3,0),(2,0,0)]),(7,[(1,2,4),(2,1,0),(2,0,0)]),(7,[(1,2,4),(2,0,0),(1,6,2)]),(10,[(1,3,0),(2,2,0)]),(7,[(1,2,1),(1,2,0),(2,4,0)]),(7,[(1,2,1),(1,2,0),(2,5,0)]),(7,[(1,2,1),(0,4,3),(1,2,6)]),(10,[(0,2,4),(1,3,5)]),(10,[(0,2,4)]),(8,[(1,3,2),(1,4,2)]),(1,[(0,4,3),(0,5,2)]),(7,[(1,2,1),(0,4,3),(0,6,5)]),(1,[(0,4,3),(1,4,2)]),(10,[(0,2,4),(0,2,3)]),(1,[(0,4,3),(0,4,2)]),(8,[(1,3,2),(0,4,1)]),(7,[(1,2,1),(0,4,3)]),(10,[(0,2,4),(0,1,3)]),(8,[(1,3,2),(0,0,5)]),(1,[(1,4,2),(0,4,2)]),(1,[(1,4,2),(1,4,0)]),(1,[(1,4,0)]),(1,[(0,3,2)]),(1,[(0,3,0)]),(1,[(0,2,0)]),(1,[(1,4,2),(0,2,0)]),(10,[(0,3,0)]),(7,[(1,2,1),(1,4,1),(0,5,0)]),(1,[(1,2,0)]),(10,[(0,2,3),(1,5,4)]),(10,[(0,2,3),(0,1,3)]),(1,[(0,4,2),(1,5,0)]),(1,[(0,4,2),(2,5,0)]),(1,[(0,4,2),(2,4,0)]),(10,[(0,2,3),(2,4,0)]),(1,[(0,4,2),(2,3,0)]),(1,[(0,4,2),(2,0,0)]),(7,[(1,2,1),(0,4,0),(1,2,6)]),(1,[(0,4,0)]),(7,[(1,2,1),(0,4,0)]),(10,[(0,2,0),(0,1,3)]),(1,[(1,4,0),(0,2,5)]),(8,[(1,3,2),(1,4,5)]),(7,[(1,2,1),(0,3,5)]),(10,[(0,4,3),(0,1,3)]),(1,[(0,3,2),(1,4,5)]),(7,[(1,2,1),(0,3,5),(1,4,6)]),(10,[(0,4,3),(1,2,5)]),(1,[(0,3,2),(2,4,0)]),(7,[(1,2,1),(0,3,5),(2,4,0)]),(10,[(0,4,3),(2,2,0)]),(1,[(0,3,2),(2,5,0)]),(7,[(1,2,1),(0,3,5),(2,6,0)]),(10,[(0,4,3),(2,5,0)]),(7,[(1,2,1),(0,3,5),(2,0,0)]),(1,[(0,3,2),(2,0,0)]),(7,[(1,2,1),(0,3,0)]),(10,[(0,4,0),(0,1,3)]),(7,[(1,2,1),(0,5,0)]),(10,[(0,1,3),(0,3,0)]),(8,[(1,3,2),(0,0,5),(0,5,1)]),(7,[(1,2,1),(2,3,0)]),(10,[(0,1,3),(2,4,0)]),(7,[(1,2,1),(2,0,0)]),(10,[(0,1,3),(2,0,0)]),(10,[(0,1,3),(1,2,5)]),(10,[(0,1,3),(0,4,5)]),(8,[(1,3,2),(0,0,5),(0,6,1)]),(10,[(0,1,3),(0,5,0)]),(7,[(1,2,1),(0,5,0),(1,4,6)]),(10,[(0,3,0),(1,2,5)]),(1,[(0,2,0),(2,4,0)]),(10,[(0,3,0),(2,2,0)]),(8,[(1,3,2),(0,5,1),(2,4,0)]),(1,[(0,2,0),(2,3,0)]),(7,[(1,2,1),(2,4,0),(1,6,2)]),(1,[(2,4,0),(0,5,2)]),(1,[(2,2,0),(1,5,4)]),(1,[(2,2,0),(0,5,3)]),(7,[(1,2,1),(2,5,0),(0,6,3)]),(7,[(1,2,1),(0,4,3),(0,6,0)]),(7,[(1,2,1),(0,4,3),(0,4,0)]),(7,[(1,2,1),(0,4,3),(2,6,0)]),(7,[(1,2,1),(0,4,3),(2,4,0)]),(7,[(1,2,1),(0,4,3),(2,5,0)]),(7,[(1,2,1),(0,4,3),(2,0,0)]),(7,[(1,2,1),(1,4,1),(0,3,5)]),(7,[(1,2,1),(1,4,1),(0,3,0)]),(10,[(0,2,0)]),(7,[(1,2,1),(0,4,5),(1,6,1)]),(10,[(0,2,3),(0,5,0)]),(1,[(0,4,2),(2,2,0)]),(7,[(1,2,1),(1,4,5),(0,3,6)]),(7,[(1,2,1),(1,4,5),(0,5,0)]),(8,[(1,3,2),(1,4,5),(0,6,1)]),(10,[(1,2,3),(2,3,0)]),(7,[(1,2,1),(0,4,0),(2,6,0)]),(10,[(0,2,0),(2,5,0)]),(10,[(2,2,0),(1,5,0)]),(7,[(1,2,1),(0,4,0),(2,4,0)]),(7,[(1,2,1),(0,4,0),(2,3,0)]),(7,[(1,2,1),(0,4,0),(2,5,0)]),(10,[(0,2,0),(2,3,0)]),(10,[(1,2,0),(2,2,0)]),(10,[(2,2,0),(0,5,0)]),(7,[(1,2,1),(1,4,0),(2,4,0)]),(7,[(1,2,1),(1,4,0),(2,5,0)]),(1,[(1,4,0),(2,2,0)]),(10,[(1,2,0),(2,3,0)]),(7,[(1,2,1),(0,3,5),(0,6,0)]),(7,[(1,2,1),(0,3,5),(0,5,0)]),(7,[(1,2,1),(0,3,5),(2,5,0)]),(1,[(0,3,2),(2,2,0)]),(10,[(0,4,3),(2,3,0)]),(10,[(0,4,0),(2,2,0)]),(7,[(1,2,1),(0,3,0),(2,4,0)]),(7,[(1,2,1),(0,3,0),(2,5,0)]),(1,[(0,3,0),(2,2,0)]),(10,[(0,4,0),(2,3,0)]),(10,[(0,3,0),(2,5,0)]),(1,[(0,2,0),(2,2,0)]),(8,[(1,3,2),(0,5,1),(2,5,0)]),(10,[(0,3,0),(2,3,0)]),(10,[(1,3,0),(2,3,0)]),(7,[(1,2,1),(2,4,0),(0,6,3)]),(7,[(1,2,1),(2,4,0),(0,6,0)]),(7,[(1,2,1),(2,4,0),(1,6,0)]),(10,[(2,3,0),(0,5,0)]),(1,[(2,2,0),(1,5,0)]),(7,[(1,2,1),(2,5,0),(1,6,0)]),(10,[(2,3,0),(1,5,0)]),(1,[(0,4,0),(2,5,0)]),(7,[(1,2,0),(0,4,5),(2,6,0)]),(7,[(1,2,0),(0,4,5),(2,4,0)]),(1,[(2,4,0),(0,5,0)]),(7,[(1,2,0),(2,4,0),(0,6,5)]),(7,[(1,2,0),(2,4,0),(2,1,0)]),(7,[(0,4,3),(1,2,5),(2,4,0)]),(7,[(0,4,3),(1,2,5),(2,6,0)]),(7,[(0,4,3),(1,2,5),(2,1,0)]),(7,[(0,4,3),(1,2,5),(2,0,0)]),(8,[(1,4,2),(0,4,1)]),(8,[(1,4,2),(0,5,1)]),(8,[(1,4,2),(2,3,0)]),(7,[(0,4,3),(1,5,1),(2,2,0)]),(8,[(1,4,2),(2,4,0)]),(7,[(0,4,3),(1,5,1),(2,4,0)]),(8,[(1,4,2),(2,5,0)]),(7,[(0,4,3),(1,5,1),(2,6,0)]),(7,[(0,4,3),(1,5,1),(2,0,0)]),(8,[(0,4,1),(2,3,0)]),(8,[(0,4,1),(2,2,0)]),(1,[(0,4,3),(0,5,0)]),(7,[(0,4,3),(0,5,0),(1,2,6)]),(7,[(0,4,3),(0,5,0),(1,6,1)]),(7,[(0,4,3),(0,5,0),(2,2,0)]),(7,[(0,4,3),(0,5,0),(2,4,0)]),(7,[(0,4,3),(0,5,0),(2,1,0)]),(10,[(0,2,4),(0,1,2)]),(8,[(1,4,2),(0,0,5)]),(7,[(0,4,3),(1,4,1)]),(7,[(0,4,3),(1,4,1),(0,6,0)]),(16,[(0,4,0)]),(7,[(0,4,3),(1,4,1),(2,2,0)]),(7,[(0,4,3),(1,4,1),(2,5,0)]),(15,[(1,2,1),(2,5,0)]),(7,[(0,4,3),(1,4,1),(2,0,0)]),(8,[(0,4,1),(1,3,5)]),(8,[(0,4,1),(1,5,2)]),(7,[(0,4,3),(0,4,0),(1,6,1)]),(1,[(0,4,3),(0,4,0)]),(7,[(0,4,3),(0,4,0),(2,2,0)]),(8,[(0,4,1),(2,4,0)]),(7,[(0,4,3),(0,4,0),(2,5,0)]),(7,[(0,4,3),(0,4,0),(2,6,0)]),(8,[(0,4,1),(2,5,0)]),(7,[(0,4,3),(0,4,0),(2,1,0)]),(7,[(0,4,3),(2,2,0),(2,5,0)]),(7,[(0,4,3),(2,2,0),(2,4,0)]),(7,[(2,2,0),(2,4,0)]),(7,[(0,4,3),(2,2,0),(2,1,0)]),(7,[(2,2,0),(2,1,0)]),(7,[(0,4,3),(2,2,0),(2,0,0)]),(7,[(0,4,3),(2,5,0),(0,6,3)]),(7,[(0,4,3),(2,5,0),(1,6,2)]),(8,[(2,4,0),(1,5,2)]),(7,[(0,4,3),(2,5,0),(1,6,1)]),(7,[(0,4,3),(2,5,0),(2,1,0)]),(7,[(0,4,3),(2,5,0),(2,0,0)]),(1,[(0,4,3),(2,5,0),(2,0,0)]),(7,[(0,4,3),(2,4,0),(0,6,3)]),(7,[(0,4,3),(2,4,0),(1,6,1)]),(7,[(0,4,3),(2,4,0),(0,6,0)]),(7,[(0,4,3),(2,4,0),(2,1,0)]),(7,[(0,4,3),(2,4,0),(2,0,0)]),(1,[(0,4,3),(2,2,0),(2,0,0)]),(7,[(0,4,3),(2,1,0),(2,0,0)]),(7,[(1,4,1),(1,2,5)]),(2,[(1,3,1),(2,2,0)]),(7,[(1,4,1),(1,4,0),(2,2,0)]),(2,[(1,3,1),(2,4,0)]),(7,[(1,4,1),(1,4,0),(2,5,0)]),(7,[(1,4,1),(0,3,5)]),(7,[(1,4,1),(0,3,5),(1,2,6)]),(7,[(1,4,1),(0,3,5),(2,2,0)]),(7,[(1,4,1),(0,3,5),(2,4,0)]),(7,[(1,4,1),(0,3,5),(2,6,0)]),(7,[(1,4,1),(0,3,5),(2,0,0)]),(10,[(0,4,0),(0,1,2)]),(7,[(1,4,1),(0,4,0)]),(7,[(1,4,1),(2,2,0)]),(10,[(0,1,2),(2,4,0)]),(7,[(1,4,1),(2,3,0)]),(7,[(1,4,1),(2,5,0)]),(10,[(0,1,2),(2,0,0)]),(7,[(1,4,1),(2,0,0)]),(10,[(0,1,2),(1,3,5)]),(10,[(0,1,2),(0,4,5)]),(7,[(1,4,1),(0,5,0)]),(7,[(1,4,1),(2,4,0)]),(7,[(1,4,1),(0,5,0),(1,2,6)]),(7,[(1,4,1),(0,5,0),(2,2,0)]),(7,[(1,4,1),(0,5,0),(2,4,0)]),(7,[(1,4,1),(0,5,0),(2,3,0)]),(7,[(1,4,1),(2,2,0),(2,4,0)]),(7,[(1,4,1),(2,2,0),(2,3,0)]),(7,[(1,4,1),(2,2,0),(2,5,0)]),(7,[(1,4,1),(2,2,0),(2,0,0)]),(7,[(1,4,1),(2,4,0),(0,6,3)]),(7,[(1,4,1),(2,4,0),(2,3,0)]),(7,[(1,4,1),(2,4,0),(2,0,0)]),(7,[(1,4,1),(2,3,0),(2,5,0)]),(7,[(1,4,1),(2,3,0),(2,0,0)]),(7,[(1,4,1),(2,5,0),(1,6,2)]),(7,[(1,4,1),(2,5,0),(0,6,3)]),(7,[(1,4,1),(2,5,0),(2,0,0)]),(7,[(0,4,0),(1,2,5),(0,6,3)]),(7,[(0,4,0),(1,2,5),(2,4,0)]),(7,[(0,4,0),(1,2,5),(2,6,0)]),(7,[(0,4,0),(1,2,5),(2,3,0)]),(7,[(0,4,0),(1,2,5),(2,1,0)]),(1,[(0,4,0),(2,0,0)]),(7,[(0,4,0),(1,2,5),(2,0,0)]),(7,[(0,4,0),(1,5,1)]),(7,[(0,4,0),(1,5,1),(0,3,6)]),(7,[(0,4,0),(1,5,1),(2,2,0)]),(7,[(0,4,0),(1,5,1),(2,4,0)]),(7,[(0,4,0),(1,5,1),(2,3,0)]),(7,[(0,4,0),(1,5,1),(2,6,0)]),(7,[(0,4,0),(1,4,0),(2,2,0)]),(7,[(0,4,0),(1,4,0),(2,5,0)]),(7,[(0,4,0),(1,4,0),(2,4,0)]),(7,[(0,4,0),(2,2,0),(2,5,0)]),(7,[(0,4,0),(2,2,0),(2,4,0)]),(7,[(0,4,0),(2,2,0),(2,3,0)]),(7,[(0,4,0),(2,2,0),(2,1,0)]),(7,[(0,4,0),(2,2,0),(2,0,0)]),(7,[(0,4,0),(2,5,0),(0,6,3)]),(7,[(0,4,0),(2,5,0),(2,4,0)]),(7,[(0,4,0),(2,5,0),(2,3,0)]),(7,[(0,4,0),(2,5,0),(2,1,0)]),(7,[(0,4,0),(2,4,0),(0,6,3)]),(7,[(0,4,0),(2,4,0),(0,6,0)]),(7,[(0,4,0),(2,4,0),(2,3,0)]),(7,[(0,4,0),(2,4,0),(2,1,0)]),(7,[(0,4,0),(2,4,0),(2,0,0)]),(7,[(0,4,0),(2,3,0),(2,1,0)]),(1,[(1,4,0),(2,4,0)]),(7,[(1,4,0),(2,2,0),(2,4,0)]),(2,[(2,2,0),(2,1,0)]),(7,[(1,4,0),(2,2,0),(2,1,0)]),(7,[(1,4,0),(2,4,0),(1,6,1)]),(7,[(1,4,0),(2,4,0),(2,1,0)]),(1,[(0,3,0),(2,4,0)]),(7,[(0,3,0),(2,2,0),(2,4,0)]),(7,[(0,3,0),(2,2,0),(2,1,0)]),(1,[(0,3,0),(2,4,0),(0,6,3)]),(7,[(0,3,0),(2,4,0),(0,6,3)]),(7,[(0,3,0),(2,4,0),(0,6,5)]),(7,[(0,3,0),(2,4,0),(2,1,0)]),(7,[(1,1,0),(0,4,5),(1,2,6)]),(7,[(1,1,0),(0,4,5),(2,2,0)]),(7,[(1,1,0),(0,4,5),(2,6,0)]),(7,[(1,1,0),(0,4,5),(2,4,0)]),(10,[(0,1,0),(2,3,0)]),(7,[(1,1,0),(2,2,0)]),(7,[(1,1,0),(2,4,0)]),(7,[(1,1,0),(2,2,0),(2,4,0)]),(7,[(1,1,0),(2,4,0),(0,6,5)]),(7,[(2,2,0),(2,4,0),(0,6,3)]),(7,[(2,2,0),(2,4,0),(1,6,1)]),(7,[(2,2,0),(2,4,0),(0,6,0)]),(7,[(2,2,0),(2,4,0),(2,3,0)]),(7,[(2,2,0),(2,4,0),(2,1,0)]),(7,[(2,2,0),(2,4,0),(2,0,0)]),(7,[(2,2,0),(2,4,0),(1,6,0)]),(7,[(2,2,0),(2,3,0),(2,1,0)]),(7,[(2,2,0),(2,3,0),(2,0,0)]),(7,[(2,2,0),(2,1,0),(2,0,0)]),(1,[(2,0,0),(1,5,4)]),(7,[(2,2,0),(2,0,0),(1,6,4)]),(7,[(2,2,0),(2,0,0),(1,6,1)]),(1,[(2,0,0),(1,5,2)]),(7,[(2,4,0),(1,5,2),(0,6,3)]),(7,[(2,4,0),(1,5,2),(2,3,0)]),(7,[(2,4,0),(1,5,2),(2,1,0)]),(7,[(2,4,0),(1,5,2),(2,0,0)]),(7,[(2,4,0),(0,5,3),(1,6,0)]),(7,[(2,4,0),(0,5,3),(1,6,2)]),(7,[(2,4,0),(0,5,3),(1,6,1)]),(7,[(2,4,0),(0,5,3),(2,1,0)]),(1,[(2,4,0),(0,5,3),(2,2,0)]),(7,[(2,4,0),(0,5,3),(2,0,0)]),(1,[(2,4,0),(0,5,3),(2,0,0)]),(7,[(2,4,0),(1,5,1),(0,3,6)]),(7,[(2,4,0),(1,5,1),(2,3,0)]),(7,[(2,4,0),(1,5,1),(2,0,0)]),(7,[(2,4,0),(0,5,0),(1,5,0)]),(7,[(2,4,0),(0,5,0),(1,6,2)]),(7,[(2,4,0),(0,5,0),(1,6,1)]),(7,[(2,4,0),(0,5,0),(2,3,0)]),(7,[(2,4,0),(0,5,0),(2,1,0)]),(7,[(2,4,0),(1,5,0),(0,3,6)]),(7,[(2,4,0),(1,5,0)]),(7,[(2,4,0),(2,3,0),(2,1,0)]),(7,[(2,4,0),(2,3,0),(2,0,0)]),(7,[(2,4,0),(2,1,0),(2,0,0)]),(7,[(2,4,0),(2,0,0),(1,6,4)]),(7,[(2,4,0),(1,5,2),(0,6,0)]),(7,[(2,4,0),(0,5,3),(1,5,1)]),(7,[(2,4,0),(0,5,3),(0,5,0)]),(7,[(2,4,0),(1,5,1),(1,5,0)]),(7,[(2,4,0),(1,5,1),(0,6,0)]),(7,[(2,4,0),(0,5,0),(1,6,3)]),(7,[(2,4,0),(0,5,0),(2,0,0)]),(7,[(2,4,0),(1,5,0),(2,1,0)]),(7,[(2,4,0),(2,0,0),(1,6,2)]),(7,[(2,4,0),(2,0,0),(1,6,1)]),(7,[(2,4,0),(2,0,0),(1,6,5)]),(7,[(2,3,0),(2,1,0),(2,0,0)]),(2,[(0,2,3)]),(7,[(2,0,0),(1,5,2),(0,6,4)]),(7,[(2,0,0),(1,5,4),(0,6,3)]),(7,[(1,2,4),(0,4,3)]),(7,[(1,2,4)]),(7,[(1,2,4),(0,4,0)]),(7,[(1,2,4),(1,4,0)]),(7,[(1,2,4),(0,5,3)]),(7,[(1,2,4),(0,5,0)]),(7,[(1,2,4),(1,5,0)]),(7,[(1,2,4),(0,3,0)]),(7,[(1,2,4),(1,1,0)]),(7,[(1,2,4),(2,4,0)]),(7,[(1,2,4),(2,5,0)]),(7,[(1,2,4),(2,3,0)]),(7,[(1,2,4),(2,1,0)]),(7,[(1,2,4),(2,0,0)]),(8,[(1,3,2)]),(10,[(0,4,3)]),(10,[(2,4,0)]),(10,[(2,0,0)]),(7,[(1,2,0),(0,4,5)]),(7,[(1,2,0),(2,4,0)]),(7,[(0,4,3),(1,2,5)]),(7,[(0,4,3),(1,5,1)]),(8,[(1,4,2)]),(8,[(0,4,1)]),(7,[(0,4,3),(0,5,0)]),(7,[(0,4,3),(0,4,0)]),(7,[(0,4,3),(2,2,0)]),(7,[(0,4,3),(2,5,0)]),(7,[(0,4,3),(2,4,0)]),(8,[(2,2,0)]),(7,[(0,4,3),(2,1,0)]),(7,[(0,4,3),(2,0,0)]),(7,[(1,4,1),(0,3,0)]),(7,[(0,4,0),(1,2,5)]),(7,[(0,4,0),(1,4,0)]),(7,[(0,4,0),(2,2,0)]),(7,[(0,4,0),(2,5,0)]),(7,[(0,4,0),(2,4,0)]),(7,[(0,4,0),(2,3,0)]),(7,[(0,4,0),(2,1,0)]),(7,[(0,4,0),(2,0,0)]),(7,[(1,4,0),(2,2,0)]),(7,[(1,4,0),(2,4,0)]),(7,[(2,4,0),(0,5,0)]),(7,[(0,3,0),(2,2,0)]),(7,[(0,3,0),(2,4,0)]),(7,[(0,3,0),(2,1,0)]),(7,[(1,1,0),(0,4,5)]),(7,[(2,4,0),(1,5,2)]),(7,[(2,4,0),(0,5,3)]),(7,[(2,4,0),(1,5,1)]),(7,[(2,3,0),(2,1,0)]),(7,[(2,3,0),(2,0,0)]),(7,[(2,1,0),(2,0,0)]),(7,[(2,0,0),(1,5,2)]),(7,[(2,0,0),(1,5,4)]),(7,[(1,2,0)]),(7,[(0,4,0)]),(7,[(1,4,0)]),(7,[(2,0,0)])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[[]],[4,12,28,29,32,34,36,40,42,43,44,47,56,57,58,60,61,62,63],[0,1,2,5,6,8,10,11,13,14,15,20,21,24,25,26,30,31,33,35,37,38,39,41,45,46,48,49,50,52,54])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,4096,268435456,536870912,4294967296,17179869184,68719476736,1099511627776,4398046511104,8796093022208,17592186044416,140737488355328,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def s31_QM : List Nat := [1,2,4,32,64,256,1024,2048,8192,16384,32768,1048576,2097152,16777216,33554432,67108864,1073741824,2147483648,8589934592,34359738368,137438953472,274877906944,549755813888,2199023255552,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,4503599627370496,18014398509481984]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 943 2147483647 19 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,562949953421311]) s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[10,0,88,5,125,100,41,136,126,116,170,98,124,90,123,87],[398,6,121,122,115,215,84,167,119,1,177,101,139,81,162,96],[199,2,200,176,329,99,499,376,160,480,95,240,83,155,180,548],[578,114,399,319,429,3,303,432,286,349,375,138,165,558,159,448],[445,225,628,37,482,4,420,422,549,8,205,93,897,348,699,147],[201,232,55,644,294,173,183,321,51,158,405,306,71,130,561,563],[719,193,424,568,60,450,530,94,905,204,208,261,535,725,149,931],[188,53,56,209,229,289,394,421,427,674,933,78,283,461,753,932],[142,146,161,163,504,508,132,140,252,277,409,564,926,33,59,145],[276,460,464,884,86,118,186,472,582,583,700,943,944,18,152,300],[414,487,598,603,643,38,164,228,479,562,326,527,601,759,900,103],[109,181,345,415,473,476,494,503,513,552,685,750,899,945,1034,112],[131,137,157,202,428,519,683,826,896,949,951,953,956,975,987,153],[214,275,518,543,637,638,642,887,892,893,903,920,9,946,947,948],[950,952,23,958,25,965,967,986,988,989,999,1000,1024,106,148,1061],[449,497,547,556,566,687,809,834,866,902,910,911,928,954,955,957],[959,962,964,969,973,976,979,982,983,996,998,1001,1004,1011,1019,1023],[1027,1035,1039,1042,206,216,273,274,311,458,463,648,721,863,963,966],[970,971,977,991,992,994,1002,1003,1006,1009,1026,1030,1037,1041,1060,191],[1102,1180,1181,372,459,467,493,579,783,833,888,909,916,942,960,961],[968,972,980,981,984,990,993,995,1005,1007,1012,1013,1014,1015,1016,1029],[1031,1038,175,1097,1100,1103,1122,1322,270,312,383,413,498,698,755,832],[894,895,974,36,978,58,985,997,1010,1025,1032,1033,1040,1046,1050,1052],[1056,1059,1062,1063,1065,1080,1088,1095,1096,1098,1099,1104,1125,1127,1144,1148],[1149,1156,1173,1175,1176,1178,1182,227,1258,1263,1276,1298,1305,1318,1334,1335],[1476,1512,302,1621,1624,335,1656,350,387,516,596,609,742,752,904,912],[925,940,11,1017,1018,1020,1021,1036,1043,1049,1053,1055,1064,1068,1070,179],[1077,1078,1079,1089,1101,1105,1106,1109,1114,1116,1121,1126,1129,1138,1140,1146],[1151,1153,1179,1186,1188,1197,1210,1213,1228,1254,1260,1265,1267,1280,1299,1307],[1308,1316,1317,1319,1321,1339,271,1373,1428,1477,280,1483,1486,1487,1517,1531],[1536,1553,1555,301,1572,1573,1574,1575,1581,1590,1599,1604,1610,1613,1648,1650],[1653,1654,1692,360,385,1730,1737,1739,443,469,490,560,654,839,918,919],[1008,1022,105,143,1044,1045,1048,1051]]
def s31_d_4 : List (List Nat) := decSt W_tab 473 [0x1857ea0150,0x115a0b06c,0x177d2272ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelNA s31_T 4 s31_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelNA_nil s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 3 = s31_d_4.length := by decide +kernel
def s31_d_5 : List (List Nat) := decSt W_tab 473 [0x177cd75822,0x1a765dbdcc,0x55d15a5ab8,0x20186e7d03d,0x18bd61a9c1,0x178e3afc6f,0x2b85cafb4185,0x178e3afc50,0x1c42e68cd7,0x177b4b8ab9,0x177b25fd61,0x2b62ce33c499,0x179aafb4c2,0x51e0239d22,0x175580b733,0x519af49f93,0x8be06871cc,0x20108c0f29e,0x177b8f9dd7,0x177b25e59a,0x1818d67a71,0x177b4b5adc,0x177b4bd83f,0x178e26967c,0x178e26967f,0x178e2694a3,0x178e2694a6,0xcd6bf815bf3,0x178e1cbe12,0x177b308341,0x74b71d2a3a,0x74b71d30d7,0x178e1cc39d,0x177b3088cc,0x74b71d2fc5,0x178e2686b3,0x177b4b921d,0x178e269755,0x178e269726,0x1b01221857,0x51e2d19b51,0x1a3e7390dd,0x177b4b57d5,0x18e9117619,0x18e91161d5,0x18e922737e,0x2f5b332fa4e,0x1c4f840969,0x1a7cc10851,0x177b4b57d6,0x177b4b5b22,0x177b25ceb9,0x179aafa9ac,0x51e023920c,0x177b4be181,0x1b07965ffe,0x179ac77917,0x51e03b6177,0x8be04d2244,0x17620d2210,0x51a7810a70,0x8becf4dca9,0xd054a76f6f3,0x115872113672,0xbbac2ac1d,0x177ef624cc,0x177b4d6930,0x58b37cdbb8,0x177f00629f,0x1e6145ed23,0x949c3c6fe42,0x1b01221863,0x179e8349e7,0xd2860796cf7,0x1e743227fe,0x1b0122186a,0x51e02a9d5c,0x178e283b7d,0x20b87e8a3a,0x20becd4883,0x17d40083ae,0x177bb21bb5,0x177bcd1550,0x1858911867,0x529e0500c7,0x177bb1c51a,0x177bb2427d,0x177b8f9dd1,0x177b8faab4,0x177b25d6d2,0x1818d66ba9,0x525e4a5409,0x177b2cb03f,0x1818dd4516,0x175554c884,0x519ac8b0e4,0x174f60bb223,0x200e9485098,0x1c5e54b9ff,0x9595c7b80be]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelNA s31_T 5 s31_d_5 := levelStepA_fast (nl := 3) (nx := s31_x_4) (decHints s31_P 6 [0x47d837d8837d]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 100 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := decSt W_tab 473 [0x2b62ce33b3fa,0x2b62ce33b3fc,0x2b62ce3408eb,0x2b62ce33f671,0x2b62ce74716f,0x2b628912445b,0x2b9cce862cb4,0x974721ae8f4c,0x2b634c5a91a1,0x2b65b6898805,0x9ca6683c8cfa,0x2b4c0a0de002,0x2b4b39e758ee,0x6d369839713f,0x2b4b4684db0b,0x6d36a4d6f35c,0x6bb60da75f68,0x6bd8f777bed3,0x2b4fe1f8bf14,0x2b4fe1ff92f9,0x9816b2f1a12de,0x2b62ce3394e2,0x3747322c6b08b,0x32f14a3df0a6,0x3732cf19428f7,0x3732d2fa78e36,0x372f28b967f8f,0x372f28b70f5f8,0x372f2aafaad59,0x2b65a9e1cdf6,0x3041b0500abc,0x3041b1d8a1ff,0x177cd7581d,0x3041b0315148,0x30419d3adc52,0x2b629bbda35c,0x2c6ee0cb009e,0x2b62ce33e22b,0x2b62ce33e21e,0x6bd8f8073512,0x2b4b858776d9,0x2b4b858776aa,0x2b4b3a6c7327,0x6c41db715544,0x2db59dea9213,0x2c6ebc8878a3,0x2c6ee0cacebe,0x2c6ee0cb131b,0x2c6ee0cab894,0x2c6e9520a121,0x2ba875c9be6a,0x286957aabe656,0x2b4e2870b71e,0x7120dc5f3350,0x3107f5566fcc,0x2c05d7ad8b1b,0x2b85a5934026,0x2b64eccd0ac0,0x2b62ce339a29,0x2b628904a222,0x2b9cce788a7b,0x974721a0ed13,0x2b634c5a8a40,0x2c05d7ad8b1d,0x2b85a5934028,0x2b62ce3415da,0x2c06364ab155,0x2f29fc86abb3,0x2c05d7ad8ec8,0x2c05d788017c,0x2c05f711b8dd,0x1c483a3cd0b45,0x2b85a59343d3,0x2b85a5229c17,0x2b864f70ad78,0xd7a711388c98,0x2b85a52cdf59,0x2b85a52d5734,0x2b62ce33fbfc,0x2b875ed3974d,0x2b62d0370df9,0x324e215fcc58,0x2b62ce339512,0x2b62ce35aa7d,0x2b64ed3374f1,0x2b69bac7fc4e,0x2b64eccd0ab8,0x2b64eccd0e6d,0x2b64eca78121,0x2b62ce3395a7,0x2f8757d7808a,0x9b31aaffe322,0x2b62d21f3b98,0x2b69cdb43729,0x2e06a14321bd,0x2b62ce3394a5,0x2b62ce33d182,0x2b62ce339a23,0x2b62ce44af7e,0x2b9cce566ac3,0x9747217ecd5b,0x2b6295800487,0x2b9cdaf3ece0,0x97472e1c4f78,0x2b1ca88ea2ec,0x96c6fbb70584,0x102714edf51f5,0x2b62ce3394bd,0x97472174ef9c,0x2b85a52cd64b,0xd7a653ff0efa,0x2b4b4cc27ef5,0x2b4b858e02b9,0x2b4b867620f4,0x6bd9041fea4f,0x2b4b4db175f0,0x6bdab0ffc552,0x2b634c5ad9b0,0x2f35a4488768,0x2c4bc602123c,0x2b69d4473c46,0x2b634c5a77c8,0x2b634c614bad,0x2b6288d84123,0x2c85e41bcad2,0x983037442d6a,0x2b4e0f35bdfa,0x2b4e0f3c91df,0x70f23e68dfcc,0x30f0740e4b0e,0x2b4b858e02ff,0x2b4b88b03d2b,0x2b528b59f79f,0x3b3af0cda6af5,0x2b4b86873836,0x2b513694e27a,0x2b4b5977e987,0x6c41fa7ccba4,0x6bb62099f60c,0x6bcd6f9f5da1,0x19269d523bf8c9,0x2b4b858e5952,0x6c41e82a26e9,0x6bd8f777be7f,0x30f073ef9722,0x2b4d4564c8bf,0x6f7d4eb643ac,0x2b529e1d40bb,0x2b4d456f0a44,0x2b4b39e759bc,0x6f7d4ec08531,0x2b52aababd4d,0x2b654b4ee172,0x9be048e5aa09,0x2c6ebafc7b35,0x2c6ebb1b30f7,0x2c6ebafc779d,0x2c6ea8061e35,0x2b629bbdbe49,0x2864fa09fe635,0x2c6ebb62e1ad,0x2c6ebb1b311c,0x2c6ebb1b30ed,0x2c6ebaf23d6a,0x2c6ee0cab30f,0x2b62d4825323,0x2864fd9647b0f,0x2c6ebafc8472,0x2c6ebafc779a,0x2c6ea8060bbb,0x2b629bbdabcf,0x2864fa09fd3bb,0x2c6ebafc779b,0x2c6ea80653ca,0x2b3f925f9149,0x2862c9741b935,0x96e9e5887e29,0x2b62ce33acc4,0x2b62ce3394bf,0x2b85a54b8f8f,0x2b85a548259e,0x2b85a52cd708,0x2b859236cded,0x2b629bbe0f54,0xd7a653fead0d,0x2db51fc3b46c,0x2db50cd40fa0,0x2b85a6b8d71c,0x2db51fc3b45f,0x2db50cd40f93,0x2b85a6b8d70f,0x2db5efcb825e,0x2db5001b43a7,0x4e1255686e4af,0x2db50039fd26,0x2db50039fcf7,0x2db500110974,0x4e1258f4b7989,0x2b62a3a29bdf,0x2b62a20c6203,0x96f87b991431,0x2b62ce33accb,0x3107cfa6edad,0x3107cf883439,0x3107bc91bf43,0x2b629bbda36a,0x2b62ce3394c6,0x2b62ce33b048,0x2b62ce33b221,0x2b62ce33949e,0x2b62ce33ac8e,0x2b6288d8535f,0x2b9cce4c3bb8,0x974721749e50,0x2b85a54b9083,0x2b85a5ae8fae,0x2b85a54b8f6e,0x2b85a522b3db,0x2b85cafb2980,0x2b62d4826ae7,0xd7a68cc308a0,0x2b6391e22911,0x2ca9008baf69,0x2b85a548257d,0x2b85a522b3d6,0x2b85c4ac6b37,0x2b62ce33ac9e,0xd7a686744a57,0x2b62cebf8878,0x301312564d54,0x2b62cf5927d5,0x2b630d6c8d14,0x2b62ce33aca3,0x177b4b5703,0x2b62ce33aca0,0x177b25e55c,0x2b62ce33ac94,0x179aaf9cbd,0x51e023851d,0x3437aed567f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelNA s31_T 6 s31_d_6_0 := levelStepA_fast (nl := 100) (nx := s31_x_5) (decHints s31_P 99 [0x136b184b111837d347d8d0d37d9a8881,0x11ab1ab11c00c8a7f5bd059dd1d31b4b,0xad010c81adf00c7bd99cb1118d00c6bd,0x99bd99510c12ad410c11310c118110c1,0xc87ddabd3ad18610c8883ad7b14b1b9,0x1cbd0d0b7ddcbd6dd18810c5dd010c81,0x2ad8bbdd0d4ad]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := decSt W_tab 473 [0x2b85a52d09ab,0x2b85a52cd695,0x5069ee2fd751bb,0x2b85923690f4,0x2b629bbdd25b,0xd7a653fe7014,0x2b85a52cd676,0x2b8592377f4d,0x2b3f928bf245,0xd7834acc8ffe,0x96e9e5b4674d,0x2b638b6dfcd6,0x4ffe20d383fea1,0x2b634c5a7245,0x2b634c5a8fd5,0x2c4bc4a27252,0x2c4bc4e34f35,0x177b8f9dca,0x2c4bc483b8e6,0x2c4bb18d5be0,0x2b629bbdba8c,0x2b4b858729c5,0x4ffe89b6bb056b,0x2b4b858729a6,0x3b3c62969dacc,0x3b3c62969f2bc,0x2b62cedadbb4,0x2b62ce3394dd,0x301331ba7b1a,0x2b62ce3394b2,0x2b62ce33b040,0x2b62ce3a8425,0x2b6288d85711,0x2b9cce4c3f6a,0x97472174a202,0x2b85a52cd9ce,0x2b85a52d5731,0x2b85a54be9ec,0x2b85a5487ffb,0x2b85a52d3092,0x2b8592ddc3c2,0x2b629c650529,0xd7a654a5a2e2,0x2b62ce33e7b8,0x2b85a54b8f82,0x2b85a54baec5,0x2b85a522b78d,0x2b85cafb2d32,0x2b62d4826e99,0xd7a68cc30c52,0x2b85a5482591,0x2b85a54844d4,0x2b85a522b788,0x2b85c4ac6ee9,0x2b62ce33b050,0xd7a686744e09,0x2b85a67ece1d,0x2b85a74164c6,0x2b85a52cf585,0x2b629bbdbf23,0x2b85a52d2ecc,0x2b85a52cd61c,0x178e2685db,0x2b859236b608,0x2b629bbdf86a,0x2b85a52d2e93,0x2b859236b5e8,0x2b629bbdf74f,0xd7a653fe9508,0x2b85a52d5740,0x178e2685de,0x2b85927078b3,0x2b629bf7ba1a,0xd7a6543857d3,0x2b3f9292c627,0xd7834ad363e0,0x2b629bc065f2,0x96e9e5bb3b2f,0x2f35a4044094,0x2b85a6ab2f4b,0x2b62ce3394b7,0x2b62ce33b219,0x2b62ce3a85fe,0x2b6288d858ea,0x2b9cce4c4143,0x97472174a3db,0x2b6468576eb6,0x21a6b1aefba68,0x21a6b3a7971c9,0x21a6b2df0b8df,0x2b85a54dc68d,0x2b85a62621be,0x21ac9078dbf73,0x21a6b2df06d3c,0x21a6b2e04e8d1,0x21a6b1b18ae00,0x2b85a6261fe5,0x21a6b2df06d37,0x21a6b2e017ee0,0x2b85a52cd6cd,0x2b875eb4dddc,0x2b64683c1f43,0x21ac907836b81,0x21ac856e69c18,0x21a6b080393de,0x2b62ce35c9e6,0x2b62ce349cbb,0x2b6c0bb1db1c,0x301331bab9dd,0x2c119e8f8c85,0x2b62ce33d35b,0x2b62ce3394e9,0x2b62894c4d5c,0x2b9ccec035b5,0x974721e8984d,0x2b62ce350b97,0x2b638b6e3437,0x2b62ce33e7ae,0x2b62ce33951a,0x2b628971dab7,0x2b9ccee5c310,0x9747220e25a8,0x2b62ce33cbf7,0x2b62893ea598,0x2b9cceb28df1,0x2b85a52d110f,0x2b85a54d5435,0x2b85a54b9087,0x2b85a54bf322,0x2b85a522fbea,0x2b85cafb718f,0x2b62d482b2f6,0xd7a68cc350af,0x2ca900f2199a,0x7266701604d94,0x2b85a5ae8fa6,0x2b85a5ae935b,0x2b85a5229ca9,0x2b8681e69fc0,0x2b638b6de127,0xd7a743ae7ee0,0x2b85a86a7bc8,0x2b85a54b9049,0x3cbaf4b9638e,0x2e06b41e610a,0x2b85a54b8fb4,0x2b85a54b8f68,0x2b85a54b9020,0x2b85a54b8f7f,0x2b85a54b9c4b,0x2b85a522a513,0x2b85cafb1ab8,0xd7a68cc2f9d8,0x2b85a5297e80,0x2b85cb01f425,0x2b62d489358c,0xd7a68cc9d345,0x2b85a54b9021,0x2b85a524169b,0x2b85a5229d3c,0x2b6288d86f14,0xd7a641190ccd,0x2b85a54b8f80,0x2b85cafb62c7,0x2ba875c9ccf1,0xd7ec2e0a6aaa,0x2b85a944e1de,0x2b6a2c2bd3dc,0x9752c8f241f9,0x3013f5690f8b,0x957c3aefc1521,0x2b6a32a01bb9,0x2b6391e22909,0x2b6391e22cbe,0x2b6391bc9f72,0x2b62ce339552,0x2d065bdc8433,0x98b0af04e6cb,0x2b85a54825c3,0x2b85a6d42697,0x44bc7c91775c5,0x3041b04ca0cb,0x2ca9008baf61,0x2ca9008bb316,0x2ca9006625ca,0x2ca91fefdd2b,0x2b62ce339522,0x2f1fa263e1f63,0x7266700d459c4,0x72667205e1125,0x2b85a548325a,0x2b85c4ac5c6f,0xd7a686743b8f,0x2b85a5297e7b,0x2b85c4b335dc,0x2b62ce3a7743,0xd7a6867b14fc,0x2b85a5229cb0,0x2b857f512470,0xd7a641190390,0x2b85a71f414d,0x2b62ce3394d4,0x2b85c4aca47e,0x2b892b1ee68c,0x2b9cce4c384b,0x2b9cce4c3810,0xd7e0868cd5c9,0x2e1df03e4b7c,0x97472174ad18,0x11aa4384c39ada,0x3cd243b1235f,0x2b62ce3482e2,0x2b9cd0048624,0x9747232ce8bc,0x301312bcb785,0x9564318324e5e,0x2b62cebf8870,0x2b62cebf8c25,0x2b9dd0e1c982,0x9748240a2c1a,0x2b62ce366168,0x301370f3738e,0x3ce992ac4d21,0x301312564d4c,0x301312565101,0x30131230c3b5,0x301331ba7b16,0x2b62ce33960a,0x940f5059be696,0x3950e2eb5bb2,0x44a8197e4ee31,0x2b62cf5927cd,0x2b62cf592b82,0x2b9eecb93c57,0x97493fe19eef,0x2b6c37d90f1b,0x9564317cbe425,0x9564317a65a8e,0x95643373011ef,0x2e06a1655975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelNA s31_T 6 s31_d_6_1 := levelStepA_fast (nl := 100) (nx := s31_x_5) (decHints s31_P 152 [0x6bdb10c7b8bd86dda10c3b87bd9bd61f,0xd89ddd0d71fdbd0d57dc10cd0d3a10c,0xbdd10cdbd4bdadd15bd8b887bd0b71fd,0x20cbddf10c887fda7f8addd0dcbd5ba,0xa7f0bebd8889fd889fd856d0b7fd8fd0,0x20c199c3f88b3f1833885ad885ad320c,0xa20c8edd00eddd0d0bfb99c00c57d887,0x88888888d20c3c20c9ad1db3fb20cb1f,0xd12d6fb6930c38b1d1388888a2d169a8,0x38930c99d30c1d1d0ed9afdd12d12dfd,0xc1f9a3d7d13]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_2 : List (List Nat) := decSt W_tab 473 [0x18e911760f,0x307bf5e2c0ed,0x3d0c89250bc4,0x44a81d5f85370,0x2b630d6c8d0c,0x2b630d6c90c1,0x2b630d470375,0x2b62ce3394ea,0x2c119e8f4dbe,0x97bbf1b7b056,0x2b62ce3394e4,0x44a4731e744c9,0x44a4731c1bb32,0x44a47514b7293,0x2b62ce3a71ab,0x2b9cce4c2cf0,0x974721748f88,0x177b4b56fd,0x2e1df03e4b81,0x5e3680780bb84,0x177b4b63e0,0x2b62ce339dcc,0x179aaf8df5,0x2b62ce339dc7,0x51e0237655,0x2b62ce3a7745,0x177b2cb001,0x2b62ce3a7739,0x179ab66762,0x51e02a4fc2,0x2b62ce339554,0x2b62ce33957a,0x2b62ce339555,0x2b9cce4c4e32,0x97472174b0ca,0x2b6288d86692,0x2b6288d866b8,0x2b6288d86693,0x2b6288d865cd,0x17555455f6,0x2b6288d865c8,0x519ac83e56,0x2b62ce3394e0,0x2b6634cbb187,0x2b62ce3394e7,0x974721749a9e,0x2b9ccee2591f,0x2b9cce4c3857,0x2b9cce4c3984,0x31e55d59be3e,0x2b9cce4c385e,0xda072edcbffca,0x2b9cce4c3801,0x8be03c108f,0x2b67c22c857e,0x3064a6c55f6e,0x9747223a86e5,0xa06de869c435,0x9d7b046d470a5,0x2b6393db6858,0x307d6390dcef,0x2b85a52cd6c7,0x2e06b41e5073,0x2e06b4140d18,0x5781af029b068,0x2b8a7980c91b,0x2b8603c9fc4d,0x2b88a6bdc803,0x2b85a52cd6c8,0x2b85a52cda14,0x2b8603c9fc4e,0x2b85a52cd712,0x2b859237124a,0x2b629bbe53b1,0x2b85a67ece13,0x2b8802a9f725,0x2b650c31388c,0x2b896a325566,0x2b85a63df12b,0x2b85923685de,0xd7a653fe64fe,0x2b85a52d2908,0x2b859236b05d,0xd7a653fe8f7d,0x2b85a63df130,0x2b85a52d6073,0x2b85a6749040,0x2b893177def0,0x2b85924e5549,0xd7a654163469,0xd7834ab14076,0x2b85a52d2ae1,0x2b8592d37900,0x2b3f9f185d22,0xd7835758fadb,0x96e9f240d22a,0x2b85a52cd6ae,0xd7a653fe9156,0x2b859236b27b,0x2b859236b28e,0x2b859237e6c5,0x2b3f92f5c674,0xd7834b36642d,0x2b8592382949,0x3d23c50e710d,0x1129337e95f0e4,0x2b8592382b22,0x3d2f6c8c05ee,0x562d96ba162f,0x2b6494591921,0x3d3b14099ad9,0x2b85a52cd6af,0x2b85a72ce911,0xd7a65405704e,0xd7a653ffc7be,0xd7aa0621bed0,0xd7a656ac6e43,0xd7adfda76ab9,0x2b638b6de14d,0x2b638c152842,0x2c06baa55853,0x2b639248edcb,0x177bb21bb0,0x2b6391e5ed7e,0x2b6391c7340a,0x2b629c64ea2b,0x2d062a0dd90c,0x98b07d363ba4,0x2b638b6de16b,0xea2d8632f28e5,0x2c06b44c056f,0x2c05d813f55b,0x2b638b6de140,0x2b638b6dfcce,0x2b638b74d0b3,0x2b6288d857e9,0x2cfa6f03b1c8,0x98a4c22c1460,0x2b6391c6dd6f,0x2b6391c75ad2,0x2b62a2197bdd,0x2b4b4cc2796a,0x2b4b4cc27a08,0x2b62a2169b96,0x2b634c5a7247,0x2b62a2355812,0x2b62a235d575,0x2b67374cdbde,0x17b8a4d2ec30f1,0x2b62a216a7d6,0x2b4b4cc9c480,0x96f59ff22718,0x2b62a2171c01,0x96f5a0dbd855,0x2b4b4db1706b,0x96f5a0d9d303,0x2c05d7f1d1e2,0x2c4bc4ea230a,0x2b62a27d11db,0x2b62a20c6a1f,0x2b4c09fcce50,0x96f65d2530e8,0x2b62a213438c,0x2b4c0a03a7bd,0x96f65d2c0a55,0x2b4b39ddbd61,0x96f58d061ff9,0x6d36982f3e82,0x21aa5fe1437e7,0x2b634c5a8fcd,0x2b634c6163b2,0x2b6288d85928,0x2c85e41be2d7,0x2b634c5ab10a,0x2b634c5b8b10,0x2c4bc9d26d7a,0x2c4bc4a2724a,0x2c4bc4a275ff,0x2c4bc4797ec7,0x2c4bea51f46c,0x2b62d4825318,0x245b6744c3fe4,0x2b6a4c1f5bb1,0x2c4bc4e34f2d,0x2c4bc4e352e2,0x2c4bc4797f00,0x2c4c622a13d7,0x2b634c5a7283,0x245b6ec245f4f,0x3950e32fa286,0x2b634c5a723d,0x177b8f9dc2,0x177b8fa177,0x177b25cd95,0x2b634c5a7243,0x1818d6626c,0x525e4a4acc,0x2c4bc483b8e0,0x2c4bc483c5c3,0x2c4bb18d4d18,0x2b629bbdabc4,0x245b63b879890,0x2c4bb1942685,0x2b629bc48531,0x2b3f925f913e,0x2459332297e0a,0x96e9e58869d6,0x2b62a394f41b,0x2b62a394f7d0,0x2b62a20c6215,0x96f8625e1b0d,0x96f59feadbec,0x2b62a2169f71,0x2b67db4c3331,0x2b6a522f01c4,0x2b62a23558eb,0x2b62a2370a04,0x2b6c76efe7e6,0x2b62a6025b98,0x2b62a2355963,0x3d8cbb8ddb60,0x30f080908a8f,0x2b62a2355858,0x3b3c62988907e,0x2b62a235deb7,0x2b62a549ec9b,0x31f0d8d912b4,0x2b62a2245500,0x2b4b859f1d75,0x96f5d8c7800d,0x96f58d16b995,0x6c41daf319c2,0x96f599be73fa,0x6c41e79ad427,0x2b6c89b32f43,0x2b6c9001ed8c,0x1926b4ba6b4242,0x2b6c9650abd5,0x2b62a2355803,0x96f5d8b6bbf2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_2 : LevelNA s31_T 6 s31_d_6_2 := levelStepA_fast (nl := 100) (nx := s31_x_5) (decHints s31_P 262 [0xcfbdbfd4bd4bc1f1cd9988fbdc20ce3f,0x37dd0d1cdcbd0cdf30c8cfdabd6ade30,0xfa2d8f1f040c7b1d20cedd1b9947ddfd,0xc340c82cd240c199e20c4bd2ed140cf3,0x9030c1ed3ed440c2cd0b99f1f340cf20,0xc8efd240c43d1abd640c3ed540c3cd39,0x1230cd0d0b1b2cd6b1cbd840c130c840,0xc94d00fabd940c02fd1d318381b3cd3,0x343dbbdc40c3befd440c12d43d7dd8a4,0xf630cd40c804fd30c10f6382bffd540c,0xd1b1b3ed312d8ddd40c88852f12d8822,0xd88bfd00d1fd7f80b88c1f9a59d6edd1,0xb8882ed140cf3fa2d8f1f35d9a12d837,0x87edb10c7ed30ed59d6edd1d7b32ffb1,0xb4cd3b7edb10c80b4cdf40c8814fb10c,0xd0d72f56d404ca7f820fe10c14fd10c3,0x2f3a2d30f9a81b8a2d30b880b81b87fd,0xb24f39dd930cd0d82b82f3a4dd0d8888,0x9d3c3dd0d0b81b34f36fdd3f8d3f80b1,0x9a8a1fd1dc3f1b0b80b830f0892fd0d6]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_3 : List (List Nat) := decSt W_tab 473 [0x96f59feadc40,0x2b62a53faec3,0x2b62a53faec8,0x30f0809079f3,0x2b62a216a81c,0x30f073ef919d,0x2b4b4cc96136,0x2b65a9e1cdf8,0x2b4dbd3617fd,0x2b62a327b9b0,0x96f7988651ed,0x2b62a2169ebf,0x33c2fe00ad3c,0x2b62a216fabf,0x96f5a09c694e,0x2b62a60c8344,0x3b3aed415be1c,0x96f59feae4f4,0x2b62a327c2ed,0x2b62a20c6aed,0x2b4d455df892,0x96f798865b2a,0x2b62a6135726,0x2b62a2175cac,0x2b4b4dc28b5d,0x2b4daa49dd22,0x31f0dbedab2b,0x2b4b4cc2834e,0x2b4b4cc2834f,0x6bd923ba4fab,0x30fc1514339f,0x2b4b4cdad635,0x34f200c1cc16,0x1128f9392211bc,0x34fda83f60f7,0x2b62a416ade1,0x96f9520e6320,0x33c2fe0786a9,0x34fda8463a64,0x72ad1b0d07fa,0x2b3f9262705c,0x1010ff7356208e,0x2b3f92627235,0x1240db8a282158,0x6bd8f777cdb9,0x2b3f926275e7,0x12566401303511,0x2b4b4cc9a8c9,0x6bd9043bbb2d,0x6bd904bff9c8,0x96f59ff26d4e,0x96f58d086f39,0x2b4e5ae6a966,0x3b3aed4abefd0,0x3b4d235b24079,0x2b4b7f388108,0x2b4b3a098901,0x6c363390d642,0x2b4b7f49ac95,0x2b4b39e77f75,0x6c36336eccb6,0x6bb65fa687c7,0x3b3e91fe29efa,0x2b4bfd5f6087,0x2b4bfd5f4e1b,0x2b4b3a09789e,0x3b3aed41c9efc,0x3b3aed4490024,0x3b3a3265aa377,0x3b3a3785a265f,0x2b4b7fa5ae81,0x6c3b2737cbb5,0x2b4b7f388102,0x2b4b7f683f35,0x6c36338d5f62,0x2b4b46a3943e,0x6c36402ae17f,0x6bb60dc5978b,0x6c36336ec1a0,0x2b4b803879ed,0x6c3652ff36c3,0x6bcd6f9f5464,0x180eaf46d2f85f,0x6c3640ac9208,0x6bd8f777bef4,0x2b4bfd5f5ea7,0x2b4bfd66328c,0x2b4b39dd2802,0x6d1f49341699,0x2b4bfd5f4e15,0x2b4bfd706370,0x2b4b39e758e6,0x6d1f493e477d,0x2b4b4684db03,0x6bb60da750a0,0x6bd8f777cecc,0x562d96a0296f,0x2b4b3a0612b6,0x2b4b4cc962ef,0x2b4b4d74139f,0x6bda3f9f5f2e,0x3b53b191c732c,0x3b3a319dbb991,0x6bd8f7a0b8f4,0x2cd791c9c165,0x2cd79310f132,0x2b4b4cf301fc,0x3e1888b49fe6,0x2b3f95b19154,0x2b416b9a3c9a,0x2b4b3a061304,0x2f9e61a05197,0x2b3f92887e24,0x56d0df17a728,0x2b3f9fa7c07e,0x56462119c735,0x6bd9043ee9fe,0x2b3f9f07f562,0x2b40da686a92,0x588baf140629,0x9816b2eea50ed,0x2b558668f661,0x2b4b5258e37d,0x562da992d63f,0x3e3b7f2d67c6,0x2b3fb348dd4f,0x5644f9db8079,0x3468d6700778,0x303a196a2751,0x2b3f925f8366,0x737ee1e17104,0x11436c5924eb1f,0x989111949c310,0x562d96a0e5dd,0x6bd904227861]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_3 : LevelNA s31_T 6 s31_d_6_3 := levelStepA_fast (nl := 100) (nx := s31_x_5) (decHints s31_P 32 [0x71f44f0b0b1b89bd44f5bd050c37dd7f,0x9d50f1b1b80b889bcb0b1b1b8bb2bfb8,0xbedbed5]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := ((s31_d_6_0 ++ s31_d_6_1) ++ (s31_d_6_2 ++ s31_d_6_3))
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := (LevelNA_append (LevelNA_append s31_l_6_0 s31_l_6_1) (LevelNA_append s31_l_6_2 s31_l_6_3))
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 855 = s31_d_6.length := by decide +kernel
def s31_d_7_0 : List (List Nat) := decSt W_tab 473 [0x5218977c78cb83,0x5069ee2fd7411c,0x5069ee2fd7411e,0x5069ee2fd7960d,0x5069ee2fd78393,0x5069ee689bf1a0,0x2b62ce33b3ed,0x506a9d0032fa3e,0x5069ee3017fe91,0x5069cb26b30516,0x18e725130fe506e,0x4ffe89b6f4de66,0x4ffe20d350b55a,0x4ffe214b28d497,0xc743e1a76d54ac,0x50293d7c6b2352,0x50293d7bc4312f,0x516c3c753d0408,0x50293d7bc3dc50,0x50293d7c04b55b,0x116ebd47928f240,0x51d7fe17609058,0x3e33b77dc02416d,0x560c8e07f940b8,0x50293db488e1b1,0x516c3c753d58f7,0x50293d7bc43125,0x50293d7bc3bd66,0x4ffe20d427abc7,0x116ebd479c5dfd7,0x50293db488cf37,0x50293d7bc41eab,0x50293d7c7f7f88,0x4ffe20d405885d,0x50293db4888ce7,0x516c3cae01b48a,0x50293db4888cb8,0x50293db4c94a35,0x50293d69185edd,0x116ec3d5c931272,0x516c3c753d03fe,0x516c3c753ce4c6,0x516c3c757dc17b,0x50293d7bc3dc4d,0x50293d7c04a2e1,0x4ffe20d38aabb6,0x116ebd47928dfc6,0x2b65b689844b,0x50293d7bcaf469,0x116ebd478ef314e,0x4ffe214b28c7ab,0x116ebd4f0c6fbbb,0xc743e1a76d4d48,0x4ffe7e0f77617e,0x4fff7e740823d3,0x4ffe7e101452c7,0x4ffe7e0ff22f5d,0x4ffe7e87156573,0x4ffdfe54afffd7,0xc7f0255faddc48,0x4fff672546eb0d,0x4fff7e7408295e,0x3e2fab120f8d120,0x4fff7e74df1e1d,0x5fb8db809a02fa,0x4ffe20d350a09c,0x1dd746cb68cc5a1c,0x4ffe20d35ae12a,0x4fe876ffd85eb8,0xc743e2c99db123,0x4fe8757278c129,0xc743e13c3e1394,0x9f3d19701b0ef2,0x4fff7e74bcfab3,0x4fff7eebe030c9,0x4ffdfe54b0001d,0xc9c9df9a5f8e2e,0x4fff7e74f703b4,0x4ffe20d43f96e3,0xc743e2f5baa39d,0x4fff7e746e760c,0x57247cd09c6e45,0x5156b4bb75f6da,0x5156b3eb4f6fc6,0x343ed291c9470df,0x3193cf11839d597a,0x2b4c09fcca98,0x2b4c0a039e7d,0x2b4b39dd1769,0x4fff7e7408115c,0x6d36982f2fba,0x5156b3fe45ebd1,0x343ebcb7be74006,0x4ffe20dff86322,0x343ebcb8884c223,0xc743e13c3dcf37,0x343ebcb7bdd6247,0x50069884c8cdeb,0x1dff0fef56b8cc24,0x1dfefa454422da48,0x5fe3f103e065e9,0x2b4fe1f8b987,0x5fe3ec6eaa2a6c,0x5fe3ec6eb0fe51,0x4ffe20d350a09d,0x4ffe222e45c234,0x4fe876c0c4efde,0x4feaf66e728ca3,0x4ffe20d38aa8f5,0x4ffe20d55af037,0x4ffe20d6b0522a,0x4ffe20d350a09e,0x50022e0e34f3c2,0x50022e0e336a37,0x50022e0df96167,0x4ffdfe54b0006c,0x4ffe214b28f5d9,0x4fe875dda82383,0xc743e1a76d75ee,0x4ffe20d38bac83,0x4ffe214b996a2e,0x4fe875de1897d8,0xc743e1a7ddea43,0x4ffe22ac9c6761,0x50027fa2a27c5e,0x4fe952f3bcabbc,0xc744bebd81fe27,0x9f3b016a7d5d41,0x4ffe20d38b0bc4,0xc743e1a82fd8db,0x5a81ceaca536bd,0x4ffe20d351a3b3,0x4ffe20e05f21de,0x4fe87572de4f88,0xc743e13ca3a1f3,0x7367984dfc0487,0x4fe875727956d2,0xc743e13c3ea93d,0x553aea3053065c,0x5a81ceacac1011,0x14349017c989077e,0x4fe88cd50d0fec,0xc743f89ed26257,0x9f3a3b4bcdc171,0xc743e13cf5908b,0xa0d35c20ca2ede,0x4fe875dda84fdb,0x9f3b015842a75a,0xc743e1a76e07e5,0xc744beab2f596c,0xc744c91cefd142,0x65f6246c00ae763,0x5069ee2fd72204,0x65f6246c029a0cd,0x65f6246c02636dc,0x372f28b967f8a,0x6600e67e06fecc0,0x6600fadd38f0f15,0x50717cde3c2088,0x65f6246c00ae759,0x65f6246ad147263,0x65f6223b69bb3ca,0x59295e8b1f252c,0x3041b0315143,0x50293db4886da8,0x50293d7bc3bdb8,0x50293d7bc46a6c,0x4ffe20d3514726,0x65fcdb6f497e0dd,0x65f6223bd13659d,0x65f6223bcea721a,0x65fce7ce078c7f0,0x65fcdb6bac8ecf6,0x50293d7bc3bd67,0x50293d7bc3c6a4,0x65f620c67a0933b,0x5218977c78f9b4,0x5069ee2fd76f4d,0x4ffe89b74a36ed,0x5069ee2fd76f40,0x2b4b4cc2c623,0x2b4b858776a5,0x516c3c753d322a,0x50293d7bc40a58,0x116ebd4797e2f12,0x5218dd5684da6f,0x547490a099a989,0x5218977c78c7d4,0x521897b53d5cae,0x2c6ee0cab307,0x5219464cd4654c,0x5218977c78b1aa,0x521874731a8c14,0x502931c160c6c0,0x4aa291fc73d1d4c,0x5069ee2fd78eac,0x4ffe89b6bb425c,0xc743e13cfc0632,0x500368b8382769,0x2b4e2870b191,0x54736d325fb024,0x903fdfcdf094cb6,0x5a976e72a8741a,0x4ffe89b6bb4f4b,0x50298efd4d7fef,0x5156ee569f2e45,0x5069ee689bea3f,0x5069ee624d2bf6,0x2b62ce33ac8c,0x506a9d0032f2dd,0x5069ee2fd7274b,0x5069cb26a562dd,0x502931c18d27bc,0x18e725130f0ae35,0x4ffe89b6ee227d,0xc743e19afc232b,0x51d7fe176088f7,0x4ffe89b6f18c6e,0x500c8f857c0b97,0x4ffe89b76c7252,0x4ffe89b6badafb,0x4ffe89b6e73c23,0x4ffdfde9a1be40,0xc805ad6ba7ae65,0x607aa7afe2aeee,0x4ffe20d3509fb2,0x93cc8aa66ff5e850,0x4ffe20d37d0060,0x4ffe20d351b7d3,0x4ffe20d3e6e6e1,0x5156ee569f2e47,0x5069ee2fd7a2fc,0x5156ee56bde7b1,0x2c05d7ad8b0e,0x2b85a5934019,0x5156eeb53c547f,0x5724b66bcc7f15,0x5156ee569f31f2,0x5156ee43a8b947,0x3445798d863812f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_0 : LevelNA s31_T 7 s31_d_7_0 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 399 [0xd9947d250c37d9a9a65bd5a59d1837d1,0x40d6bd18886bd992b9a35bd1a6996159,0x81b2592ad082840d8c6d9a8e98bd01ad,0xc9bdc6d8b27b2598820d3f3d16b550c,0x3a80b86bd55bd10b37d089bd3ad20b16,0xdb60c1b5dd5cd2adf4ad860c85dddb28,0xad79d2f60c8dde60c0b6dd88d2c60cbb,0x1f8570c61f8c9bbd90d0b5dd170c80b4,0x902498884b1939a93a871f1b570c0a87,0xb1d0d3addd0d38dbd669a86fd0089bd0,0x8dbd81f3388fdd0dbdd3681f8d1debd0,0xddd598a3f3cdd039091f69999fd691b,0xdd4a1f4edd11832d38ddd39cdd08afd3,0xed550c2fdd8f70c82482444224b1f1e,0xc1f4b50cfbd180ce3f550c2c1f550c22,0xad89d9a1cd1cd53d86ad1eddfbd0fdd0,0xfd580c188cfde5dbfdc00ce5dd1fe5d6,0x1edeb0a680cf1f22e909a6e98e1f594b,0x57d82ed37d99db1f1af3f25981ed7f1f,0xd99d3cd99d131da1f99d99d2ed99d57d,0xaffd43ed0188efd31d3ed99d57d31dd0,0x12d80c1402f2b7fdd57d1cd12f5d4ed4,0xa9a96bfbd5be3f5bc1f69a57dd1f10ed,0x900f99bdf2ed85d85d8df1800fa10c39,0xf090c2cd42f99885ed83810f85d18df9,0x4f999910fc7f998852f3b1a661a69912,0x95d2b42f2b32f76d2b80]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_1 : List (List Nat) := decSt W_tab 473 [0x506a3409e353ad,0x50298efd4d83a1,0x506a286265becc,0x5069cb3349b34e,0x4fe87572a07e62,0x18e3194e20404db,0x5069ee307e8481,0x5069ee689bedf1,0x5069ee624d2fa8,0x5069ee2fd7275f,0x5069ee3011303a,0x5069cb26ac36bf,0x502931c193fb9e,0x18e725130f78217,0x5069ee2fd7891e,0x50298efd4d857a,0x3e2cfe50a4a98f0,0x506d1dfc2dd72f,0x3e2d007e16293c0,0x3e2d007e15f29cf,0x5069effc559e9b,0x3e37d6ef4c80208,0x3e2d007ce4d6ade,0x3e2cfe4d7d4ac45,0x50298efdc179ec,0x5069ee31da9b1b,0x50298efde70747,0x50298efdb3d228,0x5069ee689c324e,0x506a9d38f78b69,0x5069ee689bd7c7,0x5069ee68a2abac,0x5069ee1cf1c054,0x506a3409e33d89,0x50299aa4cb0268,0x18e72ba142e88e1,0x5069f080e68a1d,0x506a9d32a8cd20,0x52844202170102,0xd35f450cdb509ec,0x5069ee624d197e,0x5069ee6253ed63,0x5069ee1cf1c04f,0x506a286265a8a8,0x50298efd4d6d87,0x18e72ae6cb0f400,0x2b64eccd0ab3,0x50298eff05ca5b,0x50298fffe30db9,0x58d33ce174c835,0x5029911bba808e,0x114061f6f7b87f26,0x502a03cd9091f5,0x7ed3d8b344e0e2a,0x50298efd4d6d77,0x2b62ce339a14,0x2b62ce3a6df9,0x50298efd4d6d89,0x2b6288d840e5,0x50298efd4d6d7d,0x2b9cce4c293e,0x50298efd4d6d78,0x974721748bd6,0x550a62cc029207,0x506a9d0032e065,0x506a9d0039b44a,0x516c30bad9ee56,0x5069ee2fd7d309,0x5069f0a04ab7e4,0x5cf27e80f9cff2,0x5069f207d31625,0x5069ee2fd721c7,0x5069ee2fd75ea4,0x5069ee2fd72745,0x5069ee2fd7275c,0x5069ee2fe83ca0,0x5069cb26834325,0x18e725130ce8e7d,0x5069cb3320c542,0x502931ce088a21,0x18e72513d6c109a,0x5069ee2fd772f5,0x5069cb270f370c,0x4fe875727795de,0x18e3194e1db1c57,0x5069ee2fd72234,0x502931c161c752,0x55352da74565db,0x116d6291815dc5e,0x5069ee2fd721df,0x18e725130c4b0be,0x5156b3fedc33b2,0x4ffe8aebcd5d09,0x4ffe89b6bb79ca,0x4fff7e74082785,0x4ffe20d43fad0d,0x5156b3fe34d690,0x5156b3fe6edf6b,0x343ebcb7c1033a0,0x4ffe236fe4ab7f,0x500196d842ff7d,0x4ffe89b6badb0f,0x4ffe89b6ee1005,0x4ffe89c38b8c9a,0x4ffdfde9a89222,0xc805ad6bae8247,0x550a287398505d,0x5002a298e1482a,0x50293d7bca9667,0x50293d7cb2b4a2,0xc7461c4b6f4fd7,0x2b4b4cc95228,0x4ffe20dff8a8d8,0xc743e13c3d28ed,0x4ffe20d383d42b,0x4ffe213e95835e,0xc743e19ada0373,0x4ffe228cd8bd1d,0x2b4b4db17063,0xc743f8e9d532c0,0x4fff7e747c1dd0,0x4ffe89b7a9cd3f,0x5156b436f9e17f,0x57247c4c26d248,0x5156b436f986f8,0x5156b437005add,0x5156b3eb4f6f85,0x343ec345f473a6a,0x516c3d32773121,0x50293e38fe0ed7,0x50293e3904e2bc,0x50293d68de5ba8,0x116ed3219a64571,0x51d7fe1760d867,0x50293d7bc50010,0x50293d7bc42436,0x50293d7c89bd5b,0x116ebd479adfa40,0x502a78131d270e,0x573b05022b75bf,0x51d7fe50252183,0x51d7fec7fd40ee,0x2b634c5a723b,0x51d7fe1760767f,0x51d7fe17674a64,0x51d7db0e0250e9,0x502931c160c6b5,0x432cdb3fd77cad9,0x50033a1a41d970,0x2b4e0f35b86d,0x573a048a6a3afd,0x573a048a710ee2,0xe24eb9e8a83d7a7,0x3e310c416f915b0,0x4ffe28bc065f17,0x500ca6d4773559,0x4ffe89b6badb14,0x4ffe89b6f179f6,0x4ffe89c38ef68b,0x4ffdfde9abfc13,0xc805ad6bb1ec38,0x4ffe20d350a039,0x4ffe20d6ba8a70,0x560c8e40bdd1e3,0x3e2cfcdc19e3304,0x3e2cfcd75f41b91,0x560c8e07f926df,0x4ffe20d3509fea,0x4ffe8c534ecbb1,0x4ffe89b8a302f8,0x4ffe89b72eece8,0x4ffe89b6badb46,0x4ffdfebfeaa2b5,0xc805ae41f092da,0xc748b48994c43f,0x4ffe20d35ae0e2,0xc743e212b222de,0xc743e13c3d8e8c,0x4ffe89b7214524,0x4ffdfea6afa991,0x7ed7e6c2cf393b6,0x12cfebf046ea064b,0x550a28ac5ce537,0x5995b7b51af632,0x516c3cae019ab1,0x516c3cae086e96,0x516c3c6257833e,0x4ffe89b6badb47,0x36bb5584d33ab3b,0x4ffe89b6bb86b9,0x7ed3d73eba1a83e,0x7ed3d739ff790cb,0x4ffe89b6badb0c,0x50293db488aa48,0x4ffe89b6c51c91,0x5535399a6d1236,0x50293db4998844,0x50293d68e89cec,0x4ffe89b6c51c71,0x116ec3d5c635081,0x50293d75861f09,0x4ffe89c3629e8e,0x116ec3d6900d29e,0x116ebb18f1dfd06,0x4ffe89b7510ac5,0xc805ad6b8599c3,0x116ec3d5c5972c2,0x122f59ad97f188ca,0x5001968c992c50,0x4ffe89b76c5fda,0x4ffe89c409dc6f,0xc805ad6c2cd21c,0x4ffe89bb06167b,0x500198788ff298,0x500cc9caeff3fc,0x500196d842e953,0x500196d849bd38,0x5001968c98d1e0,0x4ffe89b6badc25,0xcda8f05fddf48d,0x4ffe91c54910b6,0x4ffe89b876a748,0xc805b09f77ee3a,0x5009311b2f028d,0x4ffe8ba2b20142,0x4ffe8ba2b8d527,0xc8093a67212d24,0x4ffe89b6bc9a06,0x12ce3d46fa488164,0x12ce3d46ae9e69f1,0x4ffe89b6badaf5,0x5007f670f04ed2,0x4ffe89b6badb04,0x4ffe89c3629900,0x4ffdfde97f9e88,0xc805ad6b858ead,0x4ffe89b6c51c7a,0x4ffe89b6c51d32,0x5007f670f0545f,0x4ffe89b6c51c89]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_1 : LevelNA s31_T 7 s31_d_7_1 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 432 [0xf398bb00f06972d199631d47d61ae5d6,0xd131d61a9df6999df3931a99e7f1a4e7,0x4d8a2da2de5d60b1a9b31d7ed1a6cd7e,0xdbd4cd1a10f61a1a66c3dc3d9a4b94da,0xc88d22f1b5cd5ed1b78d9978d1a31a6,0x8ed120f9963cd79d42f79d14f1a32f69,0xd9a61a31d9ed1a8888872f3404c090c6,0xf1ad6d31d40f81f61a31a6ebdf7f1a8e,0xdbdd78d72f78d4bd78d8aed999978d92,0x5cd6bd5cd31d31d18bedb1d50f78d6a2,0x2f88d1b1a881b50f5cd6a4dd0d5cd30f,0xefd8fd88dabd88d7bd88d930cd1d88d8,0xc1ad690cfb6d7d8fb681bcdfb1d88d6,0xb1bbedd7d6ffd9fd690c34f690ccbd69,0x9d79dd0d79d8bd79dfdf3379d64f30b0,0x691694790c40f80b1b08f79d6c3d4ed6,0xd0aedc90c92f8a90c6397ad4cd67dd6d,0x5d54f40dddf00d8bed61d50f13d44fa9,0xb16f40c1fdf1b64f74fe914f18f6a8a,0xf3da4d184fa2db5d32d8e14c21a680c2,0x4fd7f38f6edeb70790cc3d41d394de7d,0x24ca9124ca7f8a0c40bf9a7f886a0c08,0x9ba0c889b00d297a61d20d224c13db91,0x2a2f22a5d094f94fba0cea0c4224c3bf,0xa2a8860fd6d09140960f0933a1ba680c,0x6db4fd6dd0dd6d2add6dd6d7cdd6d9a9,0x9b24c40dc4f448f888848fd6d9a02f3d,0x63988d24cf24c2b0c0a8d24c220958f5,0x3d1034cb5d32d17a3832d6f9b96919df,0x90d90d60d60d0e32d6cb41d3134ce7df,0x33b2c3d41d3a4d1234ca2db5d32d3c98,0xb5d32d434c1341d31334cb5d32d]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_2 : List (List Nat) := decSt W_tab 473 [0xae12b1e942e07c1,0x2b4b85984405,0x4ffe89b6c51c82,0x2b4b39e758ad,0x4ffe89b6c51c6c,0x6c41daec3aca,0x4ffe89c3629e9f,0x2b4b4684daca,0x6c41e789bce7,0x4ffe89b6badbbb,0x4ffe89b6badbbc,0x4ffe89b6badbbd,0xc805ad6b85b92c,0x4ffdfde97fc9c5,0x4ffdfde97fc9c6,0x4ffdfde97fc9c7,0x4ffdfde97fc8f1,0x6bb60da6e74f,0x4ffe89b780d5f3,0x5008250ee6a256,0xc805aed95269b2,0xd9c5b354690c9d,0x7eeec1cff7e8221,0x7ed7e015d92375f,0x5a6c5d8af148c4,0x50293d7bca96ad,0x550a28739f0e18,0x516c3c754dff8a,0x30f073ef9195,0x50293fec375884,0x50293d7bc3bd30,0x50293d7bcacd9c,0x116ebd478ef0a81,0x4ffe20dff8a34d,0xc743e13c3d2362,0x2b4d455def4d,0x55353961af358a,0xa6a10403c59440f,0x50293d7bc3f9dd,0x50293d7bc4989d,0x50293d7bc4c6ce,0x50293d7c3b41f1,0x4ffe20d3c14ac6,0x116ebd4795f7ed6,0x50293d7bc49a76,0x6b3ee333ec90fb,0x6d72922848e4493,0x55353961a861cb,0x4ffe20f2ebb20a,0xc743e14f30321f,0x50293f745f3919,0x4ffe20d6bdf9ee,0x2b4d455df4da,0x55353961b9770f,0xa6a10403c638594,0x50293d7bc4aec9,0x6b546baaf4a4b4,0x50293d7cc3cbe4,0x50293fd94b1da9,0x5c4600704eda59,0x4ffe20f2eb7162,0x116ebd49889a572,0x4ffe20d35ae0d9,0xc743e14f2ff6ff,0x50293d7bc4260f,0x116ebd479b16d6e,0x4ffe20dff862ea,0x4ffe21f576d01e,0xc743f89e355e94,0xc743e13c3d67bf,0xc743e251bb5033,0xc743e13c3d7deb,0xc743e13cf54118,0x50293d7bc3bd29,0x50293d7bcaed00,0x4ffe20d352339e,0x116ebd478ef9c78,0x116ebd4863700b7,0xc743e13f287aa5,0x116f2a89c840ee9,0x5218977c78ac55,0x5218977c78ac5c,0x5218977c78c7de,0x5218977c78c9b7,0x521897b53d5cb8,0x5218977c78ac34,0x5218977c78c424,0x521874731a9e8e,0x502931c160d93a,0x4aa291fc73d2fc6,0x5218977c78ac29,0x2c6ebafc777e,0x5157d76c6ecfcc,0x5218977c78ac2a,0x2c6ebb1b30e8,0x52189f8b17f57a,0x521897ee0c475d,0x522427be08d854,0x5218977c78ac1f,0x2c6ebafc7774,0x5218977c78ac25,0x2c6ea806027e,0x5218977c78ac70,0x2b629bbda292,0x2864fa09fca7e,0x54736d325faacf,0x5069ee2fd739e6,0x503814c5af537a,0x5069ee2fd721e1,0x2b85a52cd616,0x50293db4886d85,0x50293d7bc3bde6,0x50293d7bc429c1,0x4ffe20d351067b,0x116ebd478ef3a8b,0x5473a78aca0802,0x54736d325fc658,0x54736d6b245b32,0x5029405771f5da,0x5473a78aca07f5,0x54736d325faaa3,0x2db5001b4388,0x2db50039fcf2,0x2b62a3a29bda,0x547433580f85ef,0x54738487b3ccc5,0x9042919877c6a77,0x5a976e72a87424,0x5069ee2fd739ed,0x3107cf883434,0x5069ee2fd721e8,0x50293db4886d8c,0x50293d7bc436b0,0x4ffe20d351136a,0x5069ee2fd73d6a,0x5069ee2fd73f43,0x5069ee689bd244,0x5069ee624d13fb,0x2b62ce339491,0x5069ee2fd721c0,0x5069ee2fd739b0,0x5069cb2679141a,0x502931c160d8f9,0x18e725130c45f72,0x2b85a54b8f61,0x2b85a5482570,0x177b4b56f6,0x5069ef25e058f3,0x5069eea16abcf6,0x506b349489df4b,0x5069ee2fd739c5,0x2b85a52cd5f5,0x5069ee2fd739b6,0x2b85923678ef,0x5069ee2fd739c0,0x2b629bbdba56,0xd7a653fe580f,0x502af85867f1e3,0x50293d7bc46137,0x50293db488890e,0x50293d7bc3d88a,0x50293d7bc3d4ec,0x4ffe20d383e69c,0x116ebd479221aac,0x50293e38fe0954,0x51d7fe176070fc,0x51d7fe17608e8c,0x2c4bc483b8d9,0x50293db4888ae7,0x50293d7bc3da63,0x50293d7bc3d4f1,0x4ffe20d387508d,0x50293db4886e79,0x5029454b6e50b8,0x50293db488cd6b,0x50293db4886d64,0x50293db4888554,0x50293d68de6de1,0x4ffe89b6baed66,0x116ec3d5c592176,0x607abf0536d117,0x50293d7bcaa8b4,0x50293d7bcac0b9,0x50293d7bc3bd73,0x941c3299aca7e1e9,0x4ffe20d350c982,0x116ebd478eefd92,0x50293d7bf6fb29,0x50293d7bc3d4e9,0x50293d7bc3d4e1,0x4ffe20d37d03f2,0x116ebd4791b3802,0x50293d7bc3bd54,0x50293d7bc40e12,0x4ffe20d351b7db,0x4ffe20d3e6e6e9,0xc743e13c5f0bac,0x5069ee307e68d6,0x5069ee2fd721ff,0x5069ee2fd73f45,0x3e2d007e143da53,0x5069ee689bd246,0x5069ee624d13fd,0x2b62ce339493,0x5069ee2fd721d4,0x5069ee2fd73d62,0x5069ee2fde1147,0x5069cb267917cc,0x502931c160dcab,0x18e725130c46324,0x5069ee2fd73d98,0x2b85a52d3073,0x5069ee2fd73db6,0x1b0ae1f15be183f8,0x5069ee2fd76087,0x5069ee2fd774da,0x5069ee2fd75923,0x2b85a54b8f63,0x2b85a5482572,0x5069eea16abcf8,0x7ed3dae0b474f8d,0x506b349489df4d,0xd35f473a4ae4b4f,0x5069ee2fd73d8b,0x2b85a52cd609,0x2b85a52cf54c,0x5069ee2fd73d68,0x2b8592367ca1,0x5069ee2fd73d72,0x2b629bbdbe08,0x5069ee2fd73d63,0xd7a653fe5bc1,0x573a3ee2d492ce,0x5069ee689bd247,0x5069ee624d13fe,0x2b62ce339494,0x5069ee2fd721d9,0x5069ee2fd73f3b,0x5069ee2fde1320,0x5069cb267919a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_2 : LevelNA s31_T 7 s31_d_7_2 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 880 [0x4f6b0ca8fe20c1bbb5d98d32d888fa2d,0xe6de6d934c9b0ca8f8b0c0aba0e5bbad,0xdb0c0a1e7d84d84d1bb0c8d4f030c3ba,0xc0c0bd4f230c3141d70fa34ceb0ca8f,0xc3c0c8934c2c0c30a93d93db34c93d33,0x905c0cf34c4c0cf9020dcb8034c88c34,0xd8a8e4fb8f6c0c0ae4f422010011ba00,0x820d434c2982d244c558a7a7aaa20d20,0x4c50b344c544c6c0c8344cbc0c2b9dba,0xd86922d4960dd4f14d498f694888f64,0x4c28f005f039c34c74f0f4f1c99bc989,0x39824d39b2f64d6adfc0c1e1ced30d3,0xc2f2d0c56d815f56d56d2d0c56d50d11,0xd8f6ad9a9ae5d615f35fe5dfc0c11888,0x9a9d39b2f3d0c11580c153d888e8fe5d,0xca9d1794d0cd8fa9d69754c4d0c654c6,0x8ad6a5d0c19f6a5bc2f591888854c4d0,0x398d54c5d0c8ad854c15d0c8ad0b5d0c,0xd54c8ded954c1454cdedc8f8ded59d1d,0x4cad0c009f1e9ad0cf8f080fad0c000b,0xd0c56d88e2f0bd0c29fced064c53d8e5,0x5fe945f6a79464c398a0ce2f9a8845fb,0x88b64c1a64c0cd864c6ad53d153d8885,0xf64c2080ccd0ce64cd00ccd0c53d153d,0xc2b64c174cdd0c074c2080cd00ccd0c,0xc6ed0cd64c69f2180c374cdd0c59f8dd,0x74c1b59ffd0c774c2780c674cadf574,0x79f59d1d974c039065ffc0c111b69f0,0x11e74c1ced879f2974c85f08b74c0e0c,0xd64d183fb9b29f664d57db64c89ffc0c,0x84c31d8084c57d31dd0d89f2ede74c64,0x57de5d34be2f895f10b99f99084c1882,0x3364c64d888884ce5d784c57d57d684c,0x4c31de84cd0dd84c2ed4b684c31d131d,0x1d131d131dd0ddb7b064c64d64d888f8,0x18b5fd0d694cd0d8494c57d394c31d13,0xc10e5f4b684cceda0fd0d888994c31d,0xa4c891d6bb5f199d84c3d0c101694c58,0xca9d1f7d8be84c2e0c784ca9d01f5f0,0x3b1a4cc4da9f984c45f4a188881a4c2e,0xceb8adb9f1ab094ceb8ad35d8c4d6e0c,0xd39f7e0c4a7e0c7e0c1f5f194c1187a4,0xf9e0c000b7a4cdbded3a4c1a84cded92,0x8a4c9e0c0c9f1f5d9b294c9e0cb84c55,0xd57d215f1be0c4a1aa4ce64c56dae0c8,0x74c80f0ba4cc4dc2f2f64c25fba4cf7,0xcea4c001d9fce0c00ca4c112cdd2ff5d,0xcea4c1082b4cde0c01b4c4a8fa4cde0,0x5f1261584c9a1f0c2b4c88ee0c1b4cd8,0xf59fd8f5b4c784c4b4c62f0c57d174c3,0x69ff8f5b4c984c354c6b4c884c374ce8,0xc0a4c39f94c7b4c99b2f03911e5fb84c,0x18654c8b4c79c9f0b9fd98b8b1a4c4b4,0xc4d19f6a4c6a4ab54cfb5a4c590b854c,0xc29f9931d3f0ce5d00e9f1fb8a4ce54c,0xc3f0c00f9903de74c3e9f603d31d19b4,0xeb4c4bf9fa9d99cb4c4f0c8888888bb4,0xd884c4c05f0c1c4c0ded72d0c4c8ad99,0x4ce2f0ac4ccedced056d887c4c5f0c56,0xc303d5c4c364c88888bc4c6f0c303d4c,0x4c007d4c56d00888881d4c00f6f0cac4,0xd4c99ed4c7f0c88bd4c6c4cad4c9988d,0x56d881e4c7f0c0e4c50d4bbc4c04f0cf,0x9881af8f0c0e4c50d4b0af08f0c84e4c,0x35d430c7c4c45f430c999f0cec4c03d9,0x5d4c03d72d89e4c430c3b1e4c50d4d4c,0x50dfc4c92daf0c8c4c39faf0cbe4c72d,0x4cbf0c9c4c55f0001b9e4caf0c3b2e4c,0x6d8de4c00b06fbf0c3b3e4c50d4b0d,0xdf0c7b39989fde4ce9f6ef0c185fdf0c,0xb80f4c016f008888816f]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_3 : List (List Nat) := decSt W_tab 473 [0x502931c160de84,0x18e725130c464fd,0x3e2d007e16293bd,0x21a6b1b1543fa,0x5069effc559e98,0x3e2d007ce4d6553,0x21a6b2df0834a,0x21a6b2df08171,0x3e2d007e1c90384,0x2b85a626111d,0x21ac9078daed2,0x3e2d007e143da4f,0x21a6b2de62f58,0x21a6b1af9f487,0x5069ee2fd760b3,0x5069ee2fd95708,0x5069ee2fd829dd,0x5069ee689c1109,0x5069ee624d52c0,0x2b62ce33d356,0x506a9d003319a7,0x5069ee2fd7607d,0x5069ee2fd7220b,0x5069cb26ed0e17,0x502931c1d4d2f6,0x18e72513138596f,0x5069ee2fd898b9,0x5069ee689c255c,0x5069ee624d6713,0x2b62ce33e7a9,0x502af858682944,0x528441cfa161dc,0x5069ee2fd774d0,0x5069ee2fd7223c,0x5069cb27129b72,0x502931c1fa6051,0x18e7251315de6ca,0x5069ee689c09a5,0x5069ee624d4b5c,0x2b62ce33cbf2,0x5069ee2fd75919,0x5069cb26df6653,0x502931c1c72b32,0x5069ee689bd26b,0x2b85a54b8f88,0x5069f00f6092ec,0x5069ee689cc269,0x5069ee6927c61e,0x2b85a5ae8fa1,0x7392e3949542d0,0x5069ee69a615f3,0x12ce3d811a0ce21d,0x5069ef25ff125f,0x5069eea1897662,0x7ed3dae0b6608f7,0x506b3494a898b7,0xd35f473a4cd04b9,0x5069ee689bd23c,0x2b85a54b8f59,0x2b85a54b930e,0x5069ee689bd253,0x2b85a5229bd6,0x5069ee689bd242,0x2b85cafb117b,0x5069ee689bd24c,0x2b62d48252e2,0x5069ee689bd23d,0xd7a68cc2f09b,0x5069ee624e0247,0x5069ee62d907d5,0x58d35fb8895911,0x5069ee6372a732,0x11406219cecd1002,0x5069ef25fba86e,0x2b6391e22904,0x5069eea1860c71,0x7ed3dae0b629f06,0x506b3494a52ec6,0x2ca9008baf5c,0x7266700f9e356,0x2b85a5482568,0x2b85a548291d,0x5069ee624d1405,0x2b85a5229bd1,0x5069ee624d13f9,0x2b85c4ac5332,0x2b62ce339499,0x5069ee624d13f4,0xd7a686743252,0x2b62ce3482dd,0x2b62cebf886b,0x301312564d47,0x2b62cf5927c8,0x9564317cbe420,0x2b630d6c8d07,0x44a4731e744c4,0x2b62ce339489,0x177b4b56ee,0x177b4b5aa3,0x2b62ce33949b,0x177b25cd57,0x2b62ce33948f,0x179aaf84b8,0x2b62ce33948a,0x51e0236d18,0x5069ef266212ac,0x5069f5c69e4b9b,0x528442c5aa45f7,0xd35f45191484ee1,0x5069ef25e058eb,0x5069ef25e05ca0,0x5069ee2fd72274,0x506b91bd801155,0x502af85867d634,0x18e7417c7cb5cad,0x550a62cc400a7f,0x2e06b41e5069,0x59952be7f43387,0x7ede9cf2bac54ea,0x5069eea16abcee,0x5069eea16ac0a3,0x5069ee2fd7220c,0x506a9d0032dae0,0x502a039b1a9fbf,0x18e73230a7e2638,0x5069ee2fd72206,0x2b85a52cd63b,0x2b85a67ece0e,0x7edeb151ecb773f,0x506ecd444ad0ad,0x7ed3dae0b474f83,0x7ed3dadf850da8d,0x7ed3d8b01d81bf4,0x506b349489df43,0x506b349489e2f8,0x506b3481936a4d,0x5069ee2fd72244,0x528441cfa10ecc,0x190cd613f049545,0x2b85a74164b7,0xd35f47391b7d64f,0x506ca9843c7b5e,0x5069ee2fddfecd,0x5069cb26790552,0x18e725130c450aa,0x2b85a52cd5ef,0x2b85a52cd606,0x506ca9843c7b63,0xae12b58b3d3af06,0x2b85a52ce2d2,0x5069ee2fd72aee,0x2b8592366a27,0x5069ee2fd72ae9,0xd7a653fe4947,0x5069ee2fde045b,0x2b85923d4394,0x5069ee2fde0465,0x2b629bc484fb,0xd7a6540522b4,0x5069ee2fd721f6,0x5069ee2fd772fd,0x2b85a52cd607,0x5069ee2fd72202,0x5069ee2fd72209,0x502931c160d547,0x18e725130c45bc0,0x5069cb267910ad,0x5069cb270f3181,0x2b859236b236,0x5069cb267910b9,0x5069cb267910c0,0x192d744221d5c52c,0x5069cb26791072,0x2b3f925f9108,0x5069cb26791063,0xd7834aa02ec1,0x18e725130c46e3a,0x553550b0a385ec,0x339905fb2a5ff15d,0x502931c160e7b2,0x96e9e5880610,0x506ef03ac38f50,0x18e7251318a4807,0x197b3175f9ae687,0x20a3d71f7ff2cb7c,0x502af85867d65a,0x502af8590f1d4f,0x2b6391c73405,0x50293d7c6b0433,0x5156b3fedc1807,0x5156cb53894d9b,0x50293db52fb47a,0x50293d7c6b0408,0x50293d7c6b1f96,0x4ffe2208632128,0x116ebd5ae015538,0x502af85867d678,0x1b0ae1cf487b878a,0x51586edad8ea4c,0x5156cc433931e8,0x502af948181504,0x2b638b6de121,0x502af8912c86bf,0x502af85867d64d,0x502af85867f1db,0x502af8586ec5c0,0x502931c160dd64,0x5330627e83a2a5,0x11a1e162421d6b5,0x1b0b4d61569f897e,0x5156b3fe34d130,0x50293db4886da3,0x50293d7bc4612f,0x50293d7bcb3514,0x4ffe20d3513de9,0x5156b436f98177,0x50293e38fe0956,0x5156b3fe34ee76,0x5156b4bb6f1d74,0x5156b3fe34d105,0x5156b3fe34ec93,0x5156b3fe3bc078,0x4ffe20d350b5ac,0x343ebcb7bdd14ad,0x50293d7bc43e1e,0x51577a23e4ac41,0x5156cb5388f331,0x5156cb53891274,0x34416e8245037f9,0x51d7fe176070fe,0x573a048a6a357c,0x50293d7d2d96e0,0x50293f5b4d2e0e,0x50293db4886d78,0x50293db4888906,0x50293db48f5ceb,0x50293d68de7193,0x4ffe89b6baf118,0x116ec3d5c592528,0x550a3fc8ec56de]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_3 : LevelNA s31_T 7 s31_d_7_3 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 1586 [0x35f4c36ff0c1d0d39983d0dff0c4f4c0,0x88f4c001c0b5f4c19950d3386f4cd0d8,0x9ff4c9968f4cd0dd0d338826f001c688,0x4c300050d50d8f4c339985afd0d63639,0x98505c3099bf4c088205c300050d3baf,0x505c101c105c35d35d101c4bdf4c0309,0xf4c92d69999935d35d705c101c35d0d9,0x5cced9992d705c201c92d0405c201ce,0x31d9929f1a805c364c301ce2f905c998,0x5c31d888b05c301c31d13905ca05cd1d,0x839f015c45fe05c99d05c99c05c188f0,0x9b31d64d9964d6afb64c64d36f39115c,0x36fc64c805c631dd0dac4c401c9931d6,0xc116af53d14a88615c31d886af0e31d3,0x815c034d715cb4d515c39415c99393d0,0x5cd0dd1d31d31d9985f9936f994b001c,0x8af0d0d8a15c31dd0d46f601c31d0d90,0x5cb3f3d15c584c701ce5d997af35d46f,0x84c85db3f03d901c584c6801c88888e1,0x888889af85d9ab10c6af8f4c6f0cb3f6,0xd03de25cb01cd25ca01ce5dc25c85d88,0x4c6cddd01c035cc01ce5df25c85d9a85,0xa2d56fa2d3632d88135ccb685d89afbf,0x4d001c0aff15ce5d76f32d88435c6a2d,0xc94d025c9a688882b435c6a4da4dbafa,0x35c694d26fdc4c884c94de35c612dd35,0x12d245c66d66dec4c9a688f35c12d1b5,0xd1b66f666dcaf66ddf4c125c984c66d6,0xca84c9a645c9a632df2f545c68345c12,0xc3c3d332b2b3ba35c32d6ef4cfc4c225,0x3b2b76f6c3dc3db25cc3d0d4c325cb84,0x3d36945c661a6845c603f03d64d1b2b,0x5c9a69a9a03f1805c1a603dc84c1a85d,0x155c10f1aa45c31d9988888b45c30b84,0x10c136f3996eaf6ef0cd84c999963888,0xd0d888880b355cde4c8945c6011c9af3,0x15c36999968338b55cd0d831aaaf1d0d,0xc99e55cb1dfaf699555c99b45c56f994,0x5c5edc45cbafd0d2d4ceed31d131df55,0x4c643d465cb1d43d668881bfaf6d0d65,0x1d62b755c22fd45cabd615c5af3d4cf8,0x5ccaf4d4c1a8765c99665c43d3b065cb,0xbd715c105c12d094c690c88965c32ff4,0x5c1a64b19969985b2b1be55c62b855cc,0xc43d265c996f2f995d4c43d194c399e6,0xc6d4cfed294c075c333a55c38331bc65,0x4d0b5b1b2bf55c642f055cb25cd0d815,0x75cd1dd1d31d31d18d1d175cd1d31d66,0xd1db3f03f603d394c8375cd1d31dd1d2,0x1dd1d88675cd1d575cd1d8d1db10c2b1,0x575c2b1b75cb05c1a6bb4c494c8975cd,0xd1d011c69ad6ef0ca5f88888e75c385b,0xcd1dd1d88585c8d1dd1d485cd1deb2b1,0xdb85c3a85c8d1d675c1d0d36d0d8885,0x5c1905c10f8e85c99e9f694c338c85cd,0x295cc75cc01c195cd1d510cc05c31d09,0x1d585cd01c1d0d3995cd0d88888395c3,0xc996618338b95cd0da95c3295c35ad8d,0x5ca2d990f4c99f9f9986d9999f399e65,0x991a5c9986d994bd0a5c998e95cb1dd9,0xca2d775c4bd46f4bdd05c4bd275c2a5c,0x84a5cb1db1d3a5c4bd6995b6b3b6be75,0xdeb4ceedeed31d131d131d131d31d188,0x61d0d0bfd0d6bf75ca4d875cd0d3af5e,0xd1dea5c1da5c66ca5cd0d8883b4bd95c,0xcd1d085cd1dabdd1d43d43d994c3fa5c,0xc3b5cd1d2b5cb1d43d86b8a5cb1dc85,0xf4c22ffb4cabdd5f284cd1d4b5cd1d93,0x1db1d643d4b595cabda15cabdf05c2b2,0xb5cd3f2b19b5c99865c888ab9a5cabdb,0x6d975ccbd015c32f0c4ca9f3bb5cd3fa,0xd8db5cb65c5b9b4b6b3b795c185c66d6,0xf12d12dcbd90f384c81c5cd3f8fb5ccb,0xbe95c612d3b885ccbd7afcbd375c2b4a,0xcd0d6c5c31bf313838bb4b3bba5ccbd5,0x7b5cd0d6a5c3895c3985cc3d3d0d34f4,0xedd0da0f95f9c5c38c5c3d0d37c5c3ab,0xc3da75cd0d115cd0d475c42f1c4cfedf,0xd6f0c6b2b5b3bca5cd0d6bf95c63385c,0x6f9939ac5caaf06d09af50da45c13985,0x611ce45c63976dc45cbaf56d16db45c5,0x5c2bff2fc90c5903ff45ccaf711c5999,0x5c99911cf25ccc5ce85c3bf95d055cb2,0x5bf99994bf911cdc5c0390790c911cf8,0xbfdc5c2d5c395ca9d80d5c0b095c3bf,0x5bfded99795c8ad4bf5d5c695c83d5c,0x87d5c306d5c155c035c050d308895c,0x5c08ad5c309d5c67d5ad255c3607d4c3,0x5cc95c7d5cddd9d5ca95c990b255c035,0x5c505cd9655c01555c01b8d5c99afdad,0x6385d08d4c30a55c09969955c605c085,0xdd5c50dcd5cc55c099cd5c30990ac5c6,0x99399999f95c0e95cd9d95c159e65c,0x11ca9d113d0a5c99a11c135c8af99a9d,0x91d5c9999335c0399999fd5c91ded5ca,0xc791a5c3e5c992e5c991e5ca20c0e5c9,0xc0120d0e5cc11ca9d45d85e5c2a5c4e5,0xf20d7e5cc11c16961d3a5cfafc11c435,0x11c1e4c01d4a5c66f1e5c7986dd11c96,0x95a5ce55cf11c35ddbaaf11ced5c01df,0x21cfd5c06a5c009e5caaf11c7e5cd96,0xc96f06900d7a5cf55c021c76f07a2e5c,0xcd4daa5c935c1af40d1ae5c7a9e5c021,0xba5c165c221c35d221c8add4d221cbe5,0x1c321c120d265c118ce5c221c7e5cd91,0x21c20d691a35c92d7e4c321cded40d32,0xca5c365c421cdaf8e4c421c000bce5c3,0x45c711cb20c865c686bf421c96f01a5d,0xc995d5c9999145c03950d99b20cfe5c2,0x1c6999b5c0996990f5c999f0cb20cae5,0x6fe930f5c345c9e4c43d996a6abb5c52,0xb5c6a1f5cb65c1f5c12dc2dcb5c445c0,0x8b1e5c99965c35dd9b20c881f5cb20cd,0xf5c12d9f5ceb5c87f5c12d884f5cb20c,0xcdbaa6ac65c12dd92c5c35d1c5c2f5ca,0xa69d9705c721c7a4c721c4f5c721c721,0x21c5f5c35d3c5c35d35d7bf721cce5ca,0x2b9e5c0d986fd65c821c821c8a4cc2d8,0x92ddf5c6999cf5cc90cf65c307bf821c,0x69745c2af921c9a4ce9921c921c07a0e,0xc7c5c8bff4f6c5c81b7bf921cee5c7a0,0x6d506cced406c075c306c05f9c5c8106,0x21cae0c888806ca21c706c1ae0c606c5,0x6c6c4c18a0c4c4c1b706cb21c88c06ca,0x6c016c0f06cae0c9c4ce06c7c4c0bb0,0xc5b701c906cb10c8506c6f0c806c88b7,0xf0c03da06c88888889bf6f0caa4c8f06,0x9516c56d4b7bb06cabfd11c9939916c3,0x5a816c2bfe06c716c711cd06c99c06c3,0xf1aadf85ddd0c6a30d40db16c798a0b1,0x16ccd0c295d77dd16c76d16dc16c1a12,0x126ca2db5dbc4c6026c06df16c50d00e,0xc3d41dec4c66dbbfdc4c94de7d0afa4d,0x790c0d4c]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_4 : List (List Nat) := decSt W_tab 473 [0x50293fec375303,0x50293d7bcaac93,0x4ffe20d350b54f,0x50293d7bc41207,0x50293d7bcae5da,0x50293d7bc3bcfa,0x2b62a2169e99,0x4ffe20d350ee96,0x50293d7bc411bc,0x50293d7bcae5a1,0x4ffe20d350ee76,0x116ebd478ef2286,0x50293d7bc3d884,0x4ffe20d383d7f4,0x50293d7bfdceff,0x4ffe20d383d7d4,0x116ebd479220be4,0x50293d7cb2b4ae,0x2b62a2171bfc,0x4ffe20e02159f1,0x116ebd485bf8e01,0x4ffe20d3e6cee8,0xc743e13c65df8e,0x5157b475f61129,0x50293e38fe0957,0x3e2cfe4de94094d,0x5159fb1fdfa889,0x3ea36cdc8f466a7,0x50293e38fe4819,0x50293e38fe8a9d,0x50293db488eea0,0x516c3c753d65e6,0x50293d7bc43e14,0x50293d7bc3be63,0x4ffe20d43f915e,0x116ebd479ddc56e,0x50293e38fe40b5,0x5156cb53a7acb0,0x51577a240365ab,0x57249368d4fd59,0x5156cb53a7ac81,0x5156cb53a7b036,0x5156cb537eb8fe,0x34416e85d14ccd3,0x51577a244b1670,0x572493691cae1e,0x5156cb53ef5d46,0x5156cb53ef60fb,0x5156cb537eb93f,0x34416e8e18a68d0,0x50293e39011e3a,0x50293e3eb9f863,0x3193cf281c1d9953,0x502a03a1da0252,0x50293e38fe094c,0x2b62a27d04e9,0x2b62a27d089e,0x50293e38fe09a4,0x2b62a20c60e2,0x2b4c09fcc513,0x50293e38fe094d,0x96f65d2527ab,0x5995ac78bcb678,0x51577a23e4ac37,0x51577a23e4afec,0x5156b3fe34d13d,0x516c3c753ce518,0x34559e71dc94419,0x57249368b643e5,0x57249368b6479a,0x57247c136221bf,0x5156cb5388f32e,0x51598694f7d7c4,0x5156cb5388fffa,0x5156b3fe34da1f,0x50293d7bc3c67e,0x34416e82450257f,0x5156b3fe3bb38c,0x50293d7bca9feb,0x34416e82456feec,0x343ebcb7bdd0d49,0x116ebd478efc8d0,0x34d578b49c895c0,0x3e4ea38779e93c6,0x51d7fe50252190,0x51d7fec7fd40fb,0x2b634c5a7248,0x51d7fe17608e84,0x51d7fe17676269,0x51d7db0e0268ee,0x502931c160deba,0x51d7fe1760afc1,0x51d7fe176189c7,0x2c4bc4a27245,0x2c4bc4e34f28,0x177b8f9dbd,0x51d805c7629408,0x51d7fe176070f4,0x2c4bc483b8d1,0x2c4bc483bc86,0x51d7fe176070fa,0x2c4bb18d43db,0x51d7fe1760713a,0x2b629bbda287,0x245b63b878f53,0x5029403e36fcb9,0x50293d7bc6d55e,0x2b62a394f416,0x573a1bdfbe579e,0x573a1bdfbe5b53,0xe2516bb32f6f568,0x3e33b7814c69021,0x3e33b77dc01dfb3,0x3e33b77dc01fd15,0x3e3105b338ed9cf,0x50293d800b9038,0x50293db4886ef8,0x502945580bcd4a,0x50293db4886d7d,0x50293db4888adf,0x50293db48f5ec4,0x50293d68de736c,0x4ffe89b6baf2f1,0x116ec3d5c592701,0x50293d7bc3bd98,0x50293d7bc3bdfa,0x50293d7bc41af9,0x50293d7bcaeede,0x4ffe20d350f7b3,0x50293d7bc3da5d,0x116ebd4792575f2,0x50293d7c0138f0,0x4ffe20d38741c5,0x116ebd4792575d5,0x4ffe20e024c3e2,0x50293d7bc595b9,0x4ffe20d6ba8a78,0xc743e13c69497f,0x50293db8a0759b,0x502c849d8d4de4,0x3e2cfe4de4c588d,0x3e2cfe4de23650a,0x3e2cfcdc19e2d7f,0x502c849d6e9470,0x50293d7bc3bdab,0x560c8e07f9215a,0x3e2cfcd88d9862b,0x50293d7d2d970c,0x50293db5f24762,0x516c3c76a6bea8,0x50293d7d2d96d6,0x50293d7bc3be68,0x4ffe236fe48fd0,0x116ebd71582c3e0,0x50293d818d5399,0x50293db4897581,0x50293d7bc4c4f5,0x4ffe20d538c717,0x516c3cae01d3f3,0x50293db488ac21,0x50293db4886daf,0x50293d695267de,0x4ffe89b72ee763,0x116ec3d5ccd1b73,0x516c3c753d2367,0x516c3c753ce4f5,0x4ffe20d3c4abd5,0x50293d7bc3be03,0x50293d80348784,0x50293d7bc3c740,0x50293d80348789,0x50293d7bc3c65b,0x4ffe20d3c4b4b7,0x116ebd47962e8c7,0x50293d7bc3be6a,0x50293d7bc6de9b,0x50293d7bcb4b94,0x116ebd478ef8825,0x4ffe20d3c4abd2,0xc743e212a7f021,0x50293db48b9105,0x50293db488a4bd,0x50293d6944c01a,0x4ffe89b7213f9f,0x50293d7c30faed,0x50293d7bc3c6d6,0x50293d7c31042a,0x4ffe20d3b70cf3,0x50293db7ccd123,0x503771d595dfb6,0x50293f5b243a99,0x50293f5b4d2e33,0x50293db4886e7d,0x50293db488cd63,0x50293db48fa148,0x50293d68deb5f0,0x4ffe89b6bb3575,0x116ec3d5c596985,0x50293db48ac03c,0x50293f5c2e7e21,0x5029456af80825,0x50293f5b4d2e04,0x50293f5b4d31b9,0x50293f5b243a81,0x50293db4886e8e,0x500196d842e3ce,0x116ef4a7de117de,0x50293db8e4bc6f,0x50293f54d66c4e,0x50293db4895d81,0x50293db4886efe,0x50293d6a9a223e,0x4ffe89b876a1c3,0x116ec3d5e14d5d3,0x50294378ab4f9e,0x5029483a0954c5,0x12cea8f14e7b222d,0x7eda91e3fd44907,0x50293db592b10b,0x50293db592b4c0,0x50293db4886f00,0x50293f54d57c38,0x4ffe8ba2b1fbbd,0x116ec3f48502fcd,0x50293db4886e3f,0x12cea9b73a7ac2b4,0x12ce3d5e16f6a6ed,0x12ce3d5e16cdb36a,0x12ce3d46fa487bdf,0x550a3fc90b1048,0x5995094fdea2cb,0x502a03a1925192,0x502a03a1925547,0x502a03a1695e0f,0x50293db4886db0,0x516c3cae01952c,0x11859f0539fc93c,0x50293db4886daa,0x7ed3d8b084fcdc7,0x7ed3d8b0826da44]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_4 : LevelNA s31_T 7 s31_d_7_4 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 465 [0x4ca7f226c9999399d4c916c17d4c67d0,0x2d026c8a0cdd4ca7f2c4c326ccd4c0bd,0xbf0e4c1169cbfed4c8dbfa7f8a0ccbfd,0x6f61dfbf997913d8a3e4c0ebf1e4cd9d,0x6c5e4cba0c3c4c4e4ca16c00d82d01da,0xd926c8926cba0c4b8a0c4b126cba0c82,0x26c06fc2de0d99998e4ca5da26c1afd4,0x31c6a2fdd0c031cfd0c29999c26c5a8b,0x52f8f26c860c80cf2ba660c0e99adf81,0xf6d1dc60cd1d8236cb60c2b0cf21331c,0x6c2431cb7f1a228436ce60c1be26c262,0xc0b1b036c23f60cc7f1cf531c0b1bf2,0xb336c9bd10b036cc6dba0b0cf791cf17,0xd631c0fd0fdd0d631cdf0c736c03ad31,0x31c888836c631cdf0cc10c3736cd9f7c,0x9a9ae36c9a36ea4c8c36c390b8836c06,0x5be36cd0dd36c39ad13ffa4c888882cf,0xc9ad9add0d2bca4c88888646c313f7cd,0xc9ad1d3d0dd0dc36cd0dd1d30fdabf16,0x88056cd1df46cd0d85cf3631c39adc46,0x931c2cf0695b5cf69392a5be36c356c3,0x31c046c01088656c931cb6f0796b646c,0xb246c59308956ca31cb6f040d6b746ca,0x56c07b946cb31c35dd92b4c6ab31c6ad,0xd3b4c59c31cd1d394cf38b56cb31c1b6,0x6c33cf0000bb56cc31c1b756c0346c92,0x56c6d31cee4ca4f8c56c30c6f0e96bb4,0x2cf66e31c0b180b8e56c166c22b0c88e,0x5980b8b6fee0c79456c0d9169390b888,0x8205c366c8a826f1af4c319f4cc56c6a,0xaf00466c2a995a69b0d399908a19930d,0x2d701c03d566c041cd15c566cb0db0d8,0x441ca2db5d341ce15c241c6666c031cf,0xdbbf28d025c94de7d541cf15ca4d766c,0xcca1ba32841c325cc3d41d741c125c66,0x1c966cb41cb5d33a41cc25c1113ca866,0x5cb66c341de41cbbf3e7dd41c3a66cc4,0x41dbbfd66ce7dc66cb5df25ccacabad2,0x78f035ccdd]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_5 : List (List Nat) := decSt W_tab 473 [0x50293db4886d5e,0x50293db4886e16,0x502942ce5d3deb,0x50293db4886d75,0x50293db4886d6d,0x50293db48f4a71,0x50293d68de5f19,0x4ffe89b6bade9e,0x116ec3d5c5912ae,0x50293db488769b,0x50293db4887753,0x502942ce5d3df0,0x50293db48876b2,0x553550b71b37bf,0x50293db48876aa,0xae12b35b0dc2d4a,0x2b62a2356116,0x50293db48876a3,0x2b62a20c69de,0x50293db4887692,0x2b4b85873253,0x50293db488768d,0x96f5d8af94eb,0x50293db48f5010,0x2b62a213434b,0x50293db48f4fff,0x2b4b858e0bc0,0x96f5d8b66e58,0x50293db4886e24,0x50293db489e80f,0x50293db4886e25,0x50293db4886e26,0x116ec3d5c593d2d,0x50293d68de8a56,0x50293d6b9a2bd9,0x50293d68de8a57,0x50293d68de8a58,0x44b1736b6c47297b,0x50293d68de8982,0x96f58d05a7e0,0x50293db488be96,0x116ec3d5c591dc4,0x4ffe89b7510acd,0x192d740815268d58,0x4ffe89b6bae9af,0x6c41dae2080d,0x50293db488d874,0x502942e798370f,0x116ec3d5d1f0a0b,0x116f5d8b484d66e,0x122f846195bf1b33,0x5997ace3b526dd,0x50293d7bc570c5,0x550a3fc8ec56d4,0x550a3fc8ec5a89,0x550a28739834ae,0x50293d7bc3be71,0xa1aa91508f3802e,0x5995094fde922f,0x5995b7b4fc3cc1,0x7eda9e42bb5301a,0x7eda91e06055520,0x60a5cff346f889,0x516c3c753ce4bb,0x50293d7bc3c7af,0x60a5cff346f88e,0x516c3c753cedf8,0x502a03a173a50b,0x50293d7bc3c65c,0x516c3c753cedd8,0x11859f01adb21e8,0x5a6c5df62f5764,0x30f0809079ee,0x50293d7bca9fc9,0x516c3c7543c745,0x50293d7bc3bda6,0x50293d7bc3bd40,0x2b62a2169edf,0x4ffe20d35155ee,0x516c3c753d35dc,0x516c3c753ce4ec,0x36bb4ef69c97e1a,0x59295e8b1f252e,0x50293d7bc3bdf0,0x50293d7bc46e1e,0x4ffe20d3514ad8,0x50293fec3752f9,0x2b62a36892de,0x2b4dbd360ec0,0x50293d7bc3be05,0x50293d7bc3c742,0x7ed3d73b2dcfb65,0x6d72922848e3f08,0x6d72922848e3f17,0x4ffe20d350be6c,0x116ebd478eef27c,0x55353961a85c40,0x50293d7bcae016,0x4ffe20d350e8eb,0x116ebd478ef1cfb,0x50293f745f338e,0x50293d7bc59792,0x2b62a327b5f6,0x553550b6fc81fb,0xa6a3b5ce4cc61d0,0xae196c8ae91b460,0x50293d7bcad14e,0x4ffe20d350da23,0x50293d7cc3c659,0x50293fd94b181e,0x5c4600704ed4ce,0x4ffe20dfff3687,0x116ebd4859d6a97,0x50293d7bc3c646,0x50293d7bc40e0a,0x4ffe20d361bfc5,0x4ffe20d3e6d821,0xc743e13c43bc24,0x50293d7bc427e8,0x116ebd479b4d75f,0x6b3efa8940ad9c,0x6d72922848e4854,0x3b3c62969d705,0x50293d7bc40c40,0x50293d7bc3fd78,0x4ffe20d361d021,0x116ebd479000431,0x55353961a8657d,0x553550b6fc7e6c,0x50293d7bdbf1cb,0x4ffe20d361faa0,0x116ebd479002eb0,0x50293d7bc59797,0x553550b80d9996,0x2b62a327b5fb,0x7500d078e99d70,0x553550b6fc8b38,0x55353961a8655d,0xa6a3b5ce4cc6b0d,0x50293d7e236fab,0x6b54830048c155,0xae196c8ae91bd9d,0x50293d7bdbe303,0x4ffe20d361ebd8,0x116ebd479001fe8,0x2b62a217253e,0x2b62a35e550b,0x502fe307bb9d7a,0x31f0d8ba593b,0xae12b1e5b695ae8,0x50293d7bdbb123,0x2b4b4cda6ce4,0x96f5a002cf7c,0x50293d7bc3c652,0x50293d7bc3c659,0x116ebd478fff390,0x4ffe20d361bffd,0x4ffe20d3edac03,0x4ffe20d361bfd1,0x4ffe20d361bfd8,0x192d7407dc61e604,0x4ffe20d361bf7b,0x6bd8f788ddd9,0x5969f7f6905868,0x116ebd4799cf1c8,0x122f84615cfa73df,0x50293d7bca9fb3,0x50293d7c60c60f,0x50293d7bca9fc6,0x116ebd485a7adf5,0x4ffe20e0097a2a,0x4ffe21f576d95e,0x4ffe20e0097a3d,0x6bd90430983e,0x116ebd478ef6158,0x50293d7bc3bd8c,0x116ebd4798502f4,0x50293d7bc58518,0x116ebd478ef7784,0x50293d7bc586f1,0x122f5944b4875ba9,0x33c2fe00a3ff,0x4ffe20d3e6cf29,0xc743e13c58b747,0x4ffe20d3e6cf3c,0x4ffe20d3521f53,0x4ffe20d938ed83,0xc743e251bb5efb,0x4ffe20d69bd0ff,0x34f200c1c2d9,0x1128f93922087f,0xc743e13c58cd73,0x4ffe20d69f3af0,0x34fda83f57ba,0xc743e13c58da62,0x4ffe20d353cdd4,0x4ffe20d4169a12,0xc743e13d8ee075,0xc743e2aa09c6f9,0x2b62a2169e8a,0x50293d7bc3bd97,0x50293d7bc3bd8d,0x2b62a416addc,0x96f59ff20b61,0x116ebd478f067b6,0x116ebd478f0553c,0x96f9520e59e3,0x4ffe7e0f3dee26,0x66228a3f2210717,0x5e1fbadd7678fa,0x65fa2f96caf88f3,0x65f620c9a1681cb,0x65f620c54bb289c,0x66228a3bfab1a5c,0x5e1fbaab008c3f,0x4ffe20d350a0b5,0x5003c5f425641a,0x59294a4a48266b,0x2b4e5ae6a3d9,0x5929473c24009c,0x4ffe20d350a018,0x4fe875727958ab,0x4fe877c361698f,0x6bd59e7525157d,0x6beb26ec2d2936,0x4fe8757278c302,0x6bd59e75251b0a,0x6beb26ec2d2ec3,0x4fe875856bd1bf,0x4ffe7e0fccba07,0x4ffe21e8d95398,0x4ffe7e0fcca202,0x4ffe21e8e3951d,0x4ffe20d35ae13d,0x4fe8767b62c2bb,0xc743e245281526,0x7556daffb5ca26,0x4fe8757278e444,0xc743e13c3e36af,0x9f3c24b2cdd87d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_5 : LevelNA s31_T 7 s31_d_7_5 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 627 [0x535cf3d435c11335c66b9d235c6135c3,0xf66cb5d32dbab9d32de66c76f366fd6f,0x2d8376c6b0c7cf1ba98d6b0c176c32d8,0xba8cfe2d9b0c7cfcaba7bbae2d85bbaa,0xce2d376c2bae2d051c6bf20cbae2da2d,0x1a4d9cfbb0c8476c3bae6dbb0c9cf051,0x4d1776c84deb0c7cfca1835c184d884d,0xf151c84d376c2184d935c5b130c184da,0x35ca2f85de6f0c0c1b476c3170fdafe6,0xdd35c976c93d3c3d78fd01c3fbf2d9ac,0xf3ca045c393d2c0ce41c88a76c741c94,0x393d66d245cc3d39a145c93d3c0c0b8c,0x3d76c351c93d0b9cf3293d445c4b630c,0x39086c0d5cf76c5bf998883bf33e76c6,0xc82da6f8286cb0db0d69186c8a1d5c00,0x86c102a486c05c0c286c451cc66c02d5,0x86c0d66c651c4d5c551c551c3d5c5a64,0x686c0e0d30d05d5c586c2a586c8651c3,0x82d0ba851c92d9d5c07d5c8ddd6d5c39,0xd786c0a51cad5c67d22b0d786c92da8d,0x99998b4c00786c699939e0d35db51ce0,0xc2e5c01e5cd90e5c199fd5c2aed5ce0d,0x6c26c0ca2f886cb9d6b9ddd5c3e5c6c0,0x2d6e5c05e5c04e5c030da86c08886c98,0xe5c11d01db86ce2d7916dba96f07e5c5,0xb0d82d82db0df6f9982de86c8a8c86c9,0x8a8ab0df86c3ba8d82d00eb0de66cf6f,0x6c6c0c8196c2ba2b6c0c7aaa20d8f86c,0x92d92d82da6f696c82d880b196c8a839,0x2db0d796c92da8d82d0f66c92db0db0d,0xcfb0d896c92da8d82d06cf92db0d92d9,0xa8d82d079b0d996c92db0d92d92d6986,0xc376c61d98daa8796cb96cb0da96c92d,0x1cacf0bf51c30d88a161c161c61d8f51,0x61cbaacf261c361c000d8a476c261c26,0xe2daa8d96ce2d9cf00de6d561cbab0d4,0xd00daabcfbcf00d8661c1a6ce2d8f96c,0x40dae5c76d13a6c7a2a6c0b661cacf11,0xc84dd4dbe5c4a6c84de6fa5d70f961c1,0xa61cacf11d030dc61c6bfa5d8a61c5a6,0x1c99e61c32a9999e98fe5cd61c95d30b,0xf61c4a6cb86c2f61cd9f61c2226a6c52,0x171c3f5c071c2f5c8a6c93d1f5c87a6c,0x271c8371c7f5c271c22286f5cc2d5f5c,0x6c035d8f5c235d2289a6c8271cf96c28,0x289f5caa6c93dba6ce0d35db51ce0d0a,0x3d8ca6c571c2b1a6c2571c571caf5c22,0xc0671c0bbbd76c09988ea6c611cda6c9,0x8bf323cb41d2a6c638ef5c0f4f10ea6,0x8106c005f00b6c0671cd86c1b6c0e76c,0xb0b80b888add6a6c32b6c41d3a6c333,0xa3b6cddd330a21d3b6cd6d21d5ad3d6d,0x244b6c1b1f44fa0bc3f3]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_6 : List (List Nat) := decSt W_tab 473 [0x5218802d845bd9,0x521883092bbb6f,0x5218802d7d9889,0x4ffe20d350afef,0x4a9fe0ed92d067b,0x5218802d8e9d5e,0x4ffe20d35ae0d3,0x4a9fe0ed937375f,0x62c0008359cd75,0xc743e13c3d72d5,0x4ffe7e0f6a1ba7,0x4ffe20d65425bf,0x4fe87b03f145ae,0x5a975723ad4a61,0x5a975723ad4fe5,0x4ffe20d350a026,0x4ffe7e0f3dba6a,0x4ffe20d431ffc0,0x4fe875734ea9ff,0x4fe87712c49993,0x4ffe7e0f73f78d,0x4ffe7e0f3d5886,0x4ffe7e0f3d461a,0x4ffe7e0f69a742,0x4ffdfde9a1be3b,0xc7f024f49f9aac,0x5156b430aadb27,0x5069d79e165c7a,0x52842ab31bef45,0x5069d71352023d,0x5069d71351efd1,0x5069d6ce22f7ca,0x4ffe7e0f69a752,0x18e479d7ecd2dcb,0x50026898c8b554,0x4ffe802daa7121,0x2b4b7f3882d3,0x4ffe7e0f69a757,0x2b4b7f387067,0x4ffe7e0f69a754,0x2b4b3a097860,0x6c363390c5a1,0x52842a80a5fd06,0x52842a80a5ea9a,0x5069d6e0dc0e2a,0x4ffe20d37d10eb,0x18e474042e09764,0x5069d6e0ed39b7,0x4ffe20d35b075f,0x18e474042be8dd8,0x52da40a28f9edc,0xc743e18e3ca471,0x4fff67250cfa11,0x4fff6725439921,0x51d7e779022f31,0x2b4bfd5f607e,0x51d7e6c8655f3e,0x51d7e6c8654cd2,0x4ffe20d37d0080,0x4ffe20d3874ec3,0x4ffe20d37d1109,0x4fe875d7859faa,0x4fe875d763961e,0x4fe875c4778974,0x4ffe20e01a8d7c,0x4ffe20e0173d69,0x62c00c3dbcc37a,0x4fe87572966b07,0xc743e13c5bbd72,0x4ffe213216c051,0x52da4c5cc64bea,0x4ffe20d37d10f9,0x4fe875c495edef,0xc743e18e5b405a,0x9f3a3b8a51cec1,0x4fe88d137279ef,0xc743f8dd37cc5a,0x4fe87575e1780f,0xc743e13fa6ca7a,0x3b3aed41c8e5b,0x4ffe20dffa344a,0x4fe88cd4ad8fbc,0xc743f89e72e227,0x236f8fd8de0c3780,0x9f3a3b4b6e2b15,0x3b3aed448ef83,0x4fe92455c66e64,0xc744901f8bc0cf,0x610105236a94e70,0x5a009be274d84e,0x4fe875c4776be4,0x9f3ad2cc8709bd,0x4fff7e74a1ab2b,0x4ffe7e102c385e,0x57247c45d813ff,0x5156b430b19c94,0x5156b3eb4f6f80,0x343ec28b7c9a589,0x52842b3de03186,0x5069d79e1d1de7,0x5069d6cdf696d3,0x18e489de36b97e4,0x4ffe7e0ffc6d30,0x4ffe7e0f3d5e11,0x4ffe7e0f3d4633,0x4ffe7e0f73e515,0x4ffe7e1c1161aa,0x4ffdfde9abfc0e,0xc7f024f4a9d87f,0x3e2cfcdbb4f6f37,0x3e2cfcd75f41b8c,0x3e59664e0e407c8,0x3e2d007d4c1ad46,0x3e2d007d49c2933,0x3e37d6ee82a857f,0x3e37c11411a20d4,0x3e2cfcd88d99324,0x4ffe81c7a8a9a5,0x4ffe7e11f24293,0x4ffe7e0fd6dfde,0x4ffe7e0fd6e562,0x4ffe7e0f3d4696,0x4ffdff054ccfd3,0xc7f026104aac44,0x4ffe248bbc082a,0xc74ac0faa7efcc,0x4ffe20d3ea4efb,0x4ffe20d350b02f,0xc743e2580a1f1d,0x4ffe20d35ae113,0xc743e258145001,0xc743e13c3de915,0x4ffe7e0fa3aabf,0x4ffe7e0fa3b043,0x4ffdfea6afa98c,0x5069d6e1493ba3,0x1143287700c7e03d,0x5cf2445b0564dc,0x52842ab31bd749,0x52842ab31bdccd,0x52842ab322b0b2,0x52842a6dc0839e,0x4ffe7e0f3d469e,0x570ec1fbab7d0f7,0xd35f4397eb9e033,0xd35f439395e8c88,0x5069d71352005d,0x5069d71358d442,0x5069d6cdf6a72e,0x4ffe7e0f3d56b6,0x18e479d7ea0dd2f,0x5069d713630526,0x18e479d7eab0e13,0x5069d6da9e5a2f,0x4ffe7e1be509b7,0x18e479d8b489030,0x18e471d58e3463c,0x4ffe7e0f3e46d6,0xc7f024f47d9884,0x506cfb382b0ad4,0x194156593ce1d6b,0x20a36baf5f58efd6,0x4ffe7e1317d989,0x500b492d7104b2,0x50026898c8a2dc,0x50026898cf76c1,0x500268536d49ad,0x4ffe7e0f3d4723,0xcf2c7d16f1c2ae,0x4ffe854da4f46c,0x4ffe7e10f5a2f2,0x4ffe7e10f5a876,0xc7f02822211c38,0x500b6c23e9c355,0x4ffe802daa5925,0x4ffe802daa5ea9,0x4ffe802db1328e,0xc7f40f2c05c073,0x114061dfa8bd556d,0x114061dfa8bd5af1,0x114061df636201c2,0x4ffe7e0f3d56a6,0x2b4b7f3880f3,0x2b4b7f3f54d8,0x4ffe7e0f3d56b8,0x2b4b39dd27c4,0x4ffe7e0f3d56a7,0x6c3633647505,0x4ffe7e0f3d7d71,0x4ffe7e1be5041f,0xc7f024f47d7af4,0x4ffe7e0fadee16,0x2b4b7f387061,0xae12b1e8ddf4978,0x2b4b7f4985bc,0x4ffe7e0f47878b,0x6c36336ea5e9,0x4ffe7e1be509b9,0x2b4b4684dac5,0x6c36400c2806,0x4ffe7e0f3d46d0,0x4ffe7e0f3d46d1,0xc7f024f47d9c36,0x4ffdfde97fc07e,0x4ffdfde97fc07f,0x4ffdfde97fbfb4,0x6bb60da6de12,0x4ffe7e0f3da9c9,0x5007a4d6327e62,0xc7f024f535d018,0xc7f026624a55f9,0xd8d8ca8f929ec9,0xd38bad0a44e78c4,0xd3634c6f6f93359,0x5cf244288f7821,0x5cf24428964c06,0x52842a80a5fb26,0x52842a80accf0b,0x52842a80a5ea94,0x52842a80b6ffef,0x5069dab8d7ec6c,0x506b631f89bdd2,0x5069d6e0dc0e24,0x506b631f89d3f7,0x5069d6e10bcc57,0x18e474042dd2084,0x4ffe20e0171c28,0x18e47404f7aa2a1,0x4ffe20d350b09e,0x52da40a2634e40,0xc743e13c5bb435,0x506cfb05b51895,0x194150857e18704,0x506b631f90973b,0x191236011c6c418,0x18e474042be82c2,0x50705970022723,0x506b631f9ad8c0,0x191236011d1059d,0x5069d6e1dc070f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_6 : LevelNA s31_T 7 s31_d_7_6 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 423 [0xb79f971c65f3b81b654c45b6c0cdb2f0,0x11d84c182ed0b899f5084c971c110b80,0x1c99d99db71c11a5f3cd80b8e84ca71c,0x59b6cb5f58b6cd71c7b6cc71c6b6c1c7,0xb6ce71cab6c23f6b6c123fc5fe71c3ed,0x81cccf1b7b6c1ccfd5f081cefd994cb,0xccb6c21d1b8b6c1a0f281c4ed21dcb6c,0xcbb6c83a4c9b6cf94c3b0b6b6c888281,0x6c21d0b4c781c02ffa4cdb21d381b9a4,0xb4cfb6c1b4ceb6c21d781c0c6c21d8eb,0x919039a0ddcf791c6c895988888881c3,0xc70e29db6c191c297b4c091c1bf97f9f,0x50c57553c6c429b9293c6c191c291c6,0xc6c291c29dcf70e295b6c298b4c4b6c5,0xb22f700c5ed504f18df1494c6c69294,0x5afd7d0b0b88816fe7f30b62f3a152f5,0x15c391c88415c599d636f17ed605cb1d,0xd7d4cd945c5c6c8af00846f5c6c721d8,0x3d23db55c491c38955cb1d755c18555c,0xc914f665cc98265c90d065c90d0bfaf2,0x75c80b88872f50b20f6c6c075c33f65c,0x8d7c6c8b85c3985c18685c3d7df7f0b2,0x5cd5cdc71cecf440c440c8c6c51a78d7,0xc0a1a7b6c88d88dfcf691c0b8c6c11a,0xbecf31a8b6c79d79dcc6c440cac6c44,0xa5c891c44f23f5aed0bd95c92f791c8,0xd2a5cdc6c891c040c23f7c6c15c6c23f,0xc6c153a5ca91c50f23f26d140cec6c78,0x7a5cb91c08fdc6c6a5cfc6ca91c240c8,0xa5c240ccdfccf8a5cb91c540c4becf35,0x5cc91c54f21d0d6c240c240cac6c0a19,0xb2b5c1d6c0b0bda5c3c91c82bfcf31ca,0xd6c540ccc6c30acb6c8b5c540cedf1b0,0x2d3d6c8c5c2d6c7c5cfdf1bf64f540c0,0xb8923dfcf33f88c6c797c6c07f591a05,0xec6c4e5c80bb94dc6cfd5c19a98989e]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_7 : List (List Nat) := decSt W_tab 473 [0x5069d93e6358d4,0x18e4740624ef7e5,0x506cfb05b51e19,0x194150857ebb7e8,0x4ffe20e1d2df40,0x52da40af0b0141,0xc743f89e35710e,0xc743e13e175f55,0xc743e13c3eb62c,0x5c055b50d3a364,0x60ffaa6d5a3f67e,0x55cbe8e87defea,0xb807a905cf76311,0x5069d6e0dbfddf,0x4ffe20d350a047,0x18e474042bf2cbe,0xc743e13c3f3ee6,0x18e47404ffc532a,0x18e474536878cd7,0x18e5568bc4402dd,0x4fff6725cc0ec4,0x756c6376bddddf,0x4ffe20d5a60abc,0x4fe879c2415d23,0x4ffe20d35ae12e,0x4ffe224131fd0f,0x4fe876d3b12ab9,0xc743e29d767d24,0x7581ebedc5f198,0x4ffe20dff99ae3,0x4fe8757278c88d,0xc743e13c3e1af8,0x4feb1964eb4b46,0x9f3cc7dbabfccb,0x3e311a1854b2263,0x4fff67250cffa5,0x4fff67254386a9,0x4fff6731e1033e,0x4ffdfde9abfc4c,0x573a053b07056c,0x51d7e98ad88720,0x4fff672713c924,0x4ffe20d5578091,0x4ffe20d5578615,0x51d7e779021735,0x51d7e779021cb9,0x51d7e77908f09e,0x51d7e6b57fe614,0x4fff67250ce7df,0x432a3e96123ec03,0x500b78498e35ea,0x2b4bfd5f4882,0x4fff67250ce799,0x2b4bfd5f4e06,0x2b4bfd6621eb,0x2b4b39dd1761,0x6d1f493405f8,0x51d7e6c8655d5e,0x51d7e6c86c3143,0x4ffe20d350afe4,0x432a2a30f67b408,0x51d7e6c8654ccc,0x51d7e6c8766227,0x4ffe20d35ae0c8,0x432a2a30f71e4ec,0x4ffe20dff862e5,0xc743e13c3d5e82,0x3e3105b338ed293,0x3e3105b33c57175,0x3e2faafd2e21bb4,0x6bd8f777be2b,0x3e2faafd2b60286,0x3e2fab037a19218,0x4ffe20d350b078,0x4ffe20d379eef9,0x4ffe20e0176b8e,0x4fe87572969938,0x4ffe20d3874ebd,0xc743e1a1477b52,0x4ffe214502fb20,0x4fe875d78228ca,0xc743e1a1477b35,0x4fe88d267d5817,0x9f3a3b9d3e099c,0x75977464ce0551,0x4fe87572791d8b,0x4fe8758607a2cc,0x4fe88cd502d219,0x4fe875d7638b08,0xc744b316049b2b,0x9f3af5c2ffef35,0x4fe9474c3f16db,0x9f3af5c2ffc860,0x3e2d159cde03b3b,0x3e2cfc1ce9f81a0,0x4ffe219d2878cd,0x4ffe20d3799ad6,0x4ffe219d51632a,0x4fe8762fd090c8,0x4fe9ea622a4298,0x4ffe219ebea724,0x4ffe20d950d89f,0x75c28552de3250,0x4fe875856c2e21,0x52da4c5d337798,0x4fe9ea751d5155,0x4ffe219efc1a16,0x4ffe20d6cf0ba3,0x4ffe20d350b095,0x4ffe20d55b00a7,0x50022e1400692d,0x50022e0dfaeaca,0x50022e10dac48e,0x50022e0df971d7,0x2b4d7e22b60c,0x2b4b39dd2859,0x50022e0df998a2,0x4ffdfde97f9f18,0x50022e0e6a0947,0x50022e0e03a47b,0x2b4b39e7593d,0x4ffe20d350b05a,0x4ffe20d3799ab7,0x4ffe20d3530640,0x4ffe20d3c147ca,0x4ffe20d7cbab4d,0x4ffe20d95e8063,0x6d6fe05dc1b31e8,0x5aed78ffcd9945,0x6d6fe05dc1b31f7,0x4fe87572965ff1,0xc743e13c5bb25c,0x4ffe20d5244b72,0x52da4c5ccd1def,0x6101052367cfdd4,0xae16bac061ea740,0x5a009be274c052,0x4ffe20e0174dfe,0x4fe87572967ba8,0x4ffe20d3526583,0x4ffe22ac626f01,0x50027fa26883fe,0x4fe88d0d2a795c,0xc743f8d6efcbc7,0x9f3a3b83eb2ae1,0x4ffe20d416b038,0xc743e2aa32b32f,0x5aed78ffcdaf6a,0x6d6fe05dc441c54,0x3b3aed415cb05,0x52da4c5cc64a19,0x4ffe20d379d178,0x4fe875be2f65c6,0xc743e187f4b831,0xae12caaa0700ff8,0x4ffe20d5246197,0x5c05670b36afcf,0x52da4c5cf6084c,0x610105236a5e831,0x4ffe253639e8db,0x5a009be274d677,0xae16bac0647919d,0x4ffe212bb053d3,0x4fe875be2f817d,0xc743e187f4d3e8,0x2b4b4cc44490,0x2b4b4dc29846,0x2b4daa49ea0b,0xae12b12a12f565d,0x2b3feabf0529,0x6bd94fd7404c,0x4fe875be2f5aa8,0x562de2567906,0x55cbf4a2e0fc55,0xc743e18891a5c8,0xb80903bbdf954c4,0x5645315be09b,0x4fe876e0447667,0x9f3cdf2ac5e006,0x2b4b4cc9a8ca,0x6bd904bffba1,0x6d6fe05dc1b58b3,0x6c2bc051456461,0x4fe87574038843,0xc743e13dc8daae,0x4fe88d91994177,0xc743f95b5e93e2,0x9f3a3c0859f2fc,0x6d9da316590b626,0x6d6e85a7b420d0b,0xc743e13c3cddc6,0x6d6fe05dc1bf972,0x4fe8757406f234,0xc743e13dcc449f,0x6e1ed5e08981b86,0x14fb7dcb6f273b93,0x6d6e85a7b4228c2,0x9f3a3b4b59af6f,0xc743e13c3dfb9d,0xc743e49c5670b8,0x61010524324b0d5,0xae15600a545b9b3,0x4ffe20dff91226,0x4ffe20e1ad51e5,0x4fe875742c7f8f,0x5a009be27b99bb,0x2b4b4cc9524e,0x4fe88cd4cc3309,0x4febdf844228ac,0x4ffdfde97f9f66,0x57fba2157ef021,0x4fe87572778bae,0x9f656f3c571aca,0x4fe876e04ea74b,0x9f3cdf3d9a354a,0x2b4b4d7402fe,0xc743e13c3f4471,0xc743e1509d33a4,0xc743f9c6993130,0x6bda3f80a5b5,0x6d6fe05dc8bc958,0x6c2bc0514569ee,0x4ffe20d35e1ff4,0x4fe8786111feb0,0xc743e42ad7511b,0x762e2fa60694ed,0x4ffe246c436627,0x4fe878fec293d1,0x4fea0d6b95f9cc,0xc74579355b4c37,0x9f3bbbe256ab51,0x6d6fe05ddb4ca3f,0x4ffe20d35e23a6,0x4fe8786760bcf9,0xc743e431260f64,0x6e1ed5e08982113,0x4ffe20d35ae247,0x14fb7dcb6f317d18,0x6d9da316590bbc2,0x6d6e85a8e35377f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_7 : LevelNA s31_T 7 s31_d_7_7 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 317 [0x74fc909ee5cc9494fc6c96f140c5e5c4,0xf3406c6c6c306c2d6c8bfb8d1928f419,0xcf3a846c3a87bd36c387cd888736c260,0xcf7d6c0a1c884d6c3eb6cd6dd6db4f84,0xbd6c140c83b4d6c3e46c140c48f8d6c5,0x4c21d1a1c1b2b5d6c3f46c1a1cc4f21d,0xfdd6c2a1c0b2b6d6c30c6c056c2a1ca2,0x3d84d6c3dd6c21d2b7d6c321d356c358,0xd6c8756c60d9d6cb6f8d6c456c07d6c2,0x94ed6c19266c29ed6cd56cc9a56c90db,0x90bc81c8b90881c7989fd6cfd6c3a1c2,0x6ca3d49897a1c4f1d8f4d4400e1de1d8,0xdaa1cb51caa1c0e6cc9893be1d440c0e,0x6c898c9ddcf8905da8d05d0e6cc949a8,0xd2be1dea1c8be1d4e6ca3d82e6ce4d1e,0x885e6cf0d4e6ce1d5e6c5ba3d5890ee1,0xba3d42ae6ca3d1b1c9e6ca3df0daaaa8,0xce6caba3d489e1ddbe1d7e6ce1dbe6c8,0xfe6ce1d8de6ca3d489e1d5b1c8e6ce1d,0x1c0f6c6b1c20d52daaf0d161c0b8be6c,0xa11d00daabcf0f6c8b1c298900df0d7b,0x6cab1c0f6c011d8952dc61c9b1c0f6c7,0x3f6c7890df891f6ccb1c81e6c70df81f,0xc081d7574c6c075050c72f6ccb1c3e6c,0xc7c86c884f6c294f6ceb1c291e6c7a86,0xe6c75d86c7f6c2949295f6cfb1c292e6,0xf4d2971d29571d88f6c296f6cfb1c293,0x29]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_8 : List (List Nat) := decSt W_tab 473 [0x6d9da316590bbb3,0x3b53b191c7323,0x3b3a319bd0018,0x5c05670b369f3d,0x610105236874a6f,0x5a009be274c5e5,0x4fe87585d11f73,0x9f3a5e4e6feaa4,0xc743e14f310a5a,0x6bd8f781ff7b,0x2cd791c9c15c,0x2cd79310f129,0x4ffe2c2f167490,0x4ffe20d35ae249,0xc743e49c60b23d,0x7699d9f92ef78a,0x5c05670b47b498,0x61010525617bf92,0x4ffe2537d02412,0x4ffe20d979cfeb,0x4ffe20d35e2ebc,0x4ffe241a43bc72,0x4fe878acc2ea1c,0xc743e476883c87,0x5a009be4d46f68,0x4ff08ffabc555e,0x4ffe20d980a3cd,0x5a009be285db40,0x4ffe20d35ae24e,0x1345d9403608a41d,0xae15600b838c870,0x4ffe20f439fa31,0x2b4b4cd44883,0x4fe8afd7e26e3e,0x9f3a5e4ea31fc3,0x2b416b7b8321,0x2b4b39e7598b,0x2f9e6181981e,0x2b3f9269c4ab,0x5667fbad6b3f,0x4fe876d9ffe902,0x9f3a5f7062e6a3,0x9f3cd3961ca069,0xc743e14f32532e,0x4fe87572785074,0x2b3f9fa7afdd,0x9f3a3b4c93c20b,0x564620fb0dbc,0x5913bec51be756,0x3035f5bd4769,0x4ffe293a346d0f,0x6c6c59b664cfd0,0x11901f099bfd3b0b,0x119034b4fcd5899d,0x9816b2ee00f68,0xc743e13c4030f1,0xc7536757249c6e,0x354eeafccc8b1307,0xc743f9c699e642,0x6bd904203085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_8 : LevelNA s31_T 7 s31_d_7_8 := levelStepA_fast (nl := 855) (nx := s31_x_6) (decHints s31_P 166 [0x8cd4e6c1ef4d8cd8cdf4df6f8cd298cd,0x50ef1dd3df1dd3df1d0ef6ff4d03ba8d,0xc095096caf6c71df5ff1da8dd3d5e6c0,0xa8d8cd7e6cf4df4d92daf6c3c1c296e6,0xc5f4d092da8d8cd8e6cf4d92df4d092d,0x6c29cf6ceb1c9e6c5f9696cd3d20dbf6,0xf1da8dd3dce6c04f1df1d92d92dd3dcf,0xd92d92d05da8d05dde6cc9405da8da8d,0xa8dd3dfe6c0492df1da8dd3dee6c04f1,0xf6c7010394c1c0f6c07a2920d261cf1d,0xa0f4f5c1c6f6c9b2f6c73e05c1c81b1,0x7c1c7b8d007c87c1c46c1cff6c4ef6c4,0x6c1c4307c7c1c207c6fd107c005f7c1c,0xc1c293f6c7f91b6c708407c87c1c7f6c,0xdf6c9]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7 : List (List Nat) := (((s31_d_7_0 ++ s31_d_7_1) ++ (s31_d_7_2 ++ s31_d_7_3)) ++ ((s31_d_7_4 ++ s31_d_7_5) ++ (s31_d_7_6 ++ (s31_d_7_7 ++ s31_d_7_8))))
theorem s31_l_7 : LevelNA s31_T 7 s31_d_7 := (LevelNA_append (LevelNA_append (LevelNA_append s31_l_7_0 s31_l_7_1) (LevelNA_append s31_l_7_2 s31_l_7_3)) (LevelNA_append (LevelNA_append s31_l_7_4 s31_l_7_5) (LevelNA_append s31_l_7_6 (LevelNA_append s31_l_7_7 s31_l_7_8))))
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 1980 = s31_d_7.length := by decide +kernel
def s31_d_8_0 : List (List Nat) := decSt W_tab 473 [0x941c3299ace1bae2,0x5069ee2fd7410f,0x941c3299ace1bae4,0x4ffe20d38aa27d,0x50293d7bc3dc31,0x941c3299ace1bae5,0x72e121dde824b0223,0x941c3299ace22f3c,0x50293d7bc43120,0x941c3299ace21cc2,0x50293d7bc41ea6,0x941c3299ad1be33f,0x941c3299ad0e3b7b,0x50293db4888cb3,0x941da0b54e941c60,0x516c3c753d03f9,0x941c3299ace1bada,0x50293d7bc3dc27,0x50293d7bc3bcef,0x50293d7c0499a4,0x4ffe20d38aa279,0x941c3299ace1badb,0x116ebd47928d689,0x97af44d40d1fdd9f,0x93cc8aa6db269736,0x94938e0576a72550,0x93cc8aa6db5cd459,0x96493290af95f54a,0x93cc8aa7be38f78d,0x93cc8aa6db2622e6,0x93cc8aa6db52840e,0x93cc8aa67017e166,0x93a481c68b6541f5,0x1702c6bee58fa9868,0x94938e0577441699,0x94938e057721f32f,0x93cc8aa78bfcf641,0x4ffe7e0f774979,0x98763287b2be11b4,0x94938e05ee452945,0x2dfe1a5bbaa09b41a,0x9737e968435a8b2c,0x93cc8aa7fd4c6bf2,0x96493290af95fad5,0x93cc8aa6db2622ff,0x93cc8aa6db5cc1e1,0x93cc8aa670221f39,0x93cc8b83de742bbe,0x93a481c68b6f7fc8,0x1702c6bee5904d63b,0x3e3105b3443ab1c,0x72e11dd16e42f1216,0xb0dc8d909cbf41e1,0x93cc8aa6e1605fe7,0x96493290b06cef94,0x93cc8aa7bf0ff1d7,0x93cc8aa6dbfd3520,0x93cc8aa6db262379,0x93cc8aa7fd4c5420,0x93a481c81899b4af,0x1702c6befe62f0b22,0xb0dc8d909d5c4b2f,0x5fb8db8099fd6d,0x93cc8aa7fd4c53ef,0x4ffe20d427b14c,0x4ffe20d3509fa5,0x4fe876ffce1d33,0xc743e2c9936f9e,0x96493290b04acc2a,0x93cc8aa829ad8b62,0x4fff7e744214cf,0xa102693fd08a4e9b,0x96493291276e0240,0x6087eaaf846829bdd,0x96493290b084d52b,0x4ffe20d43f9156,0x96493290affc4783,0x5156b4bb6f1d68,0x2b4c09fcc50b,0x965058ebefa7658c,0x5156b3fe34d667,0x5156b3fe3baa4c,0x4ffe20d3509f80,0x96493290af95e2d3,0x343ebcb7bdcfe81,0xb12c1fd878982383,0x1dff0fef576db444,0x93cc8aa6dbdb11b6,0x93cc8aa6db262409,0x93cc8aa7be38e546,0x93cc8b852c8af1cb,0x93a481c7d98645d5,0x1702c6befa71b9c48,0x5fe3ec6eaa24df,0x93cc8aa7be38e515,0x4ffe20d4058de2,0x4ffe222e3b80af,0x4fe876c0baae59,0x376bcd15cbdcd9fcfe,0x93cc8aa72d5fd587,0x93cc8aa72d25ccb7,0x93a4825e77d412fe,0x93cc8aa6db2737f5,0x4ffe20d38bbd22,0x93cc8aa6de85d071,0x4ffe20d6b04c9d,0x50022e0e3364aa,0x270db6ca8290a74dc6,0x270db6ca82906d44f6,0x4ffe20d38aa28f,0x991557176a6fd4f8,0x93cc8b83de47ce33,0x93a481c68b43223d,0x1702c6bee58d878b0,0x4ffe20d38adf6c,0x991557176a6fda85,0x141a08ab16e5d1df34,0x4ffe214b32fff0,0x4fe875ddb22d9a,0x93cc8aa6db306457,0xc743e1a7778005,0xa739d6dcfd7bef43,0x93cc8b83de4828bc,0x93a481c68b437cc6,0x1702c6bee58d8d339,0x4ffe20d350d69c,0x4ffe20d3509ff6,0xa739d6dcfd41ec00,0x5a81ceaca5369f,0x873faa9889e7e6a89d,0x4ffe20dff8b7a0,0x4fe8757277e54a,0x93cc8aa66ff61c07,0xc743e13c3d37b5,0x4fe952e0c99cff,0xc744beaa8eef6a,0x93a481c68b4332d6,0x9f3b01578a4e84,0x4ffe20d38aa2a7,0x9e85d700f1c3418b,0xc743e1a76da246,0x1702c6befc6a553b5,0x1702c80827dc3b748,0x15408a7e6221263e5a,0x65f6246c00ae754,0xbc63c540820120559,0x50293d7bc3bd17,0x65f6223bd136598,0x65fce7ce078c7eb,0xbc63c54082012054f,0x65f6223bcf4ac24,0x65f620c67a089fe,0x941c3299ad37136b,0x50293d7bc40a53,0x97af6fe4faf61415,0x5218977c78ac1d,0x941c3299aca81eda,0x4ffe20d3510673,0x9c0944c212c2437f,0x54736d325faa97,0x941c3299aca82bc9,0x9493b916647d43c1,0x5069ee2fd739ae,0x941c3299acdafefb,0x4ffe20d383e694,0x941c3299acde68ec,0x941c3302901205c5,0x4ffe89b6baed5e,0x9670fbb49d82661b,0x941c3299aca7b779,0x941c3299acd418a1,0x93cc8aa67017e13b,0x20359bb9371661c03,0x5156ee569f2e38,0x9493b916647d4773,0x5069cb267917c4,0x5069ee2fd73d60,0x9493b916647d494c,0x72e125e8f365e47aa,0x3e2d007e143da47,0x9493b91664f13dbe,0x9493b9166516cb19,0x9493b91664e395fa,0x5069ee689bd23a,0x5069ee624d13f1,0x2b62ce339487,0x9493b9e83e370a87,0x506a9d0032dad8,0xea556f692d6c1dfd4,0x9496142672bd7994,0x1868b0a9ab46090946,0x9493b916647d3149,0x5069ee2fd72736,0x5069ee2fddfb1b,0x9493b916647d314f,0x5069cb267901a0,0x9493b916647d3159,0x502931c160c67f,0x9493b916647d314a,0x18e725130c44cf8,0x941c329ae1ba3987,0x941c3299aca85648,0x96493290af95f8fc,0x5156b3fe34ec91,0x93cc8aa74660dbd4,0x941c330290120977,0x4ffe89b6baf110,0x9670fbb49d8269cd,0xea5568ac57a3b7352,0x941c3299aca7b78d,0x941c3299acdaec83,0x941c3299b9786918,0x93cc8aa6701eb51d,0x20359bb93716cefe5,0x4ffe2208632120,0x31f71b0b2567264d05,0x72e11f2c1d9d7db28,0x93cc8aa72d25e2b0,0x4ffe20d3509f26,0x4ffe20d383d41c,0x4ffe20e02150b1,0x93cc8aa6701eb518,0xc743e13c65d0c6,0x96493290b009ef47,0x941c3299ad96a9bd,0x5156b436f9816b,0x50293e38fe094a,0x964aa0ac51822868,0xa102945c78c368e6,0x96495dad5809061e,0x96495dad580fda03,0x608ce52eb18043070,0x941c3299ad66de9c,0x50293d7bc42431,0x973814793130c72d,0x51d7fe176070f2,0xa12a3263be3cd3fb,0x573a048a6a3570,0x72ed8e0757f761116,0x93cc8aa74660ddad]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_0 : LevelNA s31_T 8 s31_d_8_0 := levelStepA_fast (nl := 1980) (nx := s31_x_7) (decHints s31_P 2827 [0x939da6250c15bd9959d4250c47d1837d,0x8bd7b5a591ad99250c7bd06bd86b5983,0xdc0f459d591fd3ad999bd250c2ad9999,0xfc50c86dd44c0f4c0f4950c45959445d,0xc9dd2861f2c0f2e28dd96dc50c87ddc0,0x59155d7fd059dbd09904486fd2c0fc50,0xbd1b1fd02a2155d396ec1cbb5bd2b1fd,0x12adbd6bd59082fd89fd55d2b1fd888e,0x6d2d1c5ad2a8cdda6d1d1c20a6d3962a,0x2262261ebd24b7bdafd102a1212addda,0x61ffdd24d1c8a1f28c3fd0f23cdd266,0x2fd2fd1df81f48bd6d1cc3f1fd1df02,0x592fd2fd1df6d1c880ed1df59b50c2fd,0xdba7d1c8abdd4fbd87d1c1b79449927b,0x92beddf6db0da3ff6d6969f6df6d69f6,0x9d1fc8d23962120b280cd87d1c6ad795,0xd1cbfd7959c1f2c8d26dd99ad1c02223,0x8d1d8d1bd1c4b3b2adfb1fd1cfd2c8da,0xbd1c2b6ad593ba1fd8d05add8d11d8dd,0xd2d922dd1c29fd9bddd1c20b4e28e1f8,0x2a0220f1f6add1ce1f20cd59dd1c2dd,0x8d008d3ed1c07b4b2b3addb2fd2a02fd,0xf1f8ed1c0b1b1cd59fdd08d08d0008d0,0x1ca97c1dc1d7f3f810d1ed147d21137d,0x2cd5093956bd2ed5115bd4a5e1c4a83e,0x5612ed5bdf6e1c1ed1a1adbdf1a58121,0xd2ad02095559efdbdf83cd551a32cd56,0x8e1c59addefd08d00e93ad3cd97d1140,0xe1c24ed5a1e1c19710d10d7ffd200c1d,0x1cfa095be1c5192dbde96a40d792df49,0xb10d094a00f210d55d06a02f6a502fce,0x2a955df9fae8d2a94ae0fa954a1b10d0,0xb19093a0a55d97da9f9f95a96b97d53d,0xf1c5454a5545a95988df55d6b97d12fc,0xd49ea12f6960d0f1c43fbdd9cd9cd790,0xa2f959a92a985ed0f1c9cd04f43ff99c,0x9e0f5be0ff7d8fde0ff7d1909f9393a0,0xe8d1c4d3955d55d832f4f1cf904ff7df,0xdc4df9e8d081d65f1c5be8d6a1c4de8d,0x791ffafa7f5dfa8b19fa52f5be8d0b5e,0x1cfa0b22ff5df910f0c96f1c6f1cfae9,0xc5d20a200ff8d1a25222f962f5a52f6f,0x8db7fd8d2209596edc5d8b7f252262f2,0xa93af99f1c55a96cd55d22a9d7f26ed0,0xdf55d9f1cf9f9e7f6cd97d55d190955d,0x2c5d814f5224cd2d7ff8d1a257ed7099,0x5c5d50a5f3f21a33d21a20a21a21a8ed,0x404c0af8d0a680c7edc5dc5ddb0a54ed,0xfc5dc5d82f0a30f680c72f51a2c5dc5d,0xa572f5af1c5e7f16df6d1e524cd5a824,0x6dd8d76df9a99ed5f6daf1c69d16d25e,0xbf1c69d76d27d5d90d3b14fbf1cbf1c7,0x7d251909c8d23abb22a9252228f7fd8d,0x24f95d8b19292fc8ddf1cf7f522df1c7,0x8edef1c79dfef1c08d95d8b19aed1909,0xda6dc1d5992f08def1c0b9ed95d2c94b,0x950f1925792bedff1cfa50f52244f2c1,0x9f9519259a6de9092bed6afa40d798b1,0x14ca6d002c8ddf06d3909093a808f0aa,0xeab9ea09da3f09d795455548b1959097,0x9ea18f302cedfea09d09202cddf6960d,0xf0954f190dd5dfa40d7fa5adfa7faf9a,0xf6a08aad039a6da6dfa64f7bd5dedf17,0x902c64f81d18fd9d09802c681d181d02,0x2cc1d8e1c459459081d7095eabed81d,0x59c1d8e1ca02cfa8fdfb02c198e1cfaa,0x2c390909393a0aa9f95919a6d259c1d,0x8fc1dd02c67d67dc1da6dc02cfa828fb,0xc224cfa884f67d19c1dd02c6c90a7fa3,0xb20b23b74f7919284f528f795c1dd02,0xd94f96d2860fe02c94f240b242fd29b,0x5a4f4795455400de97cd01d6a60f61d4,0x9f6d8a24c09d7938d4848fe02cb4f542,0x4d012c61d6ad012c40d61db4f40d9cdb,0xf6d858f012c61d61d10d529cb69d20d1,0x112c71d5ed01d112c6a01d48f6a69f6d,0xd549868f112c58f01d01dda5f1d18f8,0x2f1cd312ce900dc4fe9ea49034c49ea0,0x312cd24c00d00de959ed7a22d312c292,0x52134c52e97cd6a60f40d94f8b22268f,0xbb252228434c412c334c522412c234c2,0x8f512cf9522512c13d22191920998f39,0x12cc6d934c239d1fc8d2c6d222134c8a,0xa34cc6dc6d19093a0a612ca9f9593956,0xd61d44d334cf9a9792b34cdac8d612c,0x12c61dbfd61d61d7d5da34c190d812c4,0x434cc8d39c8d8c34c812c61d61d10d28,0xb2912c0e01d081d6912c1a8f6a01d72d,0x900d190928b19e34c912cc34c01d01d9,0x34c0c9a12c7d4fe900d00d88ff34c8b1,0xca12cd34c00d00de92a12ccfd00d00db,0x64f1b12cb12c0ed4de8d11d8dd8de34,0xda5dfa7fa7fae4fb12ceb58fd4dda10d,0xbd24ca5de910d40f0c9c12cc12cdfda5,0xd08d81d0244c081dc2d81d08e4fc12ce,0x68fc2de9da3d12c052fd12cc2dc2d008,0x2fd1922fae12c0b221921942d12c0beb,0xfdc1dc1d190902e9b8fe12cfa2f24c59,0xb034ce92aedfae12c2fd19c1d19344c2,0xfd544cc1d444c8b19e919244ce12cfad,0x5f596338b2f305f100f4f0644c300902,0x50d590008d2f3080f008c2f03903902,0xf4f0590250de8f0d8f39631050d644c,0x36754c3141d39b05f0654c03088354c0,0x2300025f3323954c41d854c363632336,0x69b0d5b80f019f002b54c03009f00900,0xba022c022c854cbad8a82db0dd54cbad,0x22c82d59bad69bad69ea09fbadbad69,0xd25bd2f20922090b22b0db0de54cbad,0x2e0d6a122ce0de54c0b22d920e122c2e,0x24e2f222c1fd5912129f14064c14f54c,0xd1fdf902a2398b228b26222c594a364c,0x54c53d55f28222c1fd288464c2222cac,0x53d59153d102d37d3b4864c70d4453df,0xb64c89d02df939a64c489d02d053d49f,0xf64c89d02de64c53dd64c5953d5989d8,0x59594393a4d2d3946b59859f596b5988,0x953d53d69fced722cf944622cced1909,0x92a92a9ed0c97d53d253d97d53d574ca,0xc97d774c219093a674c20aacd97da9f,0x7d19de2f5a79f209974c25965f2acded,0x19d75f19d4a119d102d064c19d4b74c4,0x84c4a19d4a8e74c64d85f02d059f64d0,0x4c4a2a64c14a288284c64d02d99f19d0,0x4acb44a94922c4a94a9d2d44364c4258,0x784c14a684c922c2f0cd2d44a22cd2d4,0x9f29a6b85f26bb64c57d29a884cb22c4,0xbc64cd22c864c6984c0abcdbcd57d1b2,0x51d8b84c57d51d884cd22ca84c151d3c,0x4084c0f84c09d64c145fe84cd22cd84c,0xc4a4bb84c499ff7d2094c8b259451ca9,0xd26a90d8394c2c84c774c46b39f79294,0xbab2b1b174cf5d55fe9db284cf64cc4,0x5f99090cb5f1694c99a5f99090c75f6b,0xf090c90f9908d5f0e5a6994c99090cc,0x3943948f94c02d59d50dfb5ae5f9999a,0xd83a4c03db9f44f22c1a4c44994f22c,0x644cf22ca5f50d03df22c56df22c50d5,0xc03d88a4cf22c50d86a4c003d5a4c59f,0xc63dfa4c05a993df4ea4c4d9f5a88aa4,0x4c03b4c03df381b4c2e0993df33000b4,0x8d7b4c59f02dfb5a0085b4c303df394b,0x5d73de9f005a6cd9b4c70d02d8b4c5a1,0xb4c85f05f85db5f85d9a66e5d85d7bd8,0x5dcb4c9a85d9a9a85d9ae5d9b5bf94cb,0x5f3b1e1a3c4c1a31d1a3b1a88888f9f8,0x4c1e1a2b31d5b9b4b1a4c6e74cb2f1ac,0xe1a31d0e1a1ad0e1a888887c4c1a884c,0xa4c1a0a4c6631d2bb74c15f0e1adc4c0,0xd4c9afc4c31de9f31d7b4c31dec4c8e,0x5ffb5a8888887d4c31d85d4c1a1a8888,0x9ccd39532c8bd36d3d4ccb4c02ded4c2,0xc4c580cb8d0b8d4732c084c0532cd5f3,0x2e4cb8d1e4cb8d732c8fd4c532c532c4,0x32cfb4b4c39c2f4e4c5a06db3ddb4d4c,0x16d3941af5a5a521c5e4c6c4c05a7ad5,0x16d0396949e4c86d87e4c16d45d4c499,0x7c4c86df9f80f16d9916d7986d16da9d,0xaf69be4c86d06f16d39fd4c7916d79db,0xd076d90f76d40d176d2ad76d02d02d12,0x4c40d76d40ddb8c4ceedeb4c05bb9fee,0xaa4c5960f4c3988de4ceed06f76d390e,0xd611cb8d6a412d3af439d96aad4c0c4c,0xcd2f611ca0f611c6a12d12d8ad611c9b,0x12d0bbe4cd939fbac4c12d5b4c12d284,0x5977d77dbc4c9977d46394f4c5a82f4c,0xed77d9977d6f4c5943d43d39695f4c59,0x4c9b9b6b3a4c43d384c35f77d43d77dd,0xdb8d08f4c03b2f4c43dee4c6977d391e,0x95d3ad95db8d09f4c0b8de9cd4c0095,0xaffed2c4c6bc9ffed95fe5f95de9395d,0x932c2b4affed1b2af95dcbe995de9fb0,0x97d2526f5916b598af4c5a4cb21cbbd1,0xc22ef4cf22c031caf4cf22c222df4c5a,0x9a205c18d11450d1105c2c0f031c8ff4,0x4cf2df2d5dd26a32c69a26a4c9a51d26,0x5c584c326f9a9a3f0c660a51d1bf4c37,0x1f0805ca32c888405c3f0ca32cf94c30,0x6b59a05cb3d70d2d905c000936d050d6,0x5c798a6979223bff4c8a4c71f539b05c,0x226af2d254b5af9a4c40d9dd140d5b50,0x14145b105cca4ce906fd0e9aa4c6a30d,0x1c932c4474b21c932c4190d4d2d4b21c,0x163d704b32c70d05c932c041cd2d44b2,0x93943a0aa9e05cf94246b59473da9709,0x1cf05c4c32c4d11c44341c4c32c19095,0x44441c69469444115c2424015cd11c34,0xc441c36f4d32c849479794460d4b9b9,0xadf32c1e32c140dd2d8415cf9a96afc9,0x32cb9f7d5d40d40df32c190d541cd2d4,0xe9708b19615ce32c541c1bf05cf32c4e,0xd05c69f2bf7dd042c02bf0e98b191909,0x42c42bfc9f684ce9e9042c0c9841c77,0xc221ef4c2259715c22bf841c1b1b015c,0xc887af23a15c1815c46f85d22285d815,0xc2df4c1a21a1a2233d21a21ae15c24d1,0x325c2c5d88025c22f15c2660a33d2715,0xf5af3b7af52209a15c2259f15c97d25a,0x2c1aaf4d9f590090983be15c105c3b8a,0xbaf256f092aad5980d239390928b2614,0x6dadd06d09caf099af2a825c2aad142c,0xfdb25c0394784c02af2f06d59306d00,0x2a88035c0fd8e25c06d095909598c25c,0xc219093a435c20aa9f92192a206d335c,0x19935c090876f2aadd31c8535]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_1 : List (List Nat) := decSt W_tab 473 [0x941c330290120b50,0x4ffe89b6baf2e9,0x941c3299aca7b792,0x941c3299acde5674,0x941c3299b97bd309,0x93cc8aa670221f0e,0x20359bb93717059d6,0x72e121ddebb0f934e,0x3e2cfcdc19e2d77,0x94224106e15039b9,0x560c8e07f92152,0x72e121dde824ae84a,0x72e11f2c1d9d7c504,0x941c329c493ba82f,0x941c3299ae8fdf76,0x941c33029085ffc2,0x4ffe89b72ee75b,0x9670fbb49df66018,0x941c3299ad1bc966,0x941c3299aca7b7c4,0x93cc8aa74660c5b0,0x20359bb9447af0078,0x93cc8f79bdc1b505,0x4ffe236fe48fc8,0x93cc8aa74660c5aa,0x4ffe20d3c4b0ff,0x4ffe20d3509f5d,0xc743e212a7e159,0x941c3302907857fe,0x4ffe89b7213f97,0x941c3299ad0e21a2,0x93cc8aa72d25cc8c,0x941c330290124dd4,0x941c360fb199fc2d,0x941c330291cdba22,0x941c33047c09141c,0x22bf0f62d86dba62ae,0x941da0b58758ad8b,0x516c3cae019524,0x7ed3d73eba1a2b1,0x941c33029011f34d,0x50293db48872da,0x50293db48f46bf,0x941c33029011f364,0x50293d68de5b67,0x4ffe89b6badaec,0x941c33029011f34e,0x116ec3d5c590efc,0x4ffe89b6bb356d,0x500196d842e3c6,0x4ffe89b876a1bb,0x4ffe8ba2b1fbb5,0x12ce3d46fa487bd7,0x4ffe89b6badae6,0x2b4b85872e9b,0x2b4b858e0280,0x4ffe89b6badafd,0x2b4b39dd1728,0x4ffe89b6badae7,0x6c41dae1f945,0x9d1fefda3cac647d,0xa5845e34923c0fa0,0x7eeec1cff7e7c94,0x941da0b54e940287,0x941da0b54e9ad66c,0x941c3299aca7b7c5,0x9670fbb49d8253a9,0x205fe2ca19ed08e71,0x550a28739834a6,0x9670fbb49d8253a3,0x516c3c753cea20,0x516c3c7543be05,0x941c3299aca86337,0x50293fec3752f7,0xea556b5e222ae8074,0x941c3299aca7eed2,0x50293d7bc3bcda,0x941c3299aca7b773,0x941c3299aca7b78a,0x4ffe20d3509f23,0x55353961a85c18,0x941c3299aca7b782,0x941c3299b94f757e,0x93cc8aa66ff5c183,0x20359bb937143fc4b,0x50293d7bc3f9b7,0x941c3299acb1f8f8,0x941c3299acb1f90f,0x4ffe20d35ae0a8,0x9d6f822218854bac,0x55353961a861a5,0x941c3299acb1f907,0x141a08d6338e0af97f,0x50293d7bd4d7b3,0x941c3299acb1f8ef,0x4ffe20d35ae088,0x941c3299acb1f8ea,0x116ebd478f91498,0x941c3299b94f7b0c,0x4ffe20dff862a5,0x116ebd4859696b5,0x941c3299ad3de743,0x20359bb9371440761,0x4ffe20d3509f48,0x93cc8aa78574348a,0x4ffe20d3e6cedc,0x4ffe20d3509f54,0x2e84fb628630d0dcf5,0x93cc8aa66ff5cc94,0xc743e13c3ce842,0x50293d7bc3bcf2,0x941c3299ad6db271,0x116ebd478ef36d9,0x20359bb94df10d750,0x2199cb97e4caaeffd0,0x5218977c78ac27,0x2c6ebafc776f,0x941c3299aca7ca14,0x50293d7bc3bcf4,0x9c096fdebb354ed0,0x54738487b3ccc0,0x941c3299aca7ca1b,0x50293d7bc3bcfb,0x5069ee2fd721b3,0x2b85a52cd5e8,0x941c3299aca7cd98,0x50293d7bc3d87d,0x96495dad5809009b,0x941c3299aca7cf71,0x50293d7bc3da56,0x50293db4886d57,0x941da0b54e93fd04,0x941c3299aca7c9f3,0x50293d7bc3bcd3,0x941c3299aca7c9de,0x50293d7bc3d4c3,0x941c3299aca7c9e4,0x4ffe20d350b17d,0x116ebd478eee58d,0x5069ee2fd721b5,0x2b85a52cd5ea,0x5069ee2fd721b6,0x3e2d007e143da44,0x21a6b2df072a9,0x5069ee2fd76078,0x5069ee2fd774cb,0x5069ee2fd75914,0x2b85a54b8f54,0x2b85a5482563,0x177b4b56e9,0x5069ef25e058e6,0x5069eea16abce9,0x7ed3dae0b474f7e,0x506b349489df3e,0xd35f473a4ae4b40,0x5069ee2fd721ab,0x2b85a52cd5e0,0x2b85a52cd995,0x5069ee2fd721b1,0x2b85923660ea,0x5069ee2fd721bb,0x2b629bbda251,0x5069ee2fd721ac,0xd7a653fe400a,0x941c3299aca7cdc6,0x50293d7c6b03e9,0x502af85867d62e,0x941c3299aca7cde4,0x50293d7bc3bd12,0x31f71b36420f9954a6,0x96495dad5809009d,0x5156b3fe34d0e6,0x5156cb5388f312,0x941c3299aca7cf73,0x72e121dde824ae2c9,0x941c3299ad1bc3e5,0x941c3299ad0e1c21,0x50293db4886d59,0x941da0b54e93fd06,0xea556b5e222ae7af3,0x941c3299aca7cdb9,0x50293d7bc3bce7,0x941c3299aca7cd90,0x50293d7bc3d875,0x50293d7bcaac5a,0x941c3299aca7cd96,0x4ffe20d350b52f,0x941c3299aca7cd91,0x116ebd478eee93f,0x96495dad5809009e,0x72e134b6c5a101904,0x96495dad58093f60,0x96495dad580981e4,0x50293d7bc43e0f,0x96495dad580937fc,0x5156cb53a7ac7c,0x5156cb53ef5d41,0x2b62a27d04e4,0x96495e737db8dbe9,0x51577a23e4ac32,0x9650590344fb87b5,0x57249368b643e0,0x96495dad58090093,0x5156cb5388f308,0x5156cb5388f6bd,0x5156b3fe34d0e2,0x50293d7bc3bd41,0x96495dad58090094,0x34416e824501c42,0x51d7fe176070ff,0x2c4bc483b8cc,0xa12a5d8066afd9c4,0x573a1bdfbe5799,0x3e33b77dc01df90,0x941c3299ad1bc3e6,0x50293db4886d5a,0x50293d7bc3bcec,0x941c3299aca7cf69,0x50293d7bc3da4e,0x50293d7bcaae33,0x941c3299aca7cf6f,0x4ffe20d350b708,0x116ebd478eeeb18,0x3e2cfe4de4c5888,0x502c849d6e946b,0x72e121dde824ae2bf,0x3e2cfe4de2d9f14,0x72e121dde824ae2c5,0x3e2cfcd88d97cee,0x941c3299ad1bc411,0x941c329c493be6fe,0x50293d7d2d96d1,0x941c3299ad1ccc0d,0x50293d7bc4c4f0,0x50293db488ac1c,0x941da0b54e943bc9,0x516c3c753d2362,0x941c3299ad1bc3db,0x50293d7bc3fb90,0x941c3299ad1bc43b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_1 : LevelNA s31_T 8 s31_d_8_1 := levelStepA_fast (nl := 1980) (nx := s31_x_7) (decHints s31_P 4327 [0xc6a35c0a179ff0ff0f29a226fb25c29a,0x5c442c888dafdf0cd80c3835c884c442,0xd5b535c46b56f79daf09045c8b259f3,0xce9035c26ac9145c095b66fd5d6bbaf4,0x5c339a333245c1b4c39a6b76f098b825,0x59333445c41d345cff0c3630a141d383,0x8400b4c03906b59007fd245c13b4c6b,0x645c030545c542c190959393a3a90a9,0x5c25907d5b4c26a192db50b345cb0d79,0x2651d69a2269a845c6b59745c2197d20,0x1d3845c9a660a745c374c301c17d17d1,0x1000c45c842cb45c51d8945c301c51d5,0x45c30d30da96b59945c8a8a697910109,0x1b07d2a997df907dc45c1e0226a12a9a,0x97d5942c19095a93a0a97da9f9a42cf9,0x2c0e8a698a697945546945d45c8a42c5,0x8d42c8ae45cc42c18a49ea79b960d8c4,0xf930d190959a93a0a2f95439a9f9f45c,0x90055c8052cf9e45cf42c130df42c30d,0xf45c352c1007c9252cd45c69f3e078b1,0x1d41d79f27f27f29a2845c29a0252c08,0x2c255c51d41d155c601c3141d641d0a5,0xfd69a26a90d709155c29ea82d7941d55,0xd51d69a266305c26f2d46fbb4c9a51da,0x269a36455c636355ca7d51d754c69a51,0xfcb4c326752c69aa7da7dc01cc3f251d,0x9a6455c60a852c51d655c1845c555c26,0xd3c55c3338a55c752c88755cc01c752c,0x2d2f55c629a333e55c41dfaf2355c141,0xa2d8165c32d065ca2d7af505cf9fedda,0x64b755cbbb5d945c854c0ea2dbabbb5d,0x48da1fa4d51d151d18565c32d8365ccb,0xd855c48d8af605ceb4c41da4d1a4d48d,0xf3d1eca69a668865ca52c2b365cdb641,0x54c94df3df3de7d94db1f94d3a6ca94d,0x65cab63b955ce7db45cd15c705cfb4c9,0x6d329a23a6212b65c262a65ccaf3d1b4,0x1b565c26ca0c4c266d266d22ca266d26,0xe65c3d65c33b55c3c3d2323c65c66dca,0x5c805c2c4c3c3db7db7d41dc3dfddc3d,0xac65cc52c81b665cc3d6b7d41dc45ce1,0x30a9a9a0a651d10a0af2d0a701c60a60,0xcb3f0a8075c0a701c0ab3f0af65ca84c,0x5c33d6475c1375c0af65c33d2633d275,0xa51d60a60aa75cd52c888675c801c357,0xc75c901c0a51d0a130a9a6b75c0a17d0,0xaa01ca7d0a60a60ad75ce52c0a51d0a,0x62c30a39a6f52c0a51d0a10a475ce75c,0xd3285c3633185c062c0a0a8f75ca01c0,0x85c29a333485c41d385cb01c3630a141,0xdc84cbabaa2da2d3785c32d6685c0a15,0xc32d8885ca2d5bc35c32d32d4b075cb5,0x8e85c32d32d8c85cb5db85ca2da2da85,0x2db5dc75ca2da2dbabaa2d0ebaa2da2d,0xcb6ba32d32d2bf75cbabbb5d155c32d3,0x151d151d18395c32d32d88095cb5da2d,0x1da4d51d51d10e48da4da4d51d11151d,0xd141d085c48d141dd35ca52c14b175c4,0xa795c41da52c183b6b885ca4ddb6141,0xcaca0aca0a3a95c0a61995c0a895c666,0x3d2b195c94d485c0aca0ae7d0a875c0a,0xae95c0aca0ad95c0ac95c0acacab95cf,0xf3df3de7dd84c94d94dcacaf3d1e94d0,0x4dab60af3df3de7d255cf3df3d4be35c,0x1a5c3238f95cf3df3d695ce7d7b985c9,0xd333185c341d3f35c3c3d33362a5c313,0x4a5c341d33a5c3c3d33f95c41d395cc3,0x75c41de84cb7db7d30eb7d41d0ec3d33,0xcc3dc3d63b7d341d341dd75cc52c36b2,0xed4c259790cc52c33b2b795c41d8ba85,0x5c0305a5c2032e0655c01020555c905c,0x590855c0100b5a5c755c8a09f697906a,0x30d226a8b1936a5ca55cb54c198a5c6b,0xaa9f909537f25937f790cb55c000092,0x409036d095837f9a5c5790c19095393a,0x9ea69798362c458362cb954fd4c690ed,0x462c796960dea562cb9eab9eaea362c6,0xa5cd5d0a90eaea462cb41caa5c362c09,0x790dd5d9a5cd5d0e4c0010170e3f0b,0x2e4c2406d22590d5d0c41caa5c662c09,0x96630702a05c3e4c1e03300267dc55c2,0x979572d5a5cca5cfaf02030ca5c2190c,0x2398b22398b26762c1da5c0b257e4c56,0x272d762cea5c790b272d221af762c02a,0xb59585cb9115c8e4c8a13d025259fa5c,0x93985a95253939559f55c59e4cfbd396,0x41c0b5c5862c55294c862c38d5519095,0x219093a2b5c20aa9f92444221b5c38d2,0x5c40d785c20912594b5c272db9d3b5c4,0x5442885c69d36f06f6ad61d1b0b5c1ea,0xd1b1b5c0fa5ce9be4c0cd01dd926a60d,0xa85b5c572d762ca85c9ed6af2af1cd00,0xd7b5c72d696972d72d696972dba762c8,0x5c7989b5c72d762c8b5c792065c72db0,0x7b5b5c696979b85cb98a513d8cb5c5bb,0x38d5862c549579560d5b95696955165c,0xeb5c0c5c38d241cfb5c862c55862c38d,0xea43c5c4b9d42c5c72d4b9d41c5c265c,0xc7c5c58a6c5c791bf472db9d86fc6d24,0x98a8a4ac5c699c5cf85c8c5cb0d79e85,0x2d0e61d98d61d3bfb5c20d8b5c61d8ab,0x8d61d17929aa5c14d095c365c98d20d8,0x2db9dc5c69aa45565c79ba6983bf20d9,0xb01daa9b5c01d49ea7901d60d60de2de,0xbe2d3bfaa879aae54c01d0efbe2d01de,0x5c00d49ea395cb0d00dea495bf794bff,0x6d00d82d00d3b0c5c7aab5c00dea490d,0xd07922d0bf665ce6d7a29f45c00d00de,0xc152df9a9865c40d114bf7ae6dcc5c00,0x30d30d7d5d40dd4d90d90d84d84d81d5,0x2dde4ccbd4d30d52d52d84dd4de1fd4d,0xfda5d070007003d5c52d84d3bf52d215,0x9795c965c70f040f615c16f0070fa5dd,0xc40b20f4c6b0b23d5c070fcc5ca5d01c,0x42219095a23abb22a9222c65ce930b65,0x6a3af26a228d24d5c4f0ca2f1d5c4224,0x959393a0aa9f95494c962c28d3950b25,0xbb2252125d5c962c28d2d5c55962c190,0xc2130df9f930da62c221919209b0f23a,0xc926a8b1926a22c96d5cb0fb62cf9dc5,0xd7884d5c011d7d5cc2d8b197bc2d199b,0xd93dc2d7bc2df1fc2de9c2dc9c993d93,0x28d5c11d93d3b4bf11d0211d4af0e11,0xf59192320028f4c0b203939190390631,0x2abd5c01901a5c0989d5c259020305b,0xd5ce90d65c00aed9f4c019019000330,0xded5ce65c03a5c098cd5c2ae97d5c030,0xc0e70d1e5c89d102d00e5c49ffd5c189,0x886e5c89d02d84e5c6b89d3e5c02d2e5,0xce5c3970d70d889e5c189d89d02d170d,0x9d189d89d16bf89d02d10170d102d110,0xd102d181f5c00f5c0fe5c49f59ee5c18,0x396722c88f5cfd5c4a7f5c08883f5c89,0x2d88df5ccedcf5cced7bf02a5959af5c,0xc07d8406c188b8f5c49f88bfced722cd,0xcacd07d155d07d2121806c28606ced0,0xc07dc06c02ab06c6a06c2ed0c906c2ed,0xa3962ab22cf06c00e5c8d06c22acded0,0xc0c62c0abf2a216c0009bf022a016c02,0xc75f516c164d102d09b9b7bf664d0416,0x64d02d8a16c4a8816c64d716c02d0616,0xd102d1100bb4b1b9f5c164d64d88c16c,0x164d18026c64d64d1f16c64d02d10170,0xbf64d102d18dbf0cbf0326c75f4a226c,0xd2d1516c4a1706c9e5c1d2db26c0888f,0x6c2f0c1d2d806c2306cae5c922c1e5c1,0x22c2f0cd2d88e26c922cd2d0cf4a4ac2,0x16c436c10ce5c10336c75fbe5c8136c9,0xcf1cf0536cd62c10002e5c101b22c6,0xe5c68b36c0a36c0d62c088736c0b22c0,0x716cd36c151d37b906c25beb6bfd22c3,0x2c046c51d8e36cbcd51d7bdbf16cd22c,0x51c18b326c0b06c346c2afe5c8146cd2,0x3924d6e62c8a546c18adbf4e5c13cf14,0xbebf24da16ce62c8a8a02a2646c24d39,0xcf188746c24de62c8a8a1e36c7b8a7b7,0x46c34d34df62c14cf18ab16c8a1f5c13,0x8ab0d5bbbbb2f5c34d5e5c69baf62c8b,0xc4a18f46c285cf34df62c8a8a12cf34d,0x2c4ac4d072c8156c24beb8bfbf2bb3f5,0x2c30d30de0d416c4f5cb4d6e5cd9ca07,0xd3b846c1b4d30da36c826cb4dc16c07,0xb8b7f5c096f03172c1e0356cb4d072c3,0xc03b946c1246c05bb26c0e16c172c00a,0xd516c0b6f603d02d1456c7bf356c0172,0x9950d8956c03d88656ca5f9903d03d56,0xe03d266c56dcf5c888e56c03d88b56c,0x6d766c56d666c56d566c03d03d08366c,0x66ca5f50d0e03d966c03d03d866c03d5,0xc19bf88888176c03d03d6cf56d88888a,0x6ffc0c099656cef0c616c776cb6f6ef0,0x30088e76cef0c88b76c80d8976cef0ce,0x386c63d63286c83186c1009999756c3,0x3686c33586c3ae099486c309903999,0xc330003900986c00886c00099786c030,0x72c02d99cf5cd86c7bf1e0c86c998a86,0x2c096c02d10f86c5ae86c6272c0566c2,0x70d88696c272c02d88396c18d8196c27,0x6c606ce86c6401c0666c401c870d390e,0x2d88888b96c401ca96c02d02d102d099,0xc6372c0766c372c2e09bf881a6c401c0,0x7a6c73d85a6c372c4a6c010996c0f86,0xfebc6f88aa6ce5d6b716c088a6c372c0,0x6ce5da96ce5d096ce5dda6c2b7be6fb5,0xb6cb5f9a8880b6c9afa6c9aea6ce5d4a,0x666996b816c88888888ab6ce5d888884,0x31d196c31d3c6c686c99976c99eb956c,0x8885c6cfa6c4c6c31d5a6c31d998b96c,0xd6c31dfc6c99ec6c99888ac6cc5f998,0x6cc5fa56c6631d6b916c885d6c998888,0xc9a9d6c31d6a6c31d296c31d8d6c6ba7,0x50d03f226c8888881e6c31d888888ad6,0xc6fa6c8e6c03fae0cd96c15b786c5a1e,0x3f888ae6c0e5a09e6c03f88c6c03f3b6,0x5fa66c82f6c99b6f732c326c888ee6c0,0xc4b6c6732c580c396c02d4f6c1f86c0d,0xc86f6c05f6cd5f36d5aabdd6cac6c732,0xb6c100df6c0cf6c0b66c308888f6c732,0xf08ff6c05f6cb3d6ef6c033ed6cfcf35,0x39a1dc66c011ccbf008207c30107c0e8,0x6011c6b6c3d0ce96c1eb986c09939a1d,0x407c099ff6cae6c776c9e6c8cc6c011c,0x3ec6c837b6c100d66c30888607c011c8,0xb1990099b07c309909905abe6c6a07c0,0xc56c9986d99b16c099393969c07c9964,0x7c86dd07c79fd6c9986d8b6c99c76c99,0x8117c9986d86d99a9d017c99f07c69e0,0x99f96ca9d496c86d86d0317c99396969,0x6d86d99fbfc6c0e86d9b6c86da9d7a6c,0x6d417ca9d3969991b9b6f6c9979ce6c8,0x102d11102d02d18717c69698517c86d8,0xceed00d76c90f6cfd56c1eedeed0102d,0xc90f40dde6c1eed1fb0d6ceedeed1ab6,0x7c0888917ceed15bd07c3910507c07f6,0x27c7b5a6ae17c6612d6b18027c9988d1,0x12d8adaba86ca0f8176ce56c12dfbf02,0x9f6ca0f6afe6c6afb3d6c12d12d8db6c,0x527c0e12d8ad88888327c12d2b517c7b,0xb4be76c0e12d8adabc16c8927c6a611c,0xb4d6c12d12d8ad8a6c8ad1a6c12d12d5,0x12da17c8ad6be07c39d93b607c0e12df,0x9c07c5a66994b199393969888b27c12d,0x6c9943dfb6c992a6c99376c43d926c09,0x92bb27c43db17c6999807c990f6c995d,0x137c99037c5977d0e43d99ded9939696,0x99f76c99476cf56c9943d43d99bbd16c,0xd0c6c43dded9a6cded796c43d43dc86c,0xc43d43dc17cded696939697baf6c0e43,0x9b8cf30990437c060109900084b7b327,0x717c0907c0bf6ce903eb6d6c31c6c2e0,0xe16c737c0637c03000537c003bd27c30,0xa6c0896c0fede5f9cf066c3fedfed0bb,0xe5fe91f6c3eb7d6cfedfed3dcffed03,0xd2d96d2b88b427cfed3d17c07bf07c39,0xcd2d08a37c932c937c11041c166c837c,0x41cd2d88e37c932c8c37c266c932c456,0x7c03f572ca37cae0c8837c8147c932c0,0x2c88888747c572c8547c0e50dc26c834,0x112a2a366cbb6bb37c96dd2d88d47c57,0x57ce31cbe0c157cb6f0cf59592a3962a,0x66cab447c02a557c672ce31c8357c2a2,0xcd0c157c5a5a7bc37c8657ca5f5a07d4,0xc8d57cc0f031c888957cc0f857cc0f99,0xf031c88067c22c0ff57c2647c031cd37,0x3d0857c656c8467c080d002a367c22c0,0x766c73d102a566c667c18d11d2d756c6,0x6c3257c9a9a947c66f2d51d1e37cdf5c,0x888867cf2d2657c866ca32cc6f767ce2,0xd2d067ce67ca66c002a36d08c67ca32c,0x6c9bf37c177c50d077c2f67cb66cb3d0,0x77c593939d11c6341c188377c2277ce6,0x41c5ba57cf66cd11cb56c036c02a38d6,0x7c50d28977cd11c341c8777c50d867c3,0x7cc90cc90cb77c272db57cc56c798a17,0xc7979b47c69ba441c8a8a047cff5c2c7,0x77cc90c441c4b777c50d967c3bb0d357,0x7c40d40dc47c11541cd2d8087cd2d18e,0xc50da67ce32c4bc57c6cfe32cd56c045,0xa30d96df2d228d8287ce32c541c3b877,0x6d772c741c487c2487c28dc67c2176c6,0x7c6a6ae47cd90b741c30d30d147c8bf9,0xb977c50d741c7cf711ce56c136ce0d55,0x6c2a08cf02ae902a0587c711c741c2b3,0xbf066c236ce9e9f47c03841c00247c10,0x841c2b3ba77c50dd67c2bf3be57c9cf2,0x7c037f88887c99787c5b157c8587c2bf,0x96872cf57c694c872c07d07d1c87c2b8,0x72c07d888d87c55d07d255d02a2155d3,0xd1d87c22657cb5f8397c02a8197c55d8,0x57c9933da97c224d1c88797c38597c33,0xa7c22c5d88d97c28b97c233d2c87c29,0x787c2757c994cc5dc5d33d33dadf336c,0x61e33dadf397c2b87cc5dc5dadf1a7c8,0xd887a7cadf85a7c24a7cc5dc5d82a7c2,0xd5f972cdb597c07d067c88aa7c2c5dc5,0xa7c01df5ab97c1dffd0ce87cda7c157c,0x7c37f0a9f21dfc97c880b7c1df972c8e,0x7c220a6da6d3962a697ca6da72c12aa8,0x7cb57c9938d2da2a2a5b7ca6d131c83b,0x7cf6d8af87c6b7c38d86b7cf6d660c5a,0x660c8b7c2b0d3bea7cba7bd97c660c79,0x97cd8d4bc57c90f331c07d1889b7cf6d,0xcd8d331c8b7c203bfa7c17be97c331c8,0x31c431c2197ca0f431c2225a1e288cb7,0xfb7c2b72c431c1b9b7c225b7c2aa7c24,0x2d57c99c60c0222d1fc8d266221228d2,0x7c2020c7c2c8dc60c1bab7c21b7c2c8d,0x297c3be57ce5ff60c2a01c7c02a5bba,0x8df60c1bbb7c23ab0a7cf60ca97c08d,0xce0c02c7ca1d536cf2f2a32a02a8fb7c,0x2a88c7c0fd86c7c2a80d84c7c0fd3c7c,0xa1d39a1da1d687c467c30fd00b436c,0x7c0fd0fd3cc7c0fd000bc7c0ac7c00fd,0x2d7c080d7c0a1d02af2f59fc7c0338dc,0x67c776c8d7c2af2f7d7c08883d7c0fd3,0xbd7c0a6d2a6ad7c2d31c2aad19d7c205,0xc03088ed7c00992c7cdd7c22aadd31c8,0x2c3c7c683e7c1216c0ac7c2e7c2a01e7,0x7cf0fd80c3ed7ce6f736c2257ccc7c44,0x9392a6c72c1be7c02a89e7c442c8885e,0xadfe0c2afd7cb76c936c2a2a2ce7c2a3,0x6c0d7c2a002afe7c8c72c8de7c05e7cc,0xaf72c8aabf01f7c45d0f7c0dad0e7cc7,0xe7c45dee0cbd7c357c1d7c45d6c7c69b,0x7c11082c000183f7c45df72c3bde7c06,0xbee7c07e7c000d76ccd7c457c2d7c07c,0xe7c2557c3d7c80d36f7c205f7c0082c2,0xcd9ca182c30d416c80dd9d182c7f7c29,0xead1f0ce0d1e7ce76ca36c4d7cead8c7,0x2a0330002a02a08f7c8182c0b2bfe7c0,0xc0304f7c2a0ae7c0086c0dd7c2a7d7c0,0xf7c3639f7c3141d3ed7c586c3186c8f7,0x50d886c0386c33df7c3cf7c41dbf7c3a,0x30ef7c0005939af7c63001010987c37f,0xab2db0d2ac7dc7d0e7c992a0008ff7c0,0xb0def7cc7d69ba582cbf7cc7d8a82d2,0x7ca86c0263d3b0db0d108cc7d582c82d,0x1e7cb86c3fd486ce0d263d8682c21bdf,0xce0d108c03fdd9ca682c3fd30de0de0d,0x92b07d208cd86c208c18de0de0d0b682,0xca42c02a215a3962b07d07d155d667c9,0x86c908c2a08708c8a42c608c07d88308,0xdf5c0c08c0982c02a8a08c00593962af,0xc17d2151d51d3a08c9a6617d096c308c,0x8cd08c10108118c842c018c51d88d08,0x518c0a82c08318c2e010001010396c4,0xad42ce42c8818c496c508cff5c18618c,0xaa18c13be08cd42c0e8ab0db08c7969b,0x128b18c8d42c8]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_2 : List (List Nat) := decSt W_tab 473 [0x50293d7bc3bd1e,0x941c3299ad1bc3e1,0x4ffe20d3c4ab7a,0x116ebd47962df8a,0x50293db488a4b8,0x941c3299ad0e1c17,0x50293d7bc3f42c,0x941c3299ad0e1c1d,0x4ffe20d3b703b6,0x50293db4886d7e,0x50293f5b4d2dff,0x50293db4895d7c,0x50293db592b106,0x12ce3d5e16f6a6e8,0x502a03a192518d,0x7ed3d8b084fcdc2,0x50293db4886d4f,0x2b62a2355424,0x2b62a23557d9,0x50293db4886d66,0x2b62a20c60a1,0x50293db4886d55,0x2b4b85872916,0x50293db4886d50,0x96f5d8af8bae,0x9d1ff0a0625c3fd5,0x550a3fc8ec56cf,0x5995094fde922a,0x7eda9e42bb53015,0x941da0b54e93fcfc,0x502a03a1739819,0x502a03a1739bce,0x50293d7bc3bd1f,0x941da0b54e93fd02,0x516c3c753ce49b,0x11859f01adb18ab,0x50293d7bc3bd19,0x2b62a36892d9,0xea556b5e222ae7ae9,0x7ed3d8b0831144e,0x7ed3d73b2dcf228,0x941c3299aca7bb25,0x50293d7bc3bccd,0x941c3299aca7bb3c,0x50293d7bc3bce4,0x9d6f822218854621,0x553550b6fc7e41,0x941c3299aca7bb34,0x50293d7bc3bcdc,0x141a08d6338e0af3f4,0x50293d7bca99e0,0x941c3299aca7bb1c,0x4ffe20d350a2b5,0x941c3299aca7bb17,0x116ebd478eed6c5,0x50293d7bc3c60a,0x50293d7bc3c621,0x553550b6fc7e46,0x50293d7bc3c619,0xae12b35b0bd73d1,0x2b62a216a79d,0x50293d7bc3c601,0x2b4b4cc281c2,0x50293d7bc3c5fc,0x96f59feae45a,0x50293d7bca9f6e,0x2b4b4cc95b2f,0x96f59ff1bdc7,0x50293d7bc3bd09,0x941c3299ad3de74b,0x50293d7bc40e05,0x50293d7bc3bd15,0x50293d7bc3bd1c,0x2e84fb8da2d943fab6,0x941c3299aca7c62d,0x116ebd478eee1db,0x4ffe20d350ae10,0x4ffe20d3e6cee4,0x4ffe20d350ae1c,0x4ffe20d350ae23,0x192d7407dc61dcc7,0x4ffe20d350adc6,0x6bd8f777cc24,0x50293d7bc427e3,0x5969f7f6905863,0x116ebd479b4ce22,0x122f84615cfa6aa2,0x94938e05766db1f8,0xbc63c94a1b7a032c0,0x65f620c9a167c3e,0xbc77cf8149457b411,0x66228a3bfab14cf,0x94a1af9f4e1cf18c,0x5e1fbaab0086b2,0xbc63c94a1852a4605,0xbc63c28eb779ee79e,0xa4bd449e1e7b86e0,0x5929473c23fb0f,0x4ffe20d3509ff7,0x4ffe20d491857b,0x4fe87573ae2fba,0xbc63f051701147c6d,0x4ffe20d3509fa6,0xbc63c134016c5d352,0xbc63f0517011481fa,0x4ffe20d35ae12b,0x65f6200ad47d537,0x97af44d40d753628,0x93cc8aa778d72c57,0x94938e0576fc7dd9,0x93cc8aa7790d697a,0x93cc8aaed6cf09ad,0x93cc8aa778d6b807,0x93cc8aa77903192f,0x93cc8aa67017e1f0,0x93a482e9e6a8cbee,0x1702c6d11b43e2261,0x94938e0576fc65d4,0x93cc8aa778d6cff5,0x93cc8aa77d62d06a,0x93cc8aa778d6b7f2,0x4ffe20d3e00087,0x4ffe20d3509fb8,0x4fe8767b588136,0xc743e2451dd3a1,0x97af44d40ce64e90,0x97af44d40d1c8bb3,0xbb95c43fbd3fb93a,0x97af44d40ce5ecac,0x97af44d40ce5da40,0x97af44d40d123b68,0x93cc8aa67017e186,0x89e16696f44345db2,0x9c0b5f216cef1465,0x97af44d40ce5f22e,0x97c4cd56cf5c8978,0x5218802d7d8264,0x97af44d40ce5da2b,0x5218802d7d87e8,0x97af44d40ce5da7c,0x4ffe20d3509f4e,0x4a9fe0ed92cf5da,0x93cc8aac016f8ee2,0xa761a000eb2e6f18,0x94938e057699df79,0x93cc8aa6701855a3,0x93a48100bec2f79e,0x4ffe20d6542032,0x5a975723ad4a58,0x94938e05766d7e3c,0x4ffe20d351136b,0x4ffe20d431ef1f,0x4fe875734e995e,0x94938e0576a3bb5f,0x94938e62b259c357,0x4ffe7e0f3d587d,0x98763287b28420b8,0x94938e05766d1c58,0x94938e05766d09ec,0x94938e0576996b14,0x93cc8aa67017e145,0x2dfe1a5bb3efb727e,0x96499e46bd2153c1,0x5069d713520234,0x2b4b7f3882ca,0x9496140f23c267d7,0x52842a80a5fcfd,0x5069d6e0dc0ff5,0x94938e0576996b29,0x5069d6e0dbfd89,0x94938e0576996b24,0x4ffe20d37d004a,0x18e474042e086c3,0x93cc8aa7d1253268,0x9737e96843209a30,0x93cc8aa670223189,0x93a48100d0fa4394,0x93cc8aa7d15bd178,0x9737e96843573940,0x51d7e6c8655f35,0x4ffe20d387508e,0x4ffe20d3873e22,0x4ffe20d37d0068,0x4fe875d7858f09,0x93cc8aa67017f1eb,0x4ffe20d350afb3,0x93cc8aa67017f1d6,0x4ffe20d37d10db,0x4fe8757299bb1a,0xc743e13c5f0d85,0x4ffe20e01a7cdb,0x93cc8aa67017e234,0x93a48100bdec0fce,0x1702c6b288b816641,0x4ffe20d35277fb,0x4ffe20dff883f0,0x62c00c3dbcc371,0x93cc8aa66ff5e949,0x4fe8757277b18e,0xc743e13c3d03f9,0x93cc8aa67017e153,0x93a48100bdebe901,0x1702c6b288b813f74,0x4ffe2131f806d8,0x52da4c5cc64be1,0x93cc8aa6c1f56b50,0x4ffe20d37d0058,0x4fe875c4773476,0xc743e18e3c86e1,0x9f3a3b8a331548,0x96493290b02f7ca2,0x94938e05775bfc30,0x5156b430aac322,0x5069d79e164475,0x964bb89a5ceb28cd,0xa102d4f5dddba411,0x96499e46bd28152e,0x60945ae56e1c982e3,0x94938e05772c3102,0x93cc8aa78bc30ad0,0x94938e62b259c8e2,0x4ffe7e0f3d5e08,0x94938e05766d21e3,0x94938e05766d0a05,0x94938e0576a3a8e7,0x94938e058341257c,0x93cc8aa670221f18,0x2dfe1a5bb3f05b051,0x3e2cfcdbb4f6f2e,0x3e59664e0e407bf,0x72e125e77e7631df1,0x3e2d007d4c1ad3d,0x3e37d6ee82a8576,0x3e2d007d4a65dbe,0x3e2cfcd88d98283,0x94938e092ed86d77,0x94938e0579220665,0x94938e62b2f34aaf,0x4ffe7e0fd6dfd5,0x98763287b31da810]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_2 : LevelNA s31_T 8 s31_d_8_2 := levelStepA_fast (nl := 1980) (nx := s31_x_7) (decHints s31_P 3864 [0xe30d596c02a130d59396052c288d18c,0x21028c30d8052c30da18c13bf08c052c,0x8c8bf128c18d8b82c12130d118c218d1,0xc1b82c30de0dc08c6ad9cab82c696c70,0x6c808c106c000228c0bb82c30d30db18,0xc228c0252c02bc18c1218c3e03252c89,0xf312a08c41d641d328c4a6c51d41d216,0x8c0ab41d628c552c528c51d41d428c27,0xba84df928c82d828c7a6c8a82dabf172,0x82c8a82d1428c4df8a8a82db08c4df69,0x2ce0d2628c2c08c73d10282da28c4dff,0x292cd9ca092c8a6c30de0d416c73d809,0x6ce0d0b092c30de0da28c1292c30d30d,0xd28cd36c33e7c9a9ac28c651d1b28cb3,0xcb3f888f28c0ef2d497cba6cb3faa6c8,0x33d638c33d1538c767cca6c8d28c8338,0xb36c8c38cd52c888838c3738c2633d66,0xd88f38c17d0e51d13328c9a6da6ce38c,0xc1b6c638c548c3e7c8348ce52c248c51,0x48ca7d3a7d9a6f52cf38c51d648c1328,0x3f48c2b6c8d48c062c8888848c062c37,0x3258c41d158c36058c36363748c3141d,0xd558c1a08c597c458c257c4b6c33358c,0x8c32752c9a6058c6a7da7d852cd08c51,0x848c3141d3c58c5b6c88958c752c8865,0x6632d8068c1f58c3323e58c41dd58c32,0x8b6c32d6b038cb5d2cf3368c2268c32d,0x2d8468cbabf7c6e7c797c967c9b6c32d,0xd048c888b68c0e32d8968cb5d88668c3,0x6b948c0ebbb5d428cb5de08c32d32db5,0x8c32d32d88f68cb5d6ba5b658c32d32d,0x2c16b138c51d151d11151d151d188827,0xa48c48d48d141d7e7c897ca67cab6ca5,0x8ca52c185b9b468c6141d758c41d141d,0x8c3e78c66ca9a9aab61888a78c41d887,0xd4b078c4bc48c1ecae7d248cbb6c6b23,0x8388c6caca94df3dcae7d888f78ccaf3,0xf7c8e7c997cb67ccb6cf3df3de7d046c,0xb858cf3df3de7d528ce7d018cf3df3dc,0x8588ccacaf3df3d778ce7dab568c6ca4,0xa2118c2c67cdb6c329a9a266212788c2,0xacabbf2988c2888c4bca4b278c2a58cc,0xfd6f7b338cbbf146ca88c29a66d66d6c,0xf628cd6fd6fbbf348cdf7c9e7ceb6cd6,0x78cbbfbb668c62d6fd6f4bd48c0ecabb,0xc2336e88c313d88c38b88cd6f4bcaca9,0x41d478c3b58c333e48c3341d3ae7c1c6,0x6c198c333098c341d3f88c3b88c3588c,0xd448ca97cd67cdcfc52c37b438c41d24,0xc41dcb768c63b7db7d341d218c41d341,0xf1df298c2a2f6c2b888cc52c35b3ba78,0x7f458c37f1398c2ae67c3f6c262c9937,0xa4f6c88698c837f8498c0a6d205a3963,0xa41c998c4e010558c12a00da7c298c2,0x2c98c030b98c0230005f6c00a98c2a,0x98c462c8aea7c498c357c6f6c8d98c2a,0xab41c462c562c318c8a998c8ab08c88f,0x62cb41c2a8c0b0db98c462c7969658cb,0xfa7c598c457c7f6c0086a8c01883a8c4,0xa8c088a8c0c41c2a8c2e01758c1c41c0,0x7c8f6c22a02a59396d41c18ba8c2a2aa,0xa8c02ac98c392c958cd41c551c518c0b,0xc2a58c30d2036d32ada8c392cd41c3b3,0x98c557c9f6c020e0d36d492ce41c8ea8,0xad9cae41ce41c592c30da98c30dc08c6,0x2020001bda8c692ce41c3b4a8c0692c6,0x305a8c000b58c333e02b7c898c2abf6c,0xcf6c000250de8f01b8c3963100b8c2a0,0xc00330004b8c03082b8cc58c002df6c0,0xb8c200330085b8c3e0363ae02f67cef6,0xd9b8cbad5b8cb0d3b8c107c08b8c0007,0xcba6b8cb0d851c851cd58cbad8a82db0,0xb3d22b0db0dab8cbad851c82d0b0db98,0xb8c027b8c20ea51c2e0d24b8c207c1e2,0x994cf91d8abb8c8a2e0d792ca51ce0da,0xc8a3cf00cb8c2a2618c91d396892c18a,0xc91d728c8a8a0f7cb77c017c91d99892,0x9fb8c9969f6d8db8c91d892c8a8a1f58,0xc02a593939996241c1618c26b7cc77c9,0xde98c268c38d6b7c177c117c38d99b46,0x217cfb8c72d81c8c38d241c0c8c38d28,0x2d14c8c250d22c07cb9d3c8c441c7b7c,0xc8c2272db9d6c8c72d02a65c8c2b9d27,0x962a112a2a02a1f7c998c8cb2d8ac7d7,0x9c8cb2d0368cb2d2a2a99c46c22ab2d3,0xbc8c45db0d317c8c8c02aac8cb2d992c,0x1b4b0c8c20d1120d198d0e8a1dc8c698,0xf7c8b7cd77c417c20dd07c20d98d98d0,0xd8c341c28ec8c20d98d79468c20d82d2,0x7c2668c9b7ce77c517c21c8cd979ba80,0x9dbaacae2d30ddb8c7901de2d82d8c97,0x7caae07cfbe2de2da6f5cfe0dac8caad,0xcb0d2a04d8cfbe2dec8c79aacb3f7c61,0xeb8c6d8cb0d2a0b0d4f7c717c02a05d8,0x7ae6de6d82de46c3b2c8c7a007a3e6d0,0x6dfc8c79768c7abb7cf77c817c7af07c,0x8c828c7d8c818c91d69ba892c4d8c7ae,0x8a8a8ad8c91d91d892c8a8a9d8cb0d8d,0xa818c8cd8c91d892c0e8a868c91d928c,0xc38d99ad8cb0df98c79696999ba241c8,0x8d241c0e8c38d1d8c1a8cb68c38d8ed8,0xcb9dc68c72d8a2b8ed8c72db9d81e8c3,0xd8c8e8c72db9d7e8c2b0d6e8cba84e8,0xcf98cb2d69ba992c8a8aae8c828c9e8c,0x8c2a5d8cd68cb2db0dce8cb2dbd8cbe8,0x2db0db0dce8cdaddad8ee8cb2d992cde,0x69ba1f8cb0da92ce68cdad8a0f8cb0d8,0xada92c82d0b0d3f8cb0d2f8cdad69dad,0x5b0e8c0e20d98d98d7e8ab0db0d4f8cd,0x20d20d82d98d98df68c98d0e20d82d4b,0xd85f8c20d20d98d98d18a798a82d2a8c,0x1dbabae2de2d8a8f8c777cab7c7f8c82,0xe2daaa6fb18c5b1e8caab0d9f8c79790,0x88af8cfbe2d5f8c2ab8c4a8ce2d8278c,0xde2da6fcd8c8ef8c7901dfb0ee2da6f8,0xeaaa6fa28caafbe2de2d4bee8c0efbe2,0xfbe2de2d6f8ca6fdbaa790efbe2de2d0,0xcb0d7a69bab0d8ab0dde7cb0d8009caa,0x7ab0de6d478c7ab0d82db0dfe8c7a209,0xb0d309cb0d009c7ae6d82d0b0d5a8c7a,0x6de6d82ddd8c409cb0d7a7ae6db0d82d,0xd0e7a82dc18c7a7adbe6d5b2e8c0e7ae,0xa7ae6de6d7f8c82d07b797ae6d578ce6,0xd40dd4d1184d84d8509c30d15baf8c7,0x8c84d52dcb7c287c917c30d30d0709c4,0xd30d809c52d84d5f8c2e0d9a8c84d887,0xe30de0db09c40dd4d52d0e84d8909c30,0x84d0e52de0d5f7ca17c52d52d84d84d5,0x84d84d6f8cec8cd930d130d52d52de0d,0x7cd17c0070f70f00fe0c09ce0d52d52d,0xf7f8cfc8c001070fa78c70f000eb7c38,0xca2f02225a5a26622122b809c0070f70,0xd2d09c24f0ca2f509c0d8c22a2f22e17,0xc9f0c99056c988c741c6a2f17c962c28,0x50d487c59599939628d1e09c2487c027,0x9f0c28d609c38d1d8cea8c788c28d02a,0xd002212d61cb0f26622019c2f09c28d,0xd8f8c1fa8c2b0f30d22b0fb62c127c3,0x2b3db3d2662212219c2119c2b0fb62c3,0xb92c78fcb9f8c0222a278f128c2227c0,0xc02ae932e0d2a0e41c2a88c2c92c32a2,0x93d00b0bd09c319ce0d2a0e0d0b8cb88,0xde0d228cfb7c587c427ce9e9c2d3393d,0x230d211d93dcbaf8c293d2b888c93d11,0xa2f4f0c22519c2e0d2419c4f0c2caca2,0x19c2619c4f0ca2f909c2d8c22a2f527c,0x727c9f0c627c256c719c962c962c28d5,0x28de0d919c6a6a962cd91b28d30d819c,0x2b19c2a19c9f0c28da09c1c8c3d8c28d,0x2b0f2230d2d19ce0d22c19cb0f2caca2,0x62c30ddf8c22b0f30db0fb62c827c30d,0x29cb92c2caca2230d2f19c2e19cb0fb,0xbef8c2278f78f927ce0d2b92c222719c,0xa27ce0d2c92cc92cd92c129cb92c78fb,0x8c06ad9e0dcad92cd92c30d0ee0d229c,0xde0d329ce0dda8c2e0de0d8d92ce0dff,0xcd27ce0d129ce9c2d93d11dd9cae0d30,0xde0d009c011d11de0d93d11d0ee0d8f7,0x1d11d93d0ee0d529ce0d429ce0d11d93,0xe0d356ce9c2d11d0e93de0d2b2b619c1,0x11dd93e11de0d93de27c11d11d93d93d,0xa99011d11d93d93dc09ce0d109c4d8c0,0x5d8cd88c002a2729c039631629c02a02,0x6929c23201002829c2437c0329c0302a,0x330a29c02a537c1e022030209c02023,0x37c000529c0302a6d8c0f88c02ab29c0,0x409c03d29c2a3198c1e02ac29c1c7c6,0x5f31a38f29c6b2fe29c39f4f2a319c03,0xd239c1a3630a139c121d3e29c21d31a1,0xc7ad009000905900f29cc2f333339c21,0x39190095907ad39039cc8f009030439,0xc80f0639c030539c7ad59090393a3a90,0x6d739c0d8f6935feb58db58439c69239,0xd190903a8839c3a900391900259e8f00,0x4393a0aa9f919409590b39c030a39c06,0x9c39c0a2c294f92c19494454cf92c598,0x9794a39c460d4b94f8f09d4192919424,0x63108aad6a390049d39c1a2c29409d1,0x5a95eb5095919e39c0308c39cd9d191e,0x3a2c29515deb5294919f55909f39c398,0xd5b9515d54149cf1dd39c0049c49049c,0xa2c2915d5549d54c49515d795249c560,0xdd3d01d01df1d349c69badbad49349c3,0xf1df1d4a2cd3d01d079e3d4a2c4a2c71,0x1e1c710d4449c14a064c7421114af54c,0xdf7d4a594cb44549c0b23e1ca97fa1b7,0x10d274649c2114ae2f7f5df5d1c4d8f7,0x9cd544549ca90b23e1c210dfa4a1e1c7,0x2c799cd43f39f89cd5a2c749c44a544a,0xa2c9cd849c43f29cd49ea774c6960d5a,0x7d21909b49c39bb2a920b2a9228949c5,0x2ce0f849c22e0f6a2ce0ff7d2f7de0ff,0xd1c4dc4de8dc4dc4d39acdacd8c49c6a,0xc4d2e8d081d67a2c155d7a2ce8dda1e8,0xaf5df5dfa8b19fae49c7a2ce8d1b949c,0x65f0c98a2c7fa8a2cfae97fa755ff5df,0xc112e5c10e5ce49c8a2cfa1ba49cf5d2,0x4d4e5c394f49c19db4daa2ca910179a2,0x153d49f0096f24d7e5ca93945e5ca942,0x53d01aa2c110f5c9a2c71711ce5c059c,0x4de9da0db4db4d5aa0db4d8e9d0b253d,0x259cb4d8e9d159c189c0db4d23dca2cb,0xc454ea2c459c54429d1f5ca9394f49c8,0x2c34d29db934d34d774c792f5c34de64,0x5c48559c34d829d159c149ea34d60dea,0xc24d074c1984759c3a0aa9539a92595f,0xdcd1b259c124d24ddcd24d24d8dcd6f5,0xb2c065fe97f5c0174c8b1900859c24d8,0x4859c01b2c01b359c1c91b2c07000701,0xc02b2c89959c9a2cf06c1170e06c7274,0x9092393a0aa9f9fa5970924b2cf943b2,0x59016c0974c09b59c5b2cfa2a59c2095,0xb2c08c59c3909093a0a03ba900397002,0x9cd923dc0d4b2c0b2f59c9bf09e59c06,0x9c447489169c7b2c89069cc0d70e89c5,0x9c8b2c294069c72929d59c460d4abfa5,0x69c81d169c7000681db59c6a39002926,0xd649c1a816c369c9a2c11616c09b2c02,0x7d153f59c62d660a916c53fb74c1ed99,0xf769c62d88469c62d21d369c27d127d2,0x45569ca16c1469caa2ca917017869c53,0x74c8969c75f869c8d16c90d1669cb16c,0x9c53f62d162d3627d969c99d026c53fe,0x449c99d8f69c53fe69c62d8c69c21db6,0xd21d99d126c53f89f53f1179c99d162d,0x7d162d162d11162d21d959c62d127d27,0xf18679c62d188379c99d21d121d279c2,0x10104a01b69caa2c101cbf879c21d53,0xeb2c0db2c08979c00db2caa2c000a90,0x5bc69cfb2ce9dab07fd9fb2c4a19d19d,0xdbf158c79cb4dfb2ce9db79c1979cb4d,0xb9f7debf24d99f01f5f390c2c58b479c,0xc2c29db79c1a79c24d6bd69c0c2c29d,0xc391ca91f5f4af69c926c4118f79c24d,0xc2c69391ca26c34d384ceb2c4189c391,0xf1e0289c34d391cdcd1bc79c134ddcd1,0xbd79c16b079c2c2c702c2cf5db26c095,0xd4b2c389c1717436c727289c02c2c01,0xc2c00536c3c2cc1d3b2c10102b2c889a,0xc008589c5c2c0a9014a1cf0784c489c4,0x80e89889a0d6c2c4a0989c05c2c08789,0xc89c7c2c898a89c72b2c8989789c7c2c,0x8c2c2929889c4b94836c419429419489,0x44ac2ca94a944a29d89c9c2c294a89c7,0x89cac2c294b89c7bc2c2929494936c29,0x88c89c73b2c00cc2c1000101c4d0029e,0xc2cf0d099ca0df0d0b2f89ca0d0cc2c0,0xcdc2cf0df0df7df7d89c0d199cd923dd,0x89ca0d8299cdc2cf0df0d44af0ddbb79,0x943f8599cec2ca0d499ca0df0d4af0df,0xcf0df0d44aabe1ddb159caa8ec2c43f7,0x80d2cc4d6ac4db4d4bb4db4d8799cec2,0xb299c14ae4dc89c0d2ce4de4dc9d169c,0xd2d2cf5df5de9f5d1e89999c0d2ce4d3,0x893b399c74ad79c2d2c8989359c11d87,0x4f49c3cf4549c775a953aa95999c2d2c,0x9c143ba93b198a99c3d2c44f89ca9454,0x2244d4419092393a0af924222b99c7a9,0xc4f99c1e4e99c1bf94f98c99c4d2cf94,0x25924d80a9c3d2c4099c4f94e79c4546,0x24d6d2cf94199c19093a0a54d4f94144,0xdc99c6a24d24d3924d44f99cb942a9c1,0xc7d2c71d71deb081d67d2c91d0a9c171,0x298b193a9c7d2c71d71d299c1471dd89,0x9d2c2a9c0c98d2c291a9c729d99ce929,0x9c8d2c2929399c74089c8d2c2929946c,0x4a9c295794529b99c771da99c14a973a,0xa9cad2c4499c454459c4cf749c545445,0x4599ceb2c4b54da94f4da91e44a34d85,0xb2ca9a9297294a5b9297a9c134d4b54d,0x299a9ccd2c2929699c72949c46c8a9ce,0x9c01d9a9cdd2c15a9c171dc4d690e34d,0xc71d71d799c1471df1d269ce3ddd2c94,0x9ced2c76a9c729f5d29294929aa9cdd2,0x899c74659c7a22ded2ce46ca49c00d7a,0x2c0038fd2ce49cc2d5e0aa9ced2c2929,0x9c5511694cba9c10e2c05b8b999c710e,0xf1ca9c5bdf51e2c969c1ac5fbdf1a5ca,0x994cc5d1a0b9c5bdf8ea9c51a3da9cbd,0xb9cc5d5660a5ba9c5c5d51e2ca69c21a,0x55a9f01b9c555a4b9c5c5d82b9c51a51,0xb9c95de5f2bea9c76d90f550939da9c,0xa6976c9a2c1971175b9c203980dd9f2b,0x369ceaf660a1f59ca76ceafea4c5b9c1,0x6c0406b9cd9bb9ceaf88886b9c971c35,0xf76cc909b9c1d76c8b9c4c76c07b9cb7,0xd353321d31a286c3fa4c5bb9c0086c69,0x8b190005333db9c21d5cb9c3636121,0x6c32b4c89d9eb9cd9cb9c0090305eb9c,0x3530c9c21dfb9c63635363621d21d568,0x3df052c9c0301c9c090055986c04b4c3,0xd9c0d1c9c3fdd93fd3e2cfb9c2e2c3df,0x509c7d5507f07f3c9c3fd82e2c0d93fd,0x2c3c9c0569c7d84e2cc86cc7d6b4c509,0xc39996c4c9c2116cd8b4c51c2cc7d84e,0x7dacf53f9b4c62d4c9c1a527db96c5c9,0x62d35c9c62d660a21d147f562d6862d2,0x910e96cac9c53f9c9c62d886c9c53f0e,0x1aa2c1010]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_3 : List (List Nat) := decSt W_tab 473 [0x94938e057706a3b0,0x94938e057706a934,0x94938e05766d0a68,0x93cc8aa78bc2f2dd,0x2dfe1a5bc5aa68416,0x93cc91862efa6ded,0x4ffe248bbc029d,0x4ffe20d3ea38d6,0x93cc8aa78bc2f2cd,0x4ffe20d3ea3e5a,0x4ffe20d3509f8e,0xc743e2580a0e7c,0x94938e62b2c01590,0x4ffe7e0fa3aab6,0x94938e0576d36e91,0x94938e0576d37415,0x93cc8aa72d25cc96,0x9493924d3be50829,0x94938e62b4120dc3,0x94938e64d0c6c3f6,0x1fdff54197c9e769f6,0x9496140f5638421a,0x52842ab31bd740,0xd35f4397eb9e02a,0x5069d71351ea38,0x5069d71351efbc,0x5069d71358c3a1,0x94938e62b259b0f1,0x5069d6cdf6968d,0x4ffe7e0f3d4615,0x94938e62b259b0e0,0x18e479d7ea0cc8e,0x50026898c89d4f,0x4ffe7e10f5a2e9,0x4ffe802daa591c,0x114061dfa8bd5564,0x2b4b7f386ace,0x4ffe7e0f3d4605,0x2b4b7f387052,0x2b4b7f3f4437,0x4ffe7e0f3d4617,0x2b4b39dd1723,0x4ffe7e0f3d4606,0x6c3633646464,0xabbc0ba4fe960c66,0xd38bad0a44e78bb,0x9496140f23c24fdb,0x9496140f23c2555f,0x9496140f23c92944,0x94938e05766d0a70,0x98763287b2840e50,0x2e48b4d9c81679f89,0x5cf244288f7294,0x52842a80a5e501,0x98763287b2840e40,0x52842a80a5ea85,0x52842a80acbe6a,0x5069dab8d7ec63,0x1868b0a993f70ddf8d,0x94938e05766d1a78,0x5069d6e0dc0e15,0x5069d6e0e2e1fa,0x94938e05766d1a88,0x4ffe20d350afae,0x94938e05766d1a79,0x18e474042b43627,0x94938e05766d4143,0x506b631f89bdc9,0x94938e058314c7f1,0x2dfe1a5bb3ed952c6,0x94938e0576ddb1e8,0x5069d6e0dbfd83,0x506b631f89c356,0x141a0916ccf32334aa,0x5069d6e0ed12de,0x94938e0576774b5d,0x18e474042be670b,0x94938e058314cd89,0x4ffe20dff862af,0x18e47404f5be928,0x94938e05766e0aa8,0x2dfe1a5bb3ed97056,0x93cc8aa671d043b6,0x4ffe20d3519fce,0x4ffe20d3509ffd,0x52da40a2633d9f,0x5f55bbe2005d34ac39,0x93cc8aa66ff5df0e,0xc743e13c3cfabc,0x94938e05766d6d9b,0x506cfb05b5188c,0x2dfe1a5bb3f91a7ea,0x2dfe1a5bcaca62dcb,0x194150857e17663,0x3c4eb84e227989cb28,0x9737e96843dfaee3,0x72e893883a3f379a2,0x93cc8aaabfbfabe2,0x93cc8aa7d15bbf00,0x93cc8aa670221fb4,0x93cc8d4a6295da05,0x93a4838d0f912e0f,0x93cc8aa7d37a8622,0x4ffe20d5a6052f,0x93cc8aa7d1251ff0,0x4ffe20d40fcbb5,0x4ffe20d3509fa9,0x4ffe224127bb8a,0x4fe876d3a6e934,0xc743e29d6c3b9f,0x731f4974415eee16a,0x93cc8aaa2eac9353,0x9737eaae94dce857,0x4fff67250cff9c,0x9737e96843209fc4,0x9737e968435726c8,0x9737e9684ff4a35d,0x93cc8aa670221f4e,0xa12c0c29b351642b,0x9737e96845276943,0x4ffe20d5578088,0x51d7e77902172c,0x2b4bfd5f4879,0x51d7e6c8654739,0x9737e968432087b8,0x51d7e6c8654cbd,0x51d7e6c86c20a2,0x9737e968432087fe,0x4ffe20d3509f43,0x432a2a30f67a367,0x3e3105b338ed9d0,0x3e3105b338ec1f2,0x3e3105b33c560d4,0x3e2faafd2e20b13,0x4ffe20d350afcc,0x93cc8aa670222fa9,0x4ffe20d3874eae,0x4ffe20e024cb43,0x4fe87572a3f8ed,0xc743e13c694b58,0x4ffe20d3509fd7,0x4ffe20d35b3580,0x4ffe20dff8b215,0x4fe8757277dfbf,0x93cc8aa670221f17,0x93cc8abe23dccfd2,0x93a48100d0d823dc,0x1702c6b289e6d7a4f,0x93cc8aa6d4e1a61c,0x4ffe20d3873e1c,0xc743e1a128c1d9,0x4ffe2144e441a7,0x4fe875d7636f51,0xc743e1a128c1bc,0x4fe88d265e9e9e,0x9f3a3b9d1f5023,0x72e11f2c1d9d7d59f,0x3e2cfcd88d99314,0x3e2cfc1ce769743,0x72e11f2c1d9d7fc6a,0x72e14ceed634d59dd,0x72e11dd1678feb0c2,0x72e11f2c1da486d0f,0x72e14ceed634d5f6a,0x3e2d159cde03b32,0x3e2cfc1ce80c827,0x93cc8aa72d25dd27,0x4ffe20d3b719dc,0x4fe8762fa7a66b,0x93cc8aa72d2603f2,0x93cc8c1b5fa85dac,0x4ffe219d28682c,0x991557176a9c3635,0x93a4825e0ca3b1aa,0x93cc8aa72d967497,0x4ffe20d35ae15d,0x4ffe219d32a9b1,0x991557176a9c3bc2,0x4fe8762fb1d74f,0x93cc8aace48353d2,0x4ffe20d6cf0616,0x4ffe20d351b42a,0x4ffe20d3509ff4,0x4ffe20d55af006,0x50022e0dfaeac1,0x2b4d7e229fe7,0x50022e0df96136,0x2b4d7e22a56b,0x2b4b39dd17b8,0x270db6ca82906d5566,0x15230661b25e7db3,0x270db6ca82906d7c31,0x4ffe20d3509fb9,0x270db6ca8290ddecd6,0x4ffe20d35ae13e,0x93cc8aa670147b05,0x4ffe20d350afad,0x991557176a35e225,0x52da4c5cc633e5,0x93cc8aa670147b14,0x4ffe20d350afbc,0x141a08ab16e597e6d4,0x4ffe20e0171690,0x4fe8757296443a,0x93cc8aa670147af7,0xc743e13c5b96a5,0x4ffe20d3799a0a,0x52da4c5cc64a0a,0x4ffe20d3799a19,0xae12b1e5b6967d1,0x2b4b4cf24ced,0x2b3f92887d37,0x4ffe20d37999fc,0x6bd8f7a0b85a,0x2b3f9f25ff54,0x6bd9043e3a77,0x4fe875729654d3,0x562d96bd7331,0x4ffe20d4169a13,0x55cbf4a2e0e630,0xc743e2aa09c8d2,0xb80903bbdd06a67,0x93cc8aa6705c2818,0x93cc8aa6705c2827,0x93cc8aa67181beff,0x93cc8aa671d71788,0x93cc8abe8f1772ab,0x93a481013c12c6b5,0x1702c6b2909a81d28,0x93cc8aa6705cfe5b,0x4ffe20d351754f,0x93cc8aa6705d2c8c,0x4ffe20e05ec3a3,0x4fe87572ddf14d,0x93cc8aa6705c280a,0xc743e13ca343b8,0x93cc8aa6718528f0,0xa800c490a2e01fe4,0x6d6fe05dc1b2147,0x991557176a35d193]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_3 : LevelNA s31_T 8 s31_d_8_3 := levelStepA_fast (nl := 1980) (nx := s31_x_7) (decHints s31_P 3675 [0xcd0a6ca9397c9c5f96c5396c9ce9d19d,0xcd11f9ac9c003a6c34d2a6c15a98c9cd,0xa97da9f97e2c2a92a997d6cd26cdf96,0xb2cc9cacd7e2c297dbc9c219092a93a,0xd53da0d23d8e2c8e2ce9dd94ab4d6cd,0xfc9cb4d8e2ce9d8dc9c1b4de9db4d89c,0xd9e2c34d29dbc9c799e2c5455545a939,0x2c29d1bdc9c134d29d34d49ea34db960,0xdcd1984a93a0a5f939a92591d9c34d9e,0xae2cf90bec9c124ddcd24dae2cdcd24d,0xbe2cbe2c00700cc9ce9008b192d9c24d,0xd1a55c9c55a6c0be2c080bfc9c1007c9,0x1d621d0a62d62d5f59c6a6cce2ce9f21,0xc0d2e2c21dce2c5d9c62d21d83d9c312,0x9a6c90d7094d9c5ea7a6c6d9c03d9c89,0x7d9c667c6c66c6c27d3c6c5661a3c4c5,0xcf29c8d9c1adc6ceaf5c4c5656cc6c36,0xf67d9c60aa71c15c9c356eaf6de2cb69,0x31aec6c36c4c8dd9ceaf8889d9ceafea,0xdc69c1e1a3330e9c21d5fd9c3121d21d,0x1e9c64b9d9cd7dc71c5bfb9cd7dd7d39,0x578dfc6c26d7c4c365566584e9cd7d88,0xd7e9c526db1d3b1e9c65ad9c26d57c9c,0xfe2c57fea9c5cd0d6cfe2c8c4c62d162,0x9e9cfe2c0b2b2e9c621dbd9cfe2c21d1,0x8d2d6cb1d9c4c3a665db1d65d1d6c668,0xbcd9cb1dccf7b0c9cb1db1de69cfa9c8,0x1565ce9c5be9c65db1d8e9cb1d3e9c62,0x26d565df69c5d6c26dbc4c3526d53a65,0xc53ee9c3de9c26d65d9e9c54e9c626d5,0x6c2f2c0af0f9c3fe9c33ed9c2f2c36d6,0xe9c621dac9c32f2c63f079c0b9c79d7d,0x1adc4c4f2c1a0a0e1ade9c2f2c81b0b5,0x2c8883f9c1a32f9c1e2c611f9c56179c,0x2d60a8d6c5f2cec4c62d8f9c0a7f9c4f,0xf2c0a62d0a89f9c0a62d0a130a5f2c66,0xa279c139cbd6c9ad1d4ccf9c0abf9c5,0xdf9c9ad30a39ad6b71c0a10a6f2c60a6,0x1d3621d31acd6c32d4c00ac9ad0a0a88,0xdb469c9e1a33330ac21d810ac3630a12,0xd7dc71c9f9c4b6b9c1ad7d39d39dc71c,0x61ad7dd7d2bdf9c39d39dc71c3d9cd7d,0x5b0ac5890acd7dd7d8860acc71c840ac,0x58d5669cfd6c26d5d4c578d3526d6661,0x5e0ac5d0ac26db1d6b40ac58b9c526d5,0xf9c78d23f78d01ac526d558d523ff0ac,0x23faf9c239c78d0e6c26d6d4c26d26d3,0x526d26d2bef9c58d58d23f4d9c26d26d,0x821ac26d26db1db1d11ac23f50ac78d6,0x9c5cd3cd5cd62d11162d162d62d162d1,0x157f57f21d5cd1e6cfe2c7d4cfe2c14f,0xac5cd6121d121dff9c57f121d9b9c62d,0x171ac660a1a61ac21dfe2c181b3b4b60,0xd0a679c2e6cb1d8d4c5f9c0a381ac0a6,0xacb1d41acb1d2b30ac0a65d0accf0a65,0x88d0ab1ac0a65d0aa1ac0a65d8b88d91,0x39c88d3e6cb1d9d4cb1db1dccf88d3ed,0x5d9cb1db1d1bab9c65db1dccfeb769c3,0x51acccfb1db1d80ac88d60ab1db1dccf,0x3cd4c36f1ac31353e1ac38c1acb1db1d,0xb90ac33300ac321d3bb9c21d379d6e6c,0x9d3322ac321d312ac302ac33c1ac21d7,0x6c2f2cdd4c2f2c37f9c79d21d79defd7,0x21d321dbf9c63f363f63f21deb869c7e,0xf2c32b1b61ac21d4b1ba0ac79d6363f3,0x42ac030532ac2e020398d9c7ad4e4c2,0x507c569ad9c407c032acd99d9c1c9cd9,0xb19342acdd9c2c9c707c194001bd9c01,0x190927ad0ed9c0907c09b8d6955807c8,0x92aad8f2c852ac259092393a0aa9f92,0xdc0deb9cd9c0dd980d979c7ad0b27ad,0xf2c872ac09ead06dd923dc0d481ca0dc,0x945d0504592ac5548b1939c0dc0dead9,0x945d45d6960dea581cb9ea439c52ac7,0x7062ac40d000a90eaea45daf2c1b72ac,0xc0d5d0bf2c0b82ac0900790dd5d00101,0xb2ac1900c966371e0305a90ca07c05e4,0xd2ac40acaad97b32acb2acfd9c050305,0xcf0ddc9c790e16d07fdbaae2acd9cf2c,0x2cf2ac55ae1d72acaa83d50ac1e9ccf2,0xddf2c40d0e76de9da0de9d03acaaaacf,0x982ac52d33f60ac2e9cdf2c2e2c52d52,0xe9cc2ac39dd9813ac52ddf2cf2ac15a8,0x3ac23d23def2cef2ca0d33acdbaa0b24,0xaa3c9caaaaef2cc79c77d77d89c0daa4,0xfc0d8963ac07f53acaaef2c13acaa55a,0x90e95dc0d8973ac07f89c0d11d90ac07,0xac5e9cff2c89fc9c11d11dff2cd79ce,0x50d421af53ac11dff2c0b03ac05a87da,0xb1d83ac4c2acb8d1b39455439444b0ac,0xf07c093acc0ac20dd07c183ac93ac539,0x9d0055395395e0acc90c457e4cd0ac7a,0xac5003c6d9c5529d13d017c91d8e4c2,0x5455a3ac591d003c29dd2ac192ac91df,0x317c4d3ac54b1dcbe2ac4b3ac7954544,0x103c29db929d45d69f3ac01ace3ac16d,0x9c103c69d61d417c20d06f0120dc3ac1,0xd20d103cf2ac1529a2ac20d14d11ac6e,0xac049ea7a21ac717c054914ac004ac20,0xd817c7a2af07ad3ac0203ca3acea4924,0x3ac0522d31ac7e9c203c291d9c9ed00,0xc40df9a99e9cb17c83ac117a7a203ceb,0x7d5d54d44ac90d90d303c303c120d34a,0x120d4e2c20d20d303cc17c20dee4cdcd,0x7c016f070070054ac20d303c20d13ac5,0xac01c961acae9c403c00403c40fa5dd1,0xc93ac30ce9c59424f4c54ac0403ccb23,0x93a0aa9f96b0b2285f4c503c5de9cf27,0x5964ac72d503c34ac72d22503c190923,0xac191d603c91d19eb50991d53a855152,0x95b1d189c6f4c55574ac91d603cf9533,0x137c5c994ac69b1d44ac543ac484ac56,0xc2c237c199bc9a4ac1c2c8b19695577d,0x3c774ac07a64ace9b4ac1c2c8b197a1,0x3c289c337c7a7f4c7a94acc9c9703c7,0xc4ac28f4c7a703c54ac7a53ac057a7a7,0x90193ee9c1e030b8d09e1ac09d4acb8d,0xed9f4c190a4ac39309b63ac19b8d3901,0xb19005ac537c1902ac09f4acb8de4aca,0x73ac019019fe9c00030b8d0190012ac8,0x80d9af25ac0f9c15ac737c0b4ac0309b,0x921b17fc0d5943c2c19fa80d735ac200,0x2cfa590945ac393af9fa597faaaf23ba,0xf454544190b2fa65ac803cf9f955ac4b,0xd097909d535c6960d903cb955ac09d56,0xc39bb2a925919092895ac903c875ac09,0xd5aca03c3b75ac209c0d2f92c5909b5a,0x97fa66f190db03c10d7fabaf17ff9a98,0xdd9d39aadaadfaf5acb03c2b85ac17f0,0xb2b95acd9d090a6d6c03c165acda0d9,0x3c7fae919825cd03c8b190906acc03c,0xc7c06ace03cfa2ba5acd03c0976f0c9e,0xfcaf35acd6d13f4c7c4c2c1900716ac2,0xc316ac489c01f301f0a21d870c5c7c13,0x26acc0d870c13f8836ac870c26ac681,0xf2fcad9c7cfb3946ac07c7c36ac46c7c,0xa93af903970025986ac0bc7c866ac06d,0x7c13fc25c00013c0f9896ac00039093b,0x3f21d86ac39ad13f13f589c66acd6ddc,0x21dd6dffdd6d8f6ac13f888b6ac313f1,0xd1b389c3d6dec7c9add25c9ad317ac0a,0x1f3321d21d321d0a301f9ad39ad0a21,0x39ad367ac0a57ac21d8827acd6d3330a,0xd96ac07f5a89ead789c0b206d06d77ac,0xc887ac09b3d7adc0d23d5bb6ac113ca0,0x4547b37ac5440d7c193948a7acead113,0xc6ac213cb9a6ac535c791d7c45de25c0,0xe7ac45d213c3b87ac1b6945d45d60d6b,0xd6ac313c017066f40d2d7c0f25c0a908,0xd7c093008ac0313c2b97ac0970090d6b,0x90981d3a3a413c0aa9f93919259f6ac5,0xac09cad1c2ccad989c6d7ccad135c390,0x7c0235c8b19090918accad413c0b2ba7,0x2bb7ac9bc95b07ac3700190076fe97d,0x98948ac513c89828ac1989be1c18ac03,0xac613c29428ac1949fd7c58ac498b190,0x578ac713c29438aceb50e7c841984968,0x13ca0d88ac89c0d0b203080b48ac1900,0xd981cc0d28acb89cf92c0ec0dd923d8,0x92df38acc0d89c0db8ac813c898ac098,0xaa83d913cf0d069c09d7909d898c8ac8,0x89a0d8f8ac913c3b98ac480d881c87ac,0x80d898997ac52d33fa13c17f40d17f0e,0x9c6ad9dd9eadead8919aca13c2ba8ac7,0xc080db81cc9d48acc89c4fdb13ce4d16,0xe9c0d89c0d89c0d8929acb13c0b2bb8a,0xacc0d1980d89b7acdb87dc0d8989d03c,0x90939ac393af93b1925929acc13c8909,0x9acd13cf92988ac7f909294be7c29a9f,0x40b49de7c544694e13c4294794429094,0x29d5d40d291bf9a94959ace13c2998ac,0xa8ac7092929ee7c29d5dd5d190df13c7,0x9ac081d81d6acad39cad2969acf13c29,0xc009d81c81d68ace89c81d81d6023c14,0x78ac81d029d5d74419781d023c88bb8a,0x940f7cab13d1919297294584929eb519,0x2979ac123c2929c8ac70e29c7ac123cb,0x3c89ac4d8ac0951f7c5448c2c2957945,0xc2f7c85ac61d789ac70e29b92999ac22,0xd29a9ac323c29e8ac74d7ac20d14d323,0x71d269c95ac01d00b79ac0dad6945d45,0x519b9ac423c3b4bf8ac04c81ce3d423c,0xea22dea29294f7ca5acea29194929549,0x4d0001100b9ac523c294909ac194f7ac,0x81d00623c2b3b19ac07001623cf5acd,0xb9ac81d29ac1900330006ac81d1e081d,0xc723cc0d15de1dc0dc9ac38acc0d8930,0x23ca3d563de1daa83d823c6ba3d79723,0xdc9d48ac6a782cd90e3fde1de1dd9ac8,0x5dc9dc9d8ecdd9ac063d4fda23ce4dec,0x69b23c8cdc7db2d415d78ac81d0b2d51,0xc7df4df4d0c7db23c8cdc9acf4db2d1b,0xc23c71dd3df1d01d81db2df1d81d690e,0x9ce9ac895bf1df1dc23cd3dd9ac05e3d,0x83d8d23c79d23c0aaca3df9ac6ba3d06,0xca3d1aace23c6ba3db973df0d6ba3daa,0x4fdf23ce4decd169c6a192cd9292c292,0xf9709ecdf23ce4decd1aac173de4de4d,0x28c29033c1919f91919f9a9f948494b9,0xac133cf9b9e9aca929296d9c133cf947,0xea71dd3d269c2aac081df97098cd292a,0x29f9ac095828c5aac560d54aac53aac4,0x33c294033c494929494929296aac233c,0xaac133c290aacf9b929928c29297aac1,0xacd3d6aac694df4df9aac4ea7aac4298,0xdd3d1aac1b971d71de3d333cd3d01d8a,0x393a0aa9f95919c1d24c1d4d3d333c71,0xadb02c0b2c1daad433cfa2aaac219092,0xac1989ead89d980d06dd923d533c889e,0x9393a0aa9f919425989ead533c898ba,0xcad633c294baac1949cad4cadfdf3909,0x9445d460d4b9445daaac419429194849,0x7c9338fdaac0a4945d733c294caac196,0xd67dc93c9c9faac0aeaac330ec96c936,0x9833c833caa1ceaac1e892e67d898967,0xbacaa1c898980bac62e89933c933c5e8,0x9b1d6c90a7293bac67d8989833c833c2,0x49b1db1d05dfaac2929b1d84f7a1c194,0xbac29295bac7a1c49b1d4bac290bac49,0x9490eb1d2b7a1c29294949b1db1d05d6,0x29291bac7a1c62e49f9df9d49491e294,0x9c9224c9a1c7ec94949b1db1d7bac05d,0x3c9c91b0b2bac9a1c66ec9331ec9333c,0xc561ce1d7b0bace1dcaac898bacc9c93,0xaaaa83d1bace1db33cb33c6ba3d79561,0x93bac419abace1de1daab33ca3d69b3d,0xac19495529b2d53909093985a95eb525,0xb95dbac55bac48bbac49b2dc33c2958b,0x9bac5549b2d49b2d5bbac695b2d560d5,0xdf0d0b2499cf0debacf0d49b2dc33c29,0xc0e13d89890cacc0dfbacd923dd33ca0,0xf0d5a0de9acf0dc8acd2acd33cf0df89,0x33c599c0b2aaaae2acaa81cacd33cf0d,0xc0d23de33ca0d3cacc9acaad9c2acaae,0x6cacf0d723c5cacdbaae33c4cacaa489,0x923dc0da0da0dc0dc0d63dc0d0b2d8ac,0x33c8cac15d0989c0dc0d699c15d7cacd,0xda0daa8bcac09de1d2b6cacc0d9cacf,0xf0e61d892b4cac52d33f73f40d61d0ef,0x8dcac73fb979a3de8acf2ac161c73f73,0x9d9cac4fd11fe4d1cac6a01d0eaadbaa,0xc6979cbf8ac11f11f1b1c799c01d01dc,0xd09ac89c0d0dace1dc0d89fcac11fdca,0xd87dfcd892cace900d1dace1dc0d89e1,0x903acbcffcdfcda3d899c0e00d5cac11,0x2dacaa83dd33c7913dfcacfcdecac497,0x5dacd33cf0df0d13d4dace1d3dacf9ac,0x7dacd33cf0d5f0df0d0aacf0d13d13d8,0x3cf0dadac8c6daa9dacaaaae33c5dac8,0xdddacaaaae33ccdac4aae1dbdac83de3,0xcfdacaa83df33cf0df0dedacf9ac7915,0x82eacf33c1eac5c0d0dac15de1d8b6da,0xe1d2be1d794eace1d2df2dfe1d5b9dac,0x9e1daae1daa83d6eace1d343cf0d5eac,0x73f61d61d7eabe1de1d7eac343ca3d48,0x61ca3d0e73f4e61da3d3bcdac161c73f,0xeac161c73f73fb9f0da0df0d796ba3d1,0x11f11f1b1c7dac01d01d8eaa9eaca3d8,0xa11f11f1b1c1aac11f11f3e01d3b2eac,0x1d8aeac11f11f8eac1b1c69aadbaa79a,0xd3eacceacaa83de1dabe1d7900d98ace,0xa3d49e9e1dbcfe1dfcde1da3d0e00de1,0xdfcde1d2be1d00d00ddeace1daeacfcd,0xddacbcffcdfcda3d8dac00d00deeace1,0x900d7900dfcdfcda3dbcfa3dfcd4e00d,0xd8e52dbeacbcffcdfcd9eaca3d4900de,0xdecd443cecd19ac443c443c3ed4d5ee4,0xcd443c443c8eacdcac152dd952da0d52,0x23acc61caa1c543c4ea5d00fe89feace,0x3caa1c9eacecac789e989889aa1c543c,0x4dc9d0facc9d6ac2dd911dfeacc61c54,0xcc9decdc9d29acc2dc2d0e11d4fdc9de,0xc2dc2d11d11d643cecdaeac0e9c9d643,0x9c3ec2d6e11d643cc9decdc9d1facc9d,0xfcac011de911dd911decd0e643cecd99,0x89c0d895df0b2643c643cfeacecdbeac,0x1980dc0dc0dd923d843ca0d2fac89c0d,0x35d63ac0b211d890fac843c89c0d0dac,0xeac19d9c0d89c0dc0d23d35d88989c0d,0xc89c0d895dfe95df0e89d911d943c89c,0xc89c0d1dac1989c0d11dc0d843c893fa,0x89c0d35d73ace9a43c11d0e891fac843,0x4facc0d11d943c89eeac1989c0d35d0e,0xf61d4b954a4f440915d45444544d413d,0x3d2a9213d00dc4f00d01d48f01d61db4,0x44db43c419095fac393af9a959da5c21,0x61df9a9244d86facb43cf944d7b13df9,0x43c7d5d3b5c190dc43c40d61dea5c94f,0xf01d3972d72d88facc43c44d40d61d2c,0xd6a01d2d43c081d6d43c16fac6a01d60,0x7cd00d8b1919098b19afacd43c8fac72,0xd2e43c4b5c0c9e43c77face900dfa5c,0xc5545455545255aface43c9fac00de90,0x549bb8c295ea1ceb5bfac0db577554fa,0xc29ebac0e49295495f6f5f43c54a9c29,0x454bfac49cfacf43]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_4 : List (List Nat) := decSt W_tab 473 [0x93a481007edf69c0,0x1702c6b284c74c033,0x93cc8aa6718528ff,0x4ffe20d3517728,0xa800c490a2e01ff3,0x5aed78ffcd993c,0x6d6fe05dc1b2156,0x4fe8757277a678,0xc743e13c3cf8e3,0x991557176a35d1a2,0x93cc8aa9d00f5509,0xaa05fb63b7e1da81,0x9915571776dd8f9e,0xb33ae27e6acd2416b,0x991557176c097df0,0x4ffe20d5244b69,0x99215e5da21bcc28,0x52da4c5ccd0d4e,0x991557176a35d185,0x6101052367ced33,0x93cc8aa671aab64b,0xa64b200569b746e9,0xae16bac061e969f,0x93cc8abdd1e4316d,0x93a481007edf8577,0x1702c6b284c74dbea,0x4ffe20d3518b7b,0x5a009be274c049,0x4ffe20dff89485,0x4fe8757277c22f,0x4ffe22ac625e60,0x50027fa268735d,0x141a08956b84bec1f7,0x4fe88cd465c8cb,0xc743f89e2b1b36,0x93a481007edf5ea2,0x9f3a3b4b267a50,0x93cc8aa670ae16a1,0x4ffe20d4169f97,0x9e85d700f1893e17,0x1702c6b284d11adca,0x1702c6b29a109f400,0x1702c6dcc2bf550b9,0xc743e2aa13f9b6,0x15408a7e61b5f5dd06,0x93cc8aa7401c48f5,0x93cc8aa7401c4904,0x93cc8aa741a84668,0x4ffe20d4e6de04,0x93cc8aa741fd9ef1,0x4ffe20d53c368d,0x4ffe21b01ee480,0x4fe876429e122a,0x93cc8aa7401c48e7,0xc743e20c636495,0x93cc8aa964def3c4,0x4ffe20d4ea47f5,0xa800c490a2ea6178,0x5aed78ffcd9ec9,0x6d6fe05dc2562db,0x3b3aed415ba64,0x991557176a401318,0x52da4c5cc63978,0x4ffe20d35b17ff,0x4fe875856ab535,0xc743e14f3007a0,0x991557176a401327,0xae12caaa0700fef,0x991557176c09837d,0x4ffe20d52450f6,0x99215e5da21bd1b5,0x5c05670b369f2e,0x52da4c5cd74ed3,0x991557176a40130a,0x610105236872eb8,0x93cc8aa9aa4120f6,0x4ffe20d50fd550,0x4ffe25361b2f62,0xa64b200569c1888c,0x5a009be274c5d6,0xae16bac0628d824,0x4ffe20f2eba342,0x4fe875856ad0ec,0xc743e14f302357,0x2b4b4dc287a5,0x2b4daa49d96a,0xae12b12a1109ce4,0x2b3fb1fa5498,0x6bd917128fbb,0x4fe875856aaa17,0x562da991c875,0x4ffe20d41335a6,0x55cbf4a2e0ebb4,0xc743e14fccf537,0xc743e2a3c53b6d,0xb80903bbdda9b4b,0x5644f897300a,0x4fe875732fdfe5,0x4fe876e04465c6,0x9f3a3c9fbbc9d4,0x9f3cdf2aa7268d,0x4ffe20d3509f68,0x2b4b4cc9a8c1,0xc743e13c3da2df,0x6bd904bfeb00]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_4 : LevelNA s31_T 8 s31_d_8_4 := levelStepA_fast (nl := 1980) (nx := s31_x_7) (decHints s31_P 1754 [0xdefac56a9c2929dfac5a9c71dcfac71d,0x53c19092393a0aa9f9a90b22f922b913,0x5991db95510bc58ffac053c44d44d220,0xd91dfbac19093a0aa9f9f9a9395153c2,0xa1c10bc0db575efac520bc191d153c54,0x50cac7291bf929295f43c5529cb8c29e,0x171dffac6a0e91d3991d2930bcf43cf9,0x253c71da99c71d353c0030bc81d6253c,0xbc8b1940bc253c71d91d1cac159b79ac,0x553c20bc0c9453c72900bce929290950,0x29292cac7529a3ac453c29b99ceb8c29,0x4b3ac4409b2d45444554dc7d40bc453c,0x1d54d2594447ad3ac820dc3ac20db945,0x3cacf991d190991da93af9653c4a9399,0xdf9a954d454dc7d60bc91d653cf9191d,0xd753c8cd20d183ac20d753c3b5c40d20,0xd8b19470bc120d753c54d4cac47d5d90,0xc7a853c7a9c4b5ce97a8b19f4d1909f4,0x853c70bc7a5cac4c9853c760bc7a093a,0x191e4848c8c775eb554545554525507a,0xc7d89ac292990bc0980bc953c2946cac,0xaa9f919590922294940999ac80bc71d,0x9b2d09b0bca53ca0bc15d2259092393a,0xd7cac3909093a0aa9f98b193958a9c25,0x40d29d0bcd5df9a9090b2db53cc0bcb2,0xac70929d5d9c8cc0bc190dd5d729a0bc,0x81db0bc6ab2d3981d29e0bcc53c298c,0xb2d9cac00981d81d9a9c681d1181d81d,0x4194940c9e53c7f943b1c81dd53ce0bc,0xc29bcac49494e3ac405d4294bc8ca24c,0xb24c4194940c90a72945b1c49f0bce53,0x801bc29ccac49494f3ac45fd4294cc8c,0x20d120d0bf0bc45df1d01d80bc21bc49,0x58f061c0e0bc1063c8facd4d0e71d10e,0x29731bc063cdcac8b9d3da9acf5f063c,0x24c7b1c70bc0c9163c9faca5d0e2970e,0x163cecac0bb904ac261c05d163cfc8cd,0x1d81d0f1db9ac081d41bcf1dcad031bc,0x8f761c30dd08bafacc2d0e7a07a51bcf,0x95e90dd31bcfcac8690dd0ddd3daa9c6,0x63c561bc2955d8c579eb55eb554f24c0,0xac09004941bc363c2950dac194556953,0x4909ea81bc034c0971bce949ea495414,0x1bc29ea6d8cea00d291949ea1991bc19,0x51bc363c29491daceb5ea7aea363c29a,0xb43c44513d444d4b1bcea92d24ac0900,0x44d49eac1bc6960db43c6b5c44d44d79,0x15d444d8e1bcb43c44dd1bc13df93aac,0xbc6960deab9b9eaea15d7b5c15d79445,0xd61d44db9ea22bc463c12bcea15d0902,0x4d42912bc86f20d14dc43c8b5cc43c61,0x3c01d01d6972d72d832bcc43c61d61d4,0x1d01d72d4f1d22bce3dd43c71de1bcd4,0x3c00d00dea4949ea84952bcd43c32bc0,0xbc0e00d41bf7a22de43c29f1bcab5ce4,0x3c4b944d513d5b95562bc552bce43c42,0x249eacb5c6960d053c7944dbb5c44d05,0x53cb991da2bc5882bc053c44d72bc13d,0x49ea60d153cb991d91dcb5c7991d4551,0x505d562bc58b2bc91d153c54d2dac91d,0x293dac552e298d8c295d2bc52955a2bc,0x958f2bc505d529295b1bc529e2bcf43c,0x2e290e499d8cdb5c1b05dea1c0e29494,0x5d29294dacea1ceb53e4905df43c0e49,0xd2bc69563c44f2bc494913bcf6ff43c0,0xbc563c7aac4b991d13d91d54d03bcf4d,0x95b95533bc91d91d563c54d5dac54d23,0x663c296dac552929bd8c2943bc5b9554,0xace3d253c82bc01d0e91d6991d2953bc,0xd53bc253c71d71d353c13bcf1de2bc6a,0x294963bc253c71d7dac91d71d58aac71,0x53cc2bc7a22d453c92bc00d2929873bc,0x298dac2929529dd8c2933bc453c29295,0xc4763c93bc48cdf4d4dad54d63bc453c,0x4f4d0dad763c8cd9dac6944ea4469a3b,0xb960d653c91d54db3bc79653c445491d,0xd653c54dc3bcadacf99aac91d49ea91d,0x9b2dea469ea45b2d23bc454d44d3bc91,0xbdac09b2db2d6960deab9eab9eae3bc7,0xd20d753c54db954deaeab2d863cf3bc,0xac54d429f3bc14d753c86f61d20d8cd2,0xf4d49eaf4d849f4d04bc20d20d753ccd,0x853c29d3bc1bf00d0e7a853c33bcea49,0x5c45514bc57a7a853c04bcddac7a422d,0x15d0979ea7c5c6960da53cb924bcea6c,0x295574bc5f5f514bc5854bca53c834bc,0x43bc574bc2984bc963c29edac095ae8c,0xeaea60db53cb994bc7c5c79b2df4d455,0xe8c292958b4bcb2db53ca4bcfdac1b69,0x298e4bc29b94d4bc953c290eac451e4c,0x295de8c2929a4bc20d14dc53c44bc61d,0xc54bc01db2d69b2d2905bcc53c1eac29,0x5f1dd4bc53bce3dd53c71d71d84bc6aa,0xcea84984915bcd53c05bc2eac81d41bc,0xeac0b495fe8c29c4bcea22dea1e2964b,0x93bc492d4e53c42943b1c15bca63c293,0x2949490f8c8c5c6b05d3b1c292984949,0x29295eac3b1c1981e4905de53c0e491e,0x2d45fd42945b1c494925bc92de53c05d,0x491f8c9c5c8b05d5b1c2929849a3bc49,0x96eac5b1c1981e4905d92d0e491e2949,0x5bcf1d0edad494945bc92d35bc05d292,0xcf1dd3df1df1d01df1d01df1dd4bc695,0x63cd3d7eac04e3d45bcf1db63c71d25b,0xf5f063c32bc061c5e71d8e20df1df1db,0x920dd3d063cd3d061cf5f063cd3d05bc,0x65bcd3d063cf5f8eac061c120d6920db,0x63c04bc261c05d163c42bc7b1c00fe29,0x7294929b92905d163c7f8ccc5cab05d1,0xacf1d697a65bc261c163c05d9eac7b1c,0xf1d15bc0e7ae3df1d71df1d75bc01d59,0xddd3daeac049f1d0ddf1dd3df1d761c,0x7a0ddf1dd3df1d95bcf1d85bcf1d7a7a,0xe0ddd3d761c0dd0ddd3dfb52bc761c6e,0xdd65bcd3dbeac761c07a497a697ad3d0,0xa6960dc63cb92949ea5bf294500d0dd0,0x7a457a4975bcc63c297900d19ea79eae,0xceac1969ea49eaea60d92db92929ea79,0xeae63c2929ea00d29290e8697ad63c29,0xd0e4985bce63c29deac4984309cea7a,0xd1949ea7aeac63c29290d5c29eaa5bc0,0xea00d7aea92d7a0e4995bcc63c29ea00,0x7fe0ea7ad63c29eeac1949ea92d0e29,0xcfeacb61c0070100ef63cb61ce4fb61c,0xdb5bc081d0b8f3900f63cf63c65bc31b,0xd6a390003075bc6ac2d193081d631081,0x41bc0fac19081d631c5bc081d081d081,0x1dc2d190330081dd5bc0244c4e03081d,0xc190330e5bc081d081dc2d2e03095bc8,0xc4393a4a9a94419194593081d51bc1fa,0x8073c49e1c409c4ac48d5c4219598f5b,0xe7629c9d5c0c90df50df16bcf909b5bc,0xc0df1e7c907750c9273c7726bc0c9f91,0x98b1977c5bc0273cc961bc5d0bcf92fa,0x36bc0c9173c77073c073c1919073ce90,0x9e1c66bc09e4ac073cbd5c344c9e1c88,0xdf444c0df76bc0df7e7d5bc8073c81bc,0xc9273c86bc0c9273c77a29ccd5c0c90,0x273cc9891bc896bc3fac0df77c9005ac,0xe5bc0]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8 : List (List Nat) := ((s31_d_8_0 ++ s31_d_8_1) ++ (s31_d_8_2 ++ (s31_d_8_3 ++ s31_d_8_4)))
theorem s31_l_8 : LevelNA s31_T 8 s31_d_8 := (LevelNA_append (LevelNA_append s31_l_8_0 s31_l_8_1) (LevelNA_append s31_l_8_2 (LevelNA_append s31_l_8_3 s31_l_8_4)))
def s31_x_8 := toC16 s31_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_8 : 1065 = s31_d_8.length := by decide +kernel
def s31_d_9_0 : List (List Nat) := decSt W_tab 473 [0x50293d7bc3dc22,0x93cc8aa6db263549,0x94938e0576a70d4b,0x93cc8aa6db263ad4,0x72e11f2c1da11c872,0x93cc8aa6dbfd2f93,0x4ffe20d427abbf,0x96493290afcfe646,0x5156b3fe34d0da,0x93cc8aa6dbdb0c29,0x4ffe20d4058855,0x376bcd2b76d2bcb35a,0x93cc8aa72d5fcffa,0x270db6ca8290a74839,0x93cc8aa6db2622d1,0x4ffe20d38aa7fe,0x93cc8aa6db262302,0x4ffe20d3509f2e,0x4ffe214b28be6b,0x4fe875dda7ec15,0x93cc8aa6db2622d2,0xc743e1a76d3e80,0x65f6223bcf4ac1f,0x941c3299aca7c9dc,0x5069ee2fd721a9,0x941c3299aca7cd8e,0x4ffe20d350b527,0x96495dad58090091,0x941c3299aca7cf67,0x72e121dde824ae2bd,0x941c3299ad1bc3d9,0x4ffe20d3c4ab72,0x941c3299ad0e1c15,0x50293db4886d4d,0x2b4b8587290e,0x941da0b54e93fcfa,0x516c3c753ce493,0xea556b5e222ae7ae7,0x941c3299aca7b764,0x50293d7bc3c249,0x50293d7bca962e,0x941c3299aca7b76a,0x4ffe20d3509f03,0x941c3299aca7b765,0x116ebd478eed313,0x50293d7bc3bcc6,0x2b85a52cd5db,0x50293d7bc3bcc8,0x5156cb5388f303,0x50293d7bc3bcc9,0x3e2cfe4de2d9f0f,0x50293d7bc3fb8b,0x50293d7bc3f427,0x2b62a235541f,0x502a03a1739814,0x7ed3d8b08311449,0x50293d7bc3bcbe,0x2b62a2169aab,0x2b62a2169e60,0x50293d7bc3bcc4,0x2b4b4cc27885,0x50293d7bc3bcbf,0x96f59feadb1d,0xbc63c94a1852a4078,0x4ffe20d351471e,0xbc63c28eb779ee78e,0x65f620c67a08f83,0x65f6200ad3d93b2,0x93cc8aa778d6ca6a,0x4ffe20d3dffafa,0x97af44d40ce5eca3,0x5218802d7d825b,0x93cc8aa67018559a,0x4ffe20d3511362,0x94938e05766d1c4f,0x5069d6e0dc0fec,0x93cc8aa670223180,0x4ffe20d3875085,0x4ffe20d350b17e,0x93cc8aa67017e14a,0x4ffe20d3509f12,0x93cc8aa67017e135,0x4ffe20d37d003a,0x4fe8757299aa79]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_0 : LevelNA s31_T 9 s31_d_9_0 := levelStepA_fast (nl := 1065) (nx := s31_x_8) (decHints s31_P 4437 [0xd0f128887bd288847ddada0e7b1fd37d,0xf0289bd9b239399b29b239dada62d0f,0xd0f24add0f0eda1fd6dd25dddada1fdd,0xd0fd0f9dd1fd71f288dd287dddadad0f,0x87fdda8373c4a37d44a259886fd2dada,0x788fd190d373ca9f9881f373c10d5c1d,0x947dda5a55a85ad373c10d8891f4a10d,0x3939566e1c1afd8da56e1c81f5a25955,0x1fda5a1f56e1c5edd0c3fda52396b595,0x7bd480d2594590ed8da6e1cfdd555a5b,0x8e1c573cbddc1fdab6d573c10debd80d,0x6ad80d1e1c1909fbd0c9573c7e3fc1d5,0x5673c25955963d1ad563d8bfd573c888,0x91925955919e1f09550c9673c7fac1d5,0x4a5c1ddfd673cfa5563d8da5673c5fa1,0x8f1fdab6dfadfad55910d4a8bd22594a,0xcd4a10dfa8f3f55dfadfad10d10d2c1d,0xf910d10da9f910d4a4a8efdfad10d882,0xd10df95910da9f90e4a2ad1e4a10d10d,0xd39f93afadfadf9fa6bafd55d0efad10,0xfad10d10df910df910df919fa09f984e,0xadfad10df98dff9800f4a4afa55dfa0e,0xa9b22f8d2f3ff8d5a25204ffa10f55df,0xdaf8d52f252242f232f2f8d222f25edd,0xf8d58fd25a5a9b29b25a25a25a5a62f2,0xd6eda928b7fdadaf8df8d5fbd8da5f8d,0x9dfdadaf8df8dbb28d7ff8df8ddada97,0x14f2dadaf8df8d4cd97d7ed55a219209,0x521f5980d280d9bd25980d5980d80d88,0xa6d21f21ffa2ed404cdab6d21f10d1ed,0xd869d21f88830f80d3e1c72fc1d25ed,0x98b190980d09093ad4e80d09590980d8,0xba90e09e1f0909c3fa6d21f21ffa9fd5,0x3e1c0909faa6dfa21ff7f0939093a0e3,0x21faedfa0909840f80d80d1e0921f21f,0xc9973c7fa973c63d252090944fa6d21f,0x50f973cfa25229b2973c2fa72fc1d220,0xeda73c10d5ebd73d6dd25973d73d2c1d,0xda73c19096ed190da73ca9f977209091,0xacdfa73c10dfa8bed73d10d10dfadab6,0x4fc1dddfb73c259b3d59b3ddab3db3df,0x19192edfc1d714c19098396b73c7fa55,0x64fb3ddadab6d18fc1db73cb73c10dfa,0x510d55959574f2459c1dc1ddab73cfa8,0xf6d50bd5cdd798dd79479c1d528f5b6d,0x8f0bde14c579540f56950bd500f50cd5,0x224c50bd0bd59cd51b795124c7959583,0xd50bd0bdb956b2cd0e7961f3e7994f5,0xbed9cdf6d0bd0bd4956b5b7ed569f6d6,0xbd60f9cd795797959564ff6d1e0bd9cd,0xf2b6d210d2590b274f22887cdf6d0bd0,0x52224f2c8d21bd23ed1bd79252c1d248,0xa9e0fd24c21b7957958f28a24c1bdc4f,0x7980e7919034c092868f8b23a1bd1bd2,0xcd5c8d51bd1bd5a3f8797971f8798798,0x2fdfc8d1e1bde0f08fe0fc8d1bd1bd51,0xd88234cc8d1bd1bd134ce0f7957920b,0xdd8d0e83f0e40d9dd4e40d5e10da92e1,0x3f7fa4b7b7b52f1d8d90d0e83ffa6bfd,0xf6b3b4be14c40d40d5910dfad8dfa0e8,0x5ad7e6a3e8395eda98ffa88fd8d83f83,0x4b69d60e93f1e8d5b6b1bbfd0e93fe8d,0xb38f6a6a59da93f93fe8dcdfe8d93f08,0xd934c2c1d598a8f93f93f88fe8d6b3b4,0xa34cdab6d0b10dc1d0928b19c1deb5c1,0x20f0c90ad7fac1dcfd0ad1ee9adde9e9,0xfe91b08dc1d0adc1dfa1919c1d09097b,0x19c1dc34cc1db34ce9e9a8f0adfabba4,0xbdbd6ee9e34cc1d0adc1dfac1d09d34c,0x8dc90e0ad7fa5bffd0ed08d0e0adfa9,0x4fe9e94be90ad0adfa08dfa0ad9b62f0,0x4c003300d4f08d0ad0ad98ffa7b2b5b8,0x60300303244c30001ae0b8f00028f3,0x33008444c00390390009344c1e0390,0x4a142d37d0e4a8f4f2594a591e0644c2,0x80f28825f415f70db2f396bcd04a14a1,0xf9454c8fd8e8f4d8f70d35fbcd142d08,0x42d8854c1b7754c90d8f8f6b70d42da9,0xa7b5a1e602d0e5a47d0e5a809f70dbcd,0xc5a88d54c66602d8fbf34c0e5a19f5a5,0x639f602d45f02d464c02d364c6688064,0x4c5a5a888849f5a7b5a7b5a666855f66,0xd6b5950d5988888174c66074c02d8e6,0x6d50d50df2d96dd2d96d0b59d250d395,0xf065f595996d396f2d42d1774c9be4f9,0x75ff2d50dd2d879f2974cf54c50d9be8,0x5948384c50df2d88084c96d8e74cf2d8,0x6d0e50d1e96d5bd96d96d43950d3950d,0xd3943af2df2d4a9a9584cd2dc2f496d9,0xd4f2d4d2d354c419684c84595996d50,0xd2d884c50d50dd2df2d784c450de54c5,0x4c4984c496d96d50d50df2df2d50d50d,0x25a25a8c84c50d50df2df2db84cd2da8,0x1f84c2e84c79f2974c5a33d25a9b225a,0xc20394c2294c6194c233d2094c233dda,0xbd80d8b5f25980d59694c22da33d8494,0xd994c396f0f1d2f080d080d380d080d7,0xa0ffbd4ab454c90f2a9f0965f09d5fa1,0xa4c80d199bc98f94cf0fa1db22c7e5f0,0x590591e033001ad63d8c9fa1df0f881,0x3c986a4c3010700a0f5784ce2f029f00,0x30aa4c63d191909a4c08a4c19090396,0xd1242d3942d6b5942d595dd18d00ba4c,0x84cb74c364cca4c25f018d118d118d42,0x8ea4c17d17d42d2142d0d9f5939617de,0x18d83b4c283c17d42d81b4c18d00b4c1,0x42d1118d142d1f93942d3942da9f918d,0x283c1117d1f985b4cc2ff9018d18d42d,0x2d1e119009f95942da913a117df90e5f,0x42d19b4cf987b4c18d18d01117d11104,0x173d11e0590596dd73de9f0283c117d1,0x9d9f09039627f6ed884c45f00d2f0010,0xf9f73d19ab90d8bb4c27f001a907070,0xa9a4e651d29a9a4ad29a9a0eb4c027f0,0xb094c2875f39f668fb4c51df8f244c29,0xc66651dbb4c51d28ea4c6651d1c4c5bd,0x89c4c51d87c4c9a26c4c284c4c6682c4,0x8fc4c51d654c9a9a3e61e9a880af2668,0x682d4c6651dcb4c6651d1d4c5b0a4c66,0x7dd36d89d4c66886d4c51d84d4c9a9a6,0xc0236d39ccd6b5936d59036d336d036d,0xc42dcd4c1d9f294ce74cbd4cdb49f344,0x2ccd5939384c4ca7d6a7dccd451c00b4,0xd36d36d880e4cccda7d8ed4c36ddd4c0,0x93909390959090b36d0336d036d36dbb,0xe4c0e09a64cccd03a7d0754c0936d090,0x930451c093ba93ba90e09000a7d09093,0x4e4c36d36dccd09095909390e093a0e0,0xb64c1e033002b3d1e09ccd0a7d31af08,0x268e4c033c96c4c230107007e4c289f,0xa18be4c206f591b790020309e4c2dd4c,0x988dd1e790816f248de4c5693939696b,0x9e64c69baba8a954c444c0e79ba798a7,0xcba8b9bb6bb9f7ed494c57b99f4f64c6,0xe7982f4c69ba3af79494e4c60dbb7c4,0x798a0e79888886f4c0e69baba8a84f4c,0x9fb98a5b1b4c6969baba544c3e79ba0e,0xd4c6969baba2bbabb8c4cbaba0e698af,0xdf4c6969baba26f8a79799b79492b5be,0xe40d0142d42da92e142d142d42d11888,0x9d1148d0040d40d140d11140d40d9dd0,0x48d48d149d103a4c4cd8b7b284c074c4,0xd40d391705bfd4c01148d90d1bb9c4c,0x5c2398b2305c08105c49d148d19b3af4,0x4c26ad9226a26a26a02590b266221240,0xbdf4c221e4c20af2cad923b4c2384c17,0x2a930d905c288605c239d92505cd9ca2,0xa6fd26a6a19a05c092596ad93a3a0eca,0x9f644c26a6ad920ed9ca26a6a30d26a6,0xeb4cd9d9caca5bc9f59fd9d9caca30d0,0x5c30dab2f4cd928b2d9d9caca0ed930d,0xe05c0d05c20595908b05cd9d9caca20,0xe90e9003300adde90928b19019039601,0x9abdc4c30007005a4c20fc84c574c000,0xb05c030ff4ce91919009092e4c0003c,0xd0ee909115c190003000015c0f05ce90,0xc68d03b7d0b54c0e9033e9e900e9e9db,0xd368d0704b4b4c000b7d8ed7b7bcb674,0x3305c0bb4afe9e9390c93abec4cb7db7,0xd36f70d39161bcdbcd5b505c68d0b7d,0xa15c70d11bcdbcd142d1008888886af7,0xbcd170d142d10142d1e10888887af70d,0x1bcd142d1888325c0225c011bcd1125c,0x25c19f8f2f66602d8a15ccaf08baf70d,0x6235c602d135c02d035c02df25c6688c,0x5c02d8888866f19f59535c6668335c66,0xf2d42d1445cd2d515c888888d35c66c3,0x2d88af088645c5959545c50d3950d60e,0xd8888945cb25c50df2f50d50df2df2dd,0x2d0e50dd2df45cd2de45c50d50dd2df2,0x755cd2d88888155c50d50d0ef2d055cf,0xa0e33d07de15c888855c50d50df2df2d,0x5c2e55cdada33d33d8fb88945c19fdad,0x5c33d33d2265c33d0eda07d165c128f5,0x965c028765c28565cdada33d33d62836,0x2a88d65c2c65c2dada33d33db65c07d8,0x2a175ca1d075ca1d39063f0ff0f1046f,0xbc45cc25ca1d03f0f08f15c8275c745c,0xf0f3a1d0b22c000575c000f0f0475c0e,0x1d0f0f3a75c088775c2a02a00033675c,0xebd45ce25c0d25c003300d75c08b75ca,0x2e0390006030003e75c300019e0475c0,0x15c485c1e08285c0033008085c00f75c,0x75cebe45cf25c283c1117d142d8585c5,0x142d1e1008785c5942d3916117d17d05,0xc08a85c01117d1985c17d117d11042d1,0x6f0295c08095c283c117d142d1888c85,0x6127f000165cf45c135c01127f010004,0x1395c27f101011101e100885c000391,0x1d125c008695c0127f1010080bf00011,0x1da95c6b675c265c055c235c668895c5,0x8d95c668b95c66651d395c51d985c665,0xcd03a7d0225c8884a5c66881a5c51d88,0xa7d02a8565c155c88a5c745c2a66fc,0xccd0451c0008a85c42daa5c10885c2a0,0xccd0059ccd390033d95ca7d63a7da7d3,0x88fa5c2accd0a7d3ea5c08ca5c0ba5c0,0x1ae03b5c0002255c76f0033002b5c0,0x85b5c0ba5c000604b5c0300303e95c30,0x9696960eba18a88b5c1e07b5c2003300,0x691eba8a8a8aaf0888888ab5c6969393,0x9baba85b8cb8965c8555cdaf69a35c0e,0x69690ebaf95cba0e698a0bf8ac85c696,0xba8a88882c5c6969baba1c5c8a7bca5c,0xa595c8ad85c6969baba8887c5c0e69ba,0xf8a39697bda5c69690eba0a5cba0e698,0x48d0142d2e142d1888cc5c6969baba3b,0x1a5c48d149d10dbb65c755cc35c49d11,0xd5c49d148d18b1c5c3910ea5c01148d1,0xd9660eca2130d6d5c2883d5c22d5c080,0xcd35cd9d9caca30dbaf087d5c259596a,0x5c30d28095cd9d9caca5bdbc65c28855,0x80b5cd9d90eca284a5ccaca0ed930d69,0x88889d5cd9d9caca0d5c30d8b9b7b5c2,0x9d9caca30d825c8ed5c596ad90eca30d,0xca0ed930d795cd9d9caca5bc75ce35cd,0xe5cd9d9caca1d5c30d8b3c5c390ed9ca,0x33003e5c2e0390600010002e5c00080,0x4e03036a5c3ce0d75c0e65ca55c145c0,0x30004e5c05b9d5c0033008b86f002b5c,0xdf65cb55c245c68d03b7d0caf5e5c000,0x8b1bf39037a5cb7d368d00295c000b7,0x5a259f34c05a5bad5c68d0b7d32d5c,0xc0390390633c987e5c3107006e5c0003,0x306bf5a19190ce5c0be5c19ae5c099e5,0xd0c980d7780d80d480d80d59400ee5c0,0x98fe5c3903ac9583c4a97771919b8f80,0xe8c9019191e70e196e5c0c94777590e1,0x193f5c0583cc9772f5c41f5c480d80d1,0x1945f5c49519094f5c0c91dd72925919,0x496bfbad1dd1dd29297979444c797919,0x7986960d1dd1ddb929494952f5c49849,0x5cbad1dd1dd2929797949496f5c1dd29,0x491e290e79544c3e7949498f5c0e497f,0x960d491dd49491dd491dd1ddb949290e,0xf5cbad1dd1dd292979791b79498690e4,0xf5c000330006a033006a6a39be01e499,0x1e033001b6f5c6a6a590603003016e03,0xaf5cacd2bd2bd4af4f4af9cb44acb44a,0xd2bda9f98cf5c2bd0e10da910da9fa8,0x8206c2bd10d88ff5c4a10d7ef5cc8f19,0x910d24a4a05f24a24a4a210d10d20e4a,0x10dfa8406cacd0e2bd0e10d0b2a910da,0x9209606c80f239acdbb22bd2bda9210d,0xd906c28706c4a2faacdfa0e2bd4e10d1,0xdaf5c53db06cfaa06cacd2bd2bd10d10,0x4d0c06c70d14167fc8f4a36f70db2f53,0x70d04da9f9f9d06c0e70da970d467f10,0x16c70d67f04d88f06c7e06c70d90d67f,0x53d6af70d15f70d1153d104d7fd53d82,0xe70d1167f67f04d170d053d80f416c59,0xd10a9170d70d170d1110516c3970da90,0x9616c070d1167f3a167f67f170d104,0xc16c08a16c70d167f104d188716ccb19,0x7c06c0c94e16c190d4815c47bf4d16c4,0x97126cb83c7444026ca83c777f16c42e,0x97746fd2f0c9b83c77ebd4226c09590,0xe7c907e7cbf0c94777326c0939093a0e,0x5a77fbf0b83cc977ebf40909dbf4b2c1,0xd39627d8fd4aa15c70d35f81f19d406c,0x26c27d04da9f90826c14127d150cbf70,0xf26c70d27d04d88c26c7b26c70d90d89,0x19d7af70dd8f70d1119d104dcf5c19d8,0x1e100f16c70d391127d27d019d136c4a,0xd1127d18236c27d27d1104d10a9170d,0x936c70d127d104d1881cf19d08436c07,0xb19a9777f15cbdd4c36c4506c4b36c08,0x77d36c190d4a9a977191977516c0c943,0x472cfc83c7444e36ca83c1e7826c0c94,0x91e7025c454c0c9c83c77046ccb4df5c,0xc0c9c83c4a977719777d06c0c943b19a,0x6c43cf4346c6c2c1e7c90a83c5e78146,0xe31f9e4a590e1b77646c0c83cc97754,0x4d0e31f0e889893b7b6bf06c4bb4d23d,0x6ca94a89b4d1e31f4e8893b6b8bc26cb,0x4ac46c89b46cb4d31f31fa0da0d88874,0xc4ff5c47e46c4190d2dd5cff94a9a944,0x94746cb94736c4f94294016c42dd4325,0xb9256cf9a9b94156c459f7d8f46c2ddf,0x91ff7d4194098356c43924d3a42dd2dd,0xd40eb9429f7d9af854cf7d2dd2ddb9f9,0xdb9b9f9b9f9b9f9293cf49b0cf42dd2d,0xd2ddb9f9b94846cf7da942924d290e2d,0xdda95cff94a9a9444a656c29b6f24d2d,0x816c460d4aafcdd4706c47756c4190d3,0x3ddb94946cb9294e26c43dd4b9b98494,0x4d43dd3dda94a56c8a9b9444a43f8c6f,0x4c43f3dd3ddb9b96b8bf794488b56c43,0xebf46b9bf69460d3dd3dd42943f56f95,0xb944cf43fa942934d290e3dd4eb94929,0xd70d170d70df56c29e56c34d3dd3dd0e,0x4dc4d6b206c6ac4d102e170d70d39170,0x4b126c61193c193c0c4d1c4d177f5adc,0x11877f101105b2cf1193c193c177f100,0x66c0193c177f14b1b4b2bb46cc4da9]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9_1 : List (List Nat) := decSt W_tab 473 [0xc743e13c5efce4,0x96499e46bd213bbc,0x94938e05766d21da,0x72e125e77e7631de8,0x3e2d007d4a65db5,0x94938e057706a3a7,0x4ffe20d3ea38cd,0x94938e0576d36e88,0x5069d71351ea2f,0x2b4b7f386ac5,0x9496140f23c24fd2,0x52842a80a5e4f8,0x1868b0a993f70ddf84,0x5069d6e0dbf7f0,0x94938e05766d09d7,0x5069d6e0dbfd74,0x5069d6e0e2d159,0x94938e05766d09e7,0x4ffe20d3509f0d,0x94938e05766d09d8,0x18e474042b42586,0x93cc8aa7d12537f3,0x4ffe20d40fc628,0x9737e96843209fbb,0x51d7e6c8654730,0x3e3105b338ed9c7,0x4ffe20d350b709,0x4ffe20d3509f2b,0x93cc8aa670221f08,0x4ffe20d3873e0d,0x4ffe20e024baa2,0x4fe87572a3e84c,0xc743e13c693ab7,0x3e2cfcd88d97cef,0x72e11f2c1d9d7c4fe,0x3e2cfcd88d98273,0x3e2cfc1ce7686a2,0x4ffe20d3b703b7,0x93cc8aa72d25cc86,0x4ffe20d3b7093b,0x4fe8762fa795ca,0x4ffe20d351b421,0x2b4d7e229fde,0x15230661b25e678e,0x270db6ca82906d44c5,0x15230661b25e6d12,0x4ffe20d350af9e,0x2b4b4cc28eab,0x2b4b4cc96290,0x2b3f925f92da,0x4ffe20d350af9f,0x6bd8f777cdfd,0x93cc8aa6705c2809,0x4ffe20d350d669,0x93cc8aa66ff5c18c,0x4ffe20d3509f0c,0x991557176a35d184,0x52da4c5cc633dc,0x93cc8aa66ff5c19b,0x4ffe20d3509f1b,0x141a08ab16e597d633,0x4ffe20dff85d17,0x4fe87572778ac1,0x93cc8aa66ff5c17e,0xc743e13c3cdd2c,0x4ffe20d3c1470e,0x4ffe20d35ae091,0x52da4c5cc63969,0x4ffe20d35ae0a0,0xae12b1e5b695730,0x2b4b4cd39374,0x2b3f9269c3be,0x4ffe20d35ae083,0x6bd8f781fee1,0x2b3f9f0745db,0x6bd9041f80fe,0x4fe87572779b5a,0x562d969eb9b8,0x4ffe20d35102c1,0x4ffe20d4169a0a,0x55cbf4a2e0e627,0xc743e13cf53250]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_1 : LevelNA s31_T 9 s31_d_9_1 := levelStepA_fast (nl := 1065) (nx := s31_x_8) (decHints s31_P 4259 [0x92b77dddf5df5d6b306ce92b9e719777,0xc7777babf00c9c9293c293ccafb54c0c,0xc46cf5da97c901e79b036c0c9293c293,0x55a19fda5a5066c0293cc9774b1b4b2b,0xc51e2c1266c5166c8da51e2c136c5a5a,0x66c55a0666c5566cda6466c51e2c5366,0xdc25ca1d064c966c5a866c58da1e2c7,0x504de2c826ca1d393946de2c1cbffbd8,0xd66c1909a1dc98b66cde2c9a2c7a66c0,0xa563dd25c029f53df8176ca1dde2c888,0x5039039063c9376c5310700500330005,0x331e0503058cf191903903919476c09,0x392e0300039cf3ee053dfe25c0e2f0,0x976c5003300e6f3df0390390009776c0,0xd166c6cd035c70d464c04da76c5a1e0,0xd0b76c70d39647f0170d47f570d390e7,0x8f76c0e76c70d18c76c47f04d04d5170,0xf98486c59f9edd6cd8286c70d47f04d8,0xd1f93970da9f906cd70d70d116cd04d1,0x70da913a147ff90a66c70d1147f47f04,0x70d1147f1104d1070d1e119009f970d,0xa86c070d147f104d1986cf988686c6cd,0x3c010393c2e0cbf6ed73d135c045f05a,0xd8b86c393c01a9070709b76c09039639,0x62d1a51a0f86c0393c008d86c1909090,0xc7e5c1a366c51a1a335c655f66096c1a,0x58c76c6662d196c9cf5b66c3e657b926,0x1a696c58496c6668296c6662db86c62d,0xaa1f1a88acf56688996c62d896c5796c,0x7ba26c96f1a435c6864c66f96c1a62d1,0x6c6662dc86c6662d0a6c5bc66c1e662d,0x64c89a6c66886a6c62d883a6c1a6681a,0xf2c436c9e5c566c7adba6c5a835ca1dc,0xa2c0e76c12b776c0539a1d39a1d0a1d6,0x6c050ea1d39a1d3938496c6f2c66f2ca,0x37ad07adb1f7ad880b6ca1d6f2c888ca,0x8bb26cae5c09093b6c095909a1da1d0,0xc09476c09093909398b1909a1d036f2c,0xe093a0e0930aa2c093ba90e090006f2,0xf2c37b6c0884b6c7ada1d0909a1d0939,0x71e03005a5521c935c0d64c1e09a1d06,0x50305bbca6c05068b6c03c9696c5310,0x66c0ed90e39de9d8bc26c5a5a7bae5a0,0xdd86ca0de9d5bf76cd9d9e9d39d1b6bd,0xd939d39d23d39dab796c39d39dd9d9e9,0xd39dcb6ce9d8ab6cfb5a893b5bda6c0e,0x95dcf6943965151c6c5888db6cd9d939,0x4558d5e26c579a35c69e64c516d05393,0x6c55b6c6954a6c558d5786c5f66c6969,0xd58d529d6c6c55c6c54c6c56958d7bab,0xd16d29d16d08c6c5396957c6c6939558,0x8d6bf16d7ed57916ddaf69f64c696958,0xd58d696929de86cb956b086c696958d5,0x54956bea6c0e6958d58d60d5bb896c58,0xac6c695696958d58decf29dbb6c16d39,0xdfdd76d0104d04da92e104d04d104d18,0xd4cd766c40d76dc35c49d074c49d1176,0x996c57f57f11006cf149d1157f57f076,0xb6c76d391706bfa6c049d1157f90d1bb,0x9395fc6c5ec6c08cc6c49d157f14b5bc,0x36c577df35c69374c05dcf6956655153,0xdb6c51b6c695acf565d5286c569565d9,0x3d6c53969581d6c5950d6c6965dcc6c5,0x195d6c095694d6c693a3a0e65d5a9dcd,0x77d045c6969f696965d77ddcd77d577d,0x976c5176c50e69565d65d59bf26cee5c,0x50e6965d65d6969dcdf86c696965d65d,0xd6c696965d65ddc6cdcd695eb6c77d39,0x958b190199d6c0039601050008d6c086,0x71e07cf0030095d20fe9145c0574c0,0x6c1919009092b6c068d0003c9abd96c3,0xcd6c003000bd6c00ad6c06d6c0309bfb,0xd674c68d0395d095d0ed95d09dd6c190,0x363f63f09b036c8ed866ce995d245c68,0xbe96c63f63f30705b386c00063f068d0,0xc68d063f3ec6c05b2b0c6c95d390c93a,0x19ed6c0941f09fa0909b5f40e095b0d6,0xc1909a9f0c941f70e6c09fd6c046c80d,0xd280d80d094e6c41f881e6c0980d3c2,0xfac36c0b21980d20909c5f280d280d28,0x41f41fa9285e6cc1d09966caad41f41f,0xd09faaadfa41f0b2090990f239aadbb2,0x9e6c287e6c80d2c1d09c1d0941f41fc1,0xced6c09ce6c09be6caad41f41fae6cfa,0x94146c0e09309009a9f80d075ca1d994,0x99bc98fe6c01f4c2c7ee6c09de6ca1d1,0xc1f06d094f6ca1d01f82f6c091f6c190,0xf5f6c5906d175ca1dd5fa1d0301f006d,0x939a1d190ea1d0301f03bd36c00990,0x388f6c01f01f3003ba9086f6c00001f0,0x3df6c088af6c06d3900909009090093a,0x593c7754fd6c09007c098ef6ca1d001f,0xc9477de6c9bc909771919475ca0f0c9,0x7c4207c09107cbe1c1e8c900e191e75,0xd8e80d590e80d1919407c0593cc9773,0x6c7b1f6cd9c0d23d6df6dfc0d889dbfc,0x896df89107c89d66cead6df6df893be3,0x1980d89c0d89c0d6df6df2b2c0e89ead,0x7c89907cead6df6df807c8988507cc0d,0x93a097df3ba909b07c8b191e095909a0,0xc1a4cf92c7df7df29f92c6ad42e09390,0x9207c0909e66c47df429546c40909775,0xc192e097df7dfbc2c090929cad297df0,0x9e07ccad7df7dfd07c29c07c4507cf92,0xc419098440c93bd7f07c19194480d090,0xc43bd4294bf6c460d4b94875c0cd47e6,0xd8117c3bd017c4607c8c2c307c494f66,0x4194517cea445d43bd48317c19494409,0x9d975cb9f09d3bd3bd2909d5b1e6c79,0x3bd8b2f6c69460d3bd3bd4b929ebf849,0x9d1984945d490e3bd8c2c49292945d29,0xc49717c45d3bd3bd617c29c07c4707c0,0x17fd1f17f5b3e6c40d17f9e7a9777817,0x3f6c1090dc9993c993c77a75c3a4c0c9,0x5d807c17f192e7c907776cf0c9993c8b,0xa1d0a1da1d77917c0993cc94b1bd07cd,0xfdd9d5b4e6c6ad9d0003000a1d390a1d,0xcf63a93c81d10fbf81d0d9d3d9d0d9db,0xd190033b2c000a93c0407c03a93c05b2,0xa17c0a93c3917c04b1be07c81d907cd9,0x3cce6c0e8b1e19719198b0e198b1e19,0x9bc90e091e7d75c5a4c0c9d03c77cfdd,0xd03c198c901e77cf0c9b93c777007c0e,0xbe63da17c0b93cc9774b217c0909a07c,0x7e89107c891b8cf3fdc93cc93c898959,0xd8989d90e895b89c93c0e89c93cc93c8,0x1e89d17c3fdc93cc93c89898b17c1963,0x5723c090951919409f17c0db575e17c5,0x587f529307c4945c7d587f529579085c,0x587f5295127c5549027c87f29b17c569,0x23c87f723c29290946d549490958227c,0xfb95290e491e29495790e49185caa4c7,0x723ceb5495690e4960d587f0e4987f87,0x9ce04954949427cc7d87f87f2929c17c,0x15e0407c0331e06a0003300dfd782c3,0x2e73d1e033002b1bd17c782c19060300,0xc292cf93cf93c0e88989dbf896e73d59,0x3cf93c4e88989d9895b89f93c0e89d86,0xf93cf93ca0d889898527ca973d1e89f9,0x9927c77409095827c73d8989727c292c,0x979bedd23c1909b27c190d4dda9a27cf,0xe86c4df4dd4dd1eb929295ebf2940bf2,0x27c4ddb929527cb9b9296960d4dd4929,0x4ddb9f27cb92929e27c29d27cd23c29c,0x4dd4ddb9b9292979294929037c4df4dd,0x292969298b294dd294929595cf9fd23c,0x29627cd23ca9b9492949294dd4dd4eb9,0x9100101002949137c4df4dd4ddb9b929,0xfbf0001192c10006a0cdf192c101e13,0xc192ca911001e1611a3c00011a3c0100,0x78ddf48237c594001a3c101003b3b727,0x3ac92a3c4a97771919a1da1d0c92a3c7,0xe19a1da1d0c94777390e19a1da1d390,0x7637c4537c4437cb02c1e8c9019191e7,0x19666c9eb7718f67d1919a1d02a3cc97,0x7c67d3e619196677191966c9737c7719,0x33c898959beb3d191966b37cc9778883,0xd982e89d9d91e89437c0e89d9d9933c9,0x3d0ed95b89837c89933c8989933c89d9,0xcb3d1e89d9d9933c933c89898c37c39b,0x1c19194f37c495191b69396f9d729e37,0xc4984986969f9df9d292949796964f56,0xc696960d937c49f9df9db92949495637,0x9f9df9d2929047c561c49869f9d29c37,0x90e80e69f9df9d29294949147c0e8696,0x949f9d8698b949290e86969292949497,0x929d37c561c391e6960d49a37c49f9d4,0xda0df0d8247c1b0e791e86969f9df9d2,0xd8946cae79898888447cdbaa23d0e83,0xd83d8b17c8607c8ab6caaaa1e83df0df,0xf0d7979c37caa1e83df0d527cf0daaf0,0x83df0dd47c797988a47caa83d83d947c,0xd627cf0daaf0d83d6e7988e47caa83d,0x3d83d157cf0d79791b79d37caa1e83df,0xcb6c52d33f33f6e40d7ea0d88257caa8,0xf6b947ca9a0d5988952d890edb89807c,0x4db46c5e6a8ed9657c89557c52d33f33,0xd4fde4d727ce4d4fdd17c907c4fd4fde,0x57c4fd4fd557ce4d6ba47c39d959d94f,0x9d9895b0e8980e89957c0e894b0ee987,0x9a07c89fb6c11d87deb8989aee9a57c8,0xbb47c19e9898911d0e89eb8987deb7e8,0xb0e89b57c89e9e9757c11d87deb89896,0x87d0c6c11d87deb89c46c6ee9c57c89e,0x657c896bc47c19e94be987deb8911d89,0xc472d474d4d57c79794857c11d87d87d,0xc469474d4f57c794406f124c47944e57,0x74d167c479127c45c6c474d444d44067,0xb794879be4c87987987974f87948267c,0x9667c16f23972dbb274d74da928467c1,0xd74d74de17c41c6c474d74d444d41920,0x940b8792e37c72d1e74d44d827c44d72,0xb955b67c588867c72d74d74d767c44d7,0x575d5b9b94d57c5d67c4955c67c560d5,0x91d575d5a56cb948b5cb9513d295e67c,0x7c5958f67c75db9247c5927cb95317c5,0x7c290958377c3953a75d75d5a9b95817,0xc2af13d75d75db9b9f9513d13d191957,0xc6c6c591d575d75db955cff9ab13d9b5,0xd290e75db9a27cf9b9b9f9b9f953bf07,0x7c91d75d75db9f9b95347c13da952991,0x44877c69694425d4e67c4c6d777c2967,0x7c469447c6c694425d454d447969224c,0x7c46925db77c447c4a77c425d4977c22,0xd16f42bc6d0e6925dc6d54dc6d28f4c7,0x394dcf6969425d25d454db56c44f5cc6,0xdb27ca948d77c696925d25d2bf17c469,0x409f77c696925d25d3a425d25d696954,0x394696925d25d087c54d694547cc6d19,0x7c5487c560d5b9b9554955387c58187c,0x56ceb5c515d587c494877c546d5295e5,0x7c46d687c647c55517cea45b2d546d5c,0xa0e3ba9a91e8b190909987c095909878,0xf4c15d46d46d2915d515da87c0939093,0x946d1e095b2d546d54b756c0909fb5c0,0x6d5747c15d192e0946d46d090929b2d2,0xd72942df0909c87cb2d46d46db87c294,0xd42944794790c5c94f4587c49440c95f,0x45fd4d87c429493bd484949448c6c45f,0x8a9b9849f87c5fd29847c4694694e87c,0x3bb77c120d90d0e14d4b167c40d61dbe,0xc3af61d14d61d4be14c61d61d7293b4b,0x94b017c4b3c6c20d20d1e14d9b61d1c5,0x14d14d947c61d79b92920d290e14d292,0x267c6a01dae69390e69197c29097c20d,0xf01d01d01b3b787c60ee3d171d5b5b4b,0xd71d4bc6f6f5c01de3d01d71d01d4b38,0x3d71dc27c71de3d2b7b4b117c1ee3d71,0x297ce3de3d097c71da47c01d7969e3de,0xb949597c54949849497c79848beb5198,0x5b187c0c922d729967ce9697c6960d0b,0xd22d29294900d86fa4f00d1919490909,0xa4922d49290e49817c49217cac6c7a22,0x897c4909797c1949297c22d29b47c497,0x67ce900db97c4922d4929498997c4949,0xd00d4bc77c07ac90e22d7295b4b5b3,0x94b956c1bf4af00d22d22d8b00d5b84f,0x2d22d297a2922d5b4c6c7a7a1e22d292,0x79397c7a22d22d197c29c47c00d79492,0x94f4c3e794d97c472d474d74d4c97c0e,0xc9f4c46972d60d474d74db948e97c797,0xd1e74d44dd27c44d72d74d74d49480a7,0x7c72d74d74d2a7c44d7940e794047c72,0xc588a7c69560d75d75d586a7c795883a,0xd75d50eb9c97c13d5ba7c49aa7c29e27,0x5f4c13d75d75d0eb929ea7c58ca7c575,0x52991d290e75db9f27c3eb9ab13d6c5c,0xc29fa7c91d75d75db9b9d47c13db95b9,0xb7c41b7c0e69425d25d48ca7c4c6d0b7,0xf5cc6d9f4c48c6d0e6925dc6d54dc6d2,0x5d696954d037cb9483b7c696925d25d7,0xc6d69849485b7c696925d25d60d425d2,0x79588b7c694696925d25d7b7c54de47c,0x9560d46d46d5b9b9cb7c29e27c58ab7c,0xb7c491b7c546d529ea7c5d97c58db7c6,0x46d49ea9c5caf4c15d46d46d2915d49f,0x95597c549ea49ea46d46d492929b2d29,0xc7c491c7cb2d46d46d0c7c29f47c15d0,0x292949fb7c492b7c4dad45fd42942df2,0x294947949790e49ac5cbf4c2df5fd2df,0x495fd0e495fd5fdb943c7c49291e491e,0x29057c2df198494698690e4960d44c7c,0xa7c61d7eb949849495c7cdad5fd5fd29,0xbf26f61d14d61d297b7b7c20d14d14d2,0x57c61da9b979b92920d290e14d9b61d3,0xb3a7c01d8e697c7c296c7c20d14d14d1,0xc01de3d01d71d01d2b1c7ce3de3d71da,0x1d39697969e3de3d71d137c71de3d9f5,0x9c07c0e4988c7ce3de3d6c7c71d257c0,0xdbc7c8694960d0e0bb90e49ac7c49794,0x49492c7c498b7c7a22d22d29294a7c00,0xe29494900d494bfff4c00d22d22d2929,0x190e497a0e4922d4922d22d494929491,0xc49cc7c498c7c7a22d22d2929357c00d,0x22d299b5a7c00dec7c4922d492949dc7,0x22d5bf5af00d22d22d8b00d9b7c7a22d,0x7c29457c00d1922d794922d22d297a29,0x11011149d149d49d119c7c7a22d22d7c,0x7c16a3c0d4d1d4d88fd4d011177f177f,0x3c16c7c097c557cd4d391a9116a3c091,0x2d5c305c0c9a5d98fa5d00fe7fc7c06a,0xc197c657ca5d197a97c90ec6c0c97a3c,0xd7c0000d7c00039000fc7c07a3cc97c7,0x331e0c2d03300a8fc2dae0600010001,0x33008c7c297c757cc2d1900036e0a17c,0xd0300068d068d68d30003d7c02d7c000,0x39008a3c38a3c0066c3c2d0c2dd4fc2,0x4c2e98a3c3fc7c09c7c397c857cc2d19,0x9094d7c8b19198b19d05c20c9e977793,0x77598b19090939093a099a3c3ba97770,0xe198b8c9019191e719198d6c0c99a3c,0x19190d7c09a3cc977ac7c497c5909e92,0x19192e5ce05c0c95df770909590955df,0x3ba975d7c709719198beb50c9aa3c777,0xc9019191e7198b19090939093a09aa3c,0x1d7c0aa3cc9770909597c5957c5df1e8,0x191909095909000c9377a34ca43c1919,0x1919a95e7191909090099d6c00c9377,0xca43c398b0e198b19198bdb3a0909bc9,0x4ce9e9be193909003c977bc7c697ca57,0xc091e709096d7c09f05ce90c9e9777b3,0x8c901e7ad6c0c99a3c77090900e099a3,0x2d7c09a3cc977dc7c897c0909e9e919]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9_2 : List (List Nat) := decSt W_tab 473 [0xc743e2aa09b831,0xb80903bbdd059c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_2 : LevelNA s31_T 9 s31_d_9_2 := levelStepA_fast (nl := 1065) (nx := s31_x_8) (decHints s31_P 101 [0xc015c0c95df770909e909c34c5df8e19,0xa3c09777d7c7097bd6c0c9aa3c7774e5,0x98997cb57c5df198c901e7090900e09a,0x9377e34ca43c9e193d7c0aa3cc977090,0x6e70909009cd6c00c93770909009000c,0x77ec7cb97cc57ca43c1919090909bc90,0x909003c9]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9 : List (List Nat) := (s31_d_9_0 ++ (s31_d_9_1 ++ s31_d_9_2))
theorem s31_l_9 : LevelNA s31_T 9 s31_d_9 := (LevelNA_append s31_l_9_0 (LevelNA_append s31_l_9_1 s31_l_9_2))
def s31_x_9 := toC16 s31_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_9 : 168 = s31_d_9.length := by decide +kernel
def s31_d_10 : List (List Nat) := decSt W_tab 473 [0x4ffe20d38aa271,0x50293d7bc3bcbc,0x2b62a2169aa6,0x65f620c67a089f6,0x4ffe20d350b175,0x5069d6e0dbf7e7,0x4ffe20d350b700,0x3e2cfcd88d97ce6,0x4ffe20d3b703ae,0x15230661b25e6785,0x2b4b4cc27886,0x4ffe20d3509efd,0x2b4b4cc27e0a,0x2b4b4cc951ef,0x2b3f925f8239,0x4ffe20d3509efe,0x6bd8f777bd5c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_10 : LevelNA s31_T 10 s31_d_10 := levelStepA_fast (nl := 168) (nx := s31_x_9) (decHints s31_P 877 [0xd888859dda0eb6d10d47d0e5937d6e59,0xda10db6d1988888bd39da3a0eb6da910,0x10d8887dd59594adda1eb6d10d6dd10d,0x5942d0e5937d0e59889dddab6db6d71f,0xad888ebd39396642d8dbd0e590e3960e,0x660e3942d5ada942d8cdd39396689fd2,0xd42d8b1f59591988c3f3939663a68ddd,0x688881cd39396642d8888c1f3939660e,0x39396661ed60e3942df1f42ddfd39396,0x9dbd5e59888efd3939663ed42d888f3f,0xe191e7191912f0e1900f0c9ba3c770e5,0x390edb3a19ba3c1919ba3c8c903b1970,0x594a1e1904f0ba3cc97788df59591919,0x74a0cd7fd4a90d90da9a947d4a4a85ed,0xd0e90d0e3b19788832f3970d3a0e90d,0xa98888e7f1b770d1e90d4ea97888b7f7,0x396604d5a59d5a8ed720f70d90d90da9,0x4d89b00f5a2ad404c7b5a1cd39ebd39,0x4d69da904d824f3939668872f0e39666,0x44f5a198840f0e39663a689ed6639390,0xd80d8edf5909888cdf39396608f04d88,0x9762f8b1909cfd9fd80d97f80d780d5b,0x1d97f97f786ed864f39093a97f97f3ba,0x97f97fa83c1977a1d797f1974f1972fa,0x7f97f124c788e14c0928f80d198b1909,0x1f91f0c963d776bd63d94f19224ca1d9,0x71974f19830f0c9da3c771919590e19e,0x9390edb3a19da3c0e8c903b1970e191e,0xdd73d1e19b4f0da3cc9778860f63d191,0x7762f7197f1f5ad090d90da9a9775976,0xea9773973a0e90d19769d090d90d0ea9,0x4c090d90da9a9778848f73d1971e90d4,0x6771919590e190e3966774adb3d719b2,0x93b1970e19393966191958f0e1939396,0x966778868fb3d0e393a6d24c192e6393,0xd5bbb44fd923d4ba0de7f8e591e19393,0x34c9b5968fd91e4ba0d48fa0dd9a0d23,0x88a8f1b7988434cd923d23d334ca0d81,0xdd7979198888b34c39693a0e60da9b98,0xdb9b98eb8df792cdb1f7960d79b97987,0xdb9c4fb98b960d83b8bb850f69691e60,0xb8f6960d60de4fb9134c79f24c691e60,0xd79b97988644c6960d60db98444c7988,0x60db9a24cb98b960d10f793cdfdd7960,0x6960d60db2fb9234c793a60d034c691e,0xd3ed0ed40d90d90d71f40d7ea98815f,0xd3aa9749d1e90d7cb08f49d90d90d74,0xd6a8e3980f7c8f49d90d90d7bbb334c4,0x24c663b224c6677feb04f6a6677f6a9d,0x8d2f66c8f77f7bbb434c6a1b396677fb,0x39db3a0e193b0e19e8f0e19d8f195919,0x1919e9194edfbd0c9e9776fde9354c19,0x9019197191e7191994f1954f0c951f77,0x51fc9777bbb88fe9191968d0e1951f8c,0xde9654c1951f19719f8f19454c19d2f0,0xc68d51f51f78ed02f6ade951fe97e9ad,0xf77bbb98fe93a1951f51f768d751f714,0x35f68d51f51f80]) s31_cfg s31_l_9 s31_n_9 rfl (by decide +kernel)
def s31_x_10 := toC16 s31_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_10 : 17 = s31_d_10.length := by decide +kernel
def s31_d_11 : List (List Nat) := decSt W_tab 473 [0x2b4b4cc2787d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_11 : LevelNA s31_T 11 s31_d_11 := levelStepA_fast (nl := 17) (nx := s31_x_10) (decHints s31_P 41 [0x93a3aa985bd59847d393a3aa95937d59,0xad599bd391e3aa92ada9393a3a887bd3,0x887dd393a3a4ada9883]) s31_cfg s31_l_10 s31_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 12 := lowSearchA s31_B s31_l_11 (by decide +kernel)

def T_raw : Nat := 18374859193996808208
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [12, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s31_B (by change LowNA s31_R s31_T 12; exact s31_L) h hlt

end PEqualNP.Outside.V_meta_130312__k12

theorem PEqualNP.Outside.V_meta_130312__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374859193996808208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374859193996808208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130312__k12.upper, PEqualNP.Outside.V_meta_130312__k12.lower⟩
