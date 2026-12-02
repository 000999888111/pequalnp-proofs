import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129225__k12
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0x3333333333333333,0x5555555555555555,0xfff0fff0fff0fff0,0xffff0000ffff,0xff00ff00ff00ff,0xaaaa0000aaaa0000,0xfffff0f0fffff0f0,0xf0f0f0f0f0f0f0f,0xfff0f0f0fff0f0f0,0xffffccccffffcccc,0xeeeeeeeeeeeeeeee],[0xfff00000fff00000,0xff000000ff000000,0x8888888888888888,0xaaaa8888aaaa8888,0xeeeecccceeeecccc,0x3333000033330000,0xfcfcfcfcfcfcfcfc,0xf000f000f000f,0xccccffffccccffff,0xaa00aa00aa00aa00,0x5555ffff5555ffff,0xcccc0000cccc0000,0xffccffccffccffcc,0xf0fff0fff0fff0ff,0xffffff00ffffff00,0xffccccccffcccccc],[0xfffff000fffff,0x5555777755557777,0xfffcccccfffccccc,0xeeee0000eeee0000,0xff000000ff00,0x2222222222222222,0xaaa0aaa0aaa0aaa0,0xffff5555ffff5555,0xa8a8a8a8a8a8a8a8,0xfafaf0f0fafaf0f0,0xffffaaaaffffaaaa,0xffff00ffffff00ff,0xdddddddddddddddd,0xaaa88888aaa88888,0xfff00000fff0,0xaaaaa0a0aaaaa0a0],[0xeecceecceecceecc,0xf0f00000f0f,0xfcfc0000fcfc0000,0xf0f0f000f0f0f,0xfcfcf0f0fcfcf0f0,0xaaa00000aaa00000,0x3330333033303330,0x3300330033003300,0xcc00cc00cc00cc00,0x1111333311113333,0xffcc0000ffcc0000,0xf0f0fffff0f0ffff,0xfafafafafafafafa,0xffaa0000ffaa0000,0xf5f5f5f5f5f5f5f5,0xffaaff00ffaaff00],[0xaaaaffffaaaaffff,0xffaaffaaffaaffaa,0xaa88aa88aa88aa88,0xfffcf0f0fffcf0f0,0x3333111133331111,0xccc0ccc0ccc0ccc0,0xff00cc00ff00cc00,0xaaaa0000aaaa,0xf000f000f000f000,0xff00f000ff00f000,0x33333300333333,0x303030303030303,0x2222000022220000,0x333300003333,0x55ff55ff55ff55ff,0xcccceeeecccceeee],[0xccffccffccffccff,0xfaf0faf0faf0faf0,0xfff0ccc0fff0ccc0,0xfffffcfcfffffcfc,0x3333303033333030,0x3333330033333300,0x8888aaaa8888aaaa,0xaa000000aa000000,0xaaaaaa00aaaaaa00,0xeeeccccceeeccccc,0x55ffff0055ffff,0xf3f3f0f0f3f3f0f0,0xffccff00ffccff00,0xeeeceeeceeeceeec,0xcccc4444cccc4444,0xfafa0000fafa0000],[0xffffff00ffffff,0xeee0eee0eee0eee0,0xfaf0f0f0faf0f0f0,0xccccffccccccffcc,0xffffaa00ffffaa00,0xffeeccccffeecccc,0xeeeeececeeeeecec,0xfffaaaaafffaaaaa,0xff00ffffff00ffff,0x3333300033333,0x3330000033300000,0xf0f0f000f0f0f00,0xff555555ff555555,0xff55ff55ff55ff55,0xc0c0c0c0c0c0c0c0,0xfc00fc00fc00fc00],[0xf0a0f0a0f0a0f0a,0x555f555f555f555f,0xaaaaa8a8aaaaa8a8,0xaa888888aa888888,0xffaaaaaaffaaaaaa,0xa0a0a0a0a0a0a0a0,0xf8f8f8f8f8f8f8f8,0xfcf0fcf0fcf0fcf0,0xf5f50000f5f50000,0xaaaa00aaaaaa00aa,0xccccc0c0ccccc0c0,0xaaa0a0a0aaa0a0a0,0xaaa0fff0aaa0fff0,0xcccf000fcccf000f,0xccc0fff0ccc0fff0,0xff33ff00ff33ff00],[0x8888ffff8888ffff,0xeeeee0e0eeeee0e0,0xfefeccccfefecccc,0x1133113311331133,0xeecccccceecccccc,0x8888000088880000,0x3300000033000000,0x55555f5f55555f5f,0xffaaff88ffaaff88,0x3333003333330033,0xaaffaaffaaffaaff,0xccceeeeeccceeeee,0xfff88888fff88888,0xeee0ccc0eee0ccc0,0xf3f0f0f0f3f0f0f0,0xfffcfff0fffcfff0],[0x3030f0f03030f0f,0xfff55555fff55555,0xaaaaa000aaaaa,0xaa00ff00aa00ff00,0xff888888ff888888,0x1111ffff1111ffff,0xccc00000ccc00000,0xcccccfcfcccccfcf,0xeeeeee00eeeeee00,0x505ffff0505ffff,0xddddffffddddffff,0xeeaacc00eeaacc00,0xffffcc00ffffcc00,0xfff0aaa0fff0aaa0,0xff550000ff550000,0xeeeeeecceeeeeecc],[0xfa00fa00fa00fa00,0x3030303030303030,0xa8a80000a8a80000,0x5550fff05550fff0,0x5757575757575757,0x303ffff0303ffff,0xf333f000f333f,0xfff5f0f0fff5f0f0,0xfff05550fff05550,0xccc0c0c0ccc0c0c0,0xeecc0000eecc0000,0xfefefcfcfefefcfc,0xaa880000aa880000,0x33ffff0033ffff,0xfafaf8f8fafaf8f8,0x88aa88aa88aa88aa],[0xf3f0f3f0f3f0f3f0,0xffff8888ffff8888,0xee00ee00ee00ee00,0xff00aa00ff00aa00,0xeaeaeaeaeaeaeaea,0xfcccfcccfcccfccc,0xf000f000f000f00,0x5557777755577777,0x5555aaaa5555aaaa,0xeeeaccc0eeeaccc0,0x5555575755555757,0xa0a0f0f0a0a0f0f,0xfaf0fff0faf0fff0,0x8888ff888888ff88,0xeeee00eeeeee00ee,0xfafac8c8fafac8c8],[0xfaf00000faf00000,0xeeccaa00eeccaa00,0xffaacc88ffaacc88,0x11333300113333,0xffaa0000ffaa,0xcc88ffaacc88ffaa,0xf8f8f0f0f8f8f0f0,0xee00cc00ee00cc00,0xffeeffccffeeffcc,0xfcfca8a8fcfca8a8,0xffccaa88ffccaa88,0xfcfcfffffcfcffff,0x5577557755775577,0xccff00ffccff00ff,0x5555444455554444,0xf5f5c4c4f5f5c4c4],[0x2220222022202220,0xccccc000ccccc,0xfffff5f5fffff5f5,0xffeeeeeeffeeeeee,0xeeecececeeececec,0x3330303033303030,0xaaaaaa00aaaaaa,0x555555ff555555ff,0xfdfdccccfdfdcccc,0xf500f500f500f500,0xff005500ff005500,0xffff3300ffff3300,0xeeeecceeeeeeccee,0xa8a8a0a0a8a8a0a0,0xcccc0000cccc,0xfff0fff0fff0fff],[0xbbbbbbbbbbbbbbbb,0xcfcfcfcfcfcfcfcf,0xa0ffa0ffa0ffa0ff,0xc8c0c8c0c8c0c8c0,0xecececececececec,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0x9999bbbb9999bbbb,0x9999333399993333,0x5555fcfc5555fcfc,0xf5f5f4f4f5f5f4f4,0xff55ff44ff55ff44,0xf0a0f080f0a0f08,0xccc44444ccc44444,0x555f000f555f000f,0x3333313133333131],[0xeeeeee00eeeeee,0x101333301013333,0xc8c8fafac8c8fafa,0xfefcccccfefccccc,0x3230323032303230,0x1133333311333333,0x3333220033332200,0xbb33aa00bb33aa00,0x55337700553377,0xaaaaaa88aaaaaa88,0x3232303032323030,0xf0a0f000f0a0f00,0x115533ff115533ff,0x5544ffcc5544ffcc,0x5555ff005555ff00,0xfdfd0000fdfd0000],[0xfcfc5454fcfc5454,0xa8a8fcfca8a8fcfc,0xffcc5544ffcc5544,0xaa88ffccaa88ffcc,0xff55cc44ff55cc44,0x1111131311111313,0x2222202022222020,0xcceeeeeecceeeeee,0x2222220022222200,0xffddccccffddcccc,0xffccddccffccddcc,0xa2a0a2a0a2a0a2a0,0xf3f00000f3f00000,0xaaaa2200aaaa2200,0xa2a2a0a0a2a2a0a0,0xaaaabbbbaaaabbbb],[0x5555ff555555ff55,0xf8f80000f8f80000,0xffeeff00ffeeff00,0x2200220022002200,0xff88ff00ff88ff00,0x4444cccc4444cccc,0x5500ff005500ff00,0xffcceeccffcceecc,0xfffcff00fffcff00,0xfdfdfdfdfdfdfdfd,0xa8a0a8a0a8a0a8a0,0xfcf00000fcf00000,0xaaaa8800aaaa8800,0xffffddddffffdddd,0xffffffff00000000]]

def s0_T : Nat := 11212726789901884315
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8,16,128]
def s0_QM : List Nat := [4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_2 : List (List Nat) := decSt W_tab 288 [0x389]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 288 [0x3ceb6,0x1d1f62,0x14767,0x14646,0x3ce4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 9404222468949967490
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,128]
def s1_QM : List Nat := [1,4,8,16,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,5,2]]
def s1_d_3 : List (List Nat) := decSt W_tab 288 [0x14653,0x14767,0x3ce4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 5 [0x43210]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 11074520467475831216
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (1085102592571150095,5,[3,0,1]) := mkSliceA (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (3689348814741910323,4,[2,3,0]) := mkSliceA (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SlicePropA s4_R s4_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(1085102592571150095,5,[3,0,1]),(3689348814741910323,4,[2,3,0]),(12297829382473034410,4,[1,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,0,3)]),(0,[]),(0,[(0,0,2)]),(0,[(1,1,2)]),(0,[(2,0,0)]),(1,[]),(0,[(2,1,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(2,[]),(3,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,128,256,2048,4096,32768]
def s4_QM : List Nat := [1,2,4,8,64,512,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 11 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[5,12,13,14,9,10,1,11,4,6,7,0,2,3,8,15],[16]]
def s4_d_4 : List (List Nat) := decSt W_tab 288 [0x5b347a3,0x5b34be6,0x17053ea,0x16f0eca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 1 [0x39]) s4_cfg (LevelNA_nil s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 288 [0x669b04e5a,0x2e79834762,0x5b34767,0x5b34646,0x669b04e4a,0x1704e4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 21 [0x2982080b0319101920918859786]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 6 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 21 [0x88b0034256001400570084]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 7 := lowSearchA s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 795741901218843403
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8]
def s5_QM : List Nat := [4,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3399988123389603631
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,8,32]
def s6_QM : List Nat := [16,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1953184666628070171
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,8,16]
def s7_QM : List Nat := [4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_3 : List (List Nat) := decSt W_tab 288 [0x15602,0x3ceb6,0x14767,0x14646,0x3ce4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 5 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 288 [0x14762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 5 [0x88880]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 2016236023498611707
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (6148914691236517205,4,[2,3,1]) := mkSliceA (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(6148914691236517205,4,[2,3,1]),(18374966859414961920,5,[0,1,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,0)]),(2,[(2,1,0)]),(2,[(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[0,1,3,4,5,6,7,8,9,11,12],[2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,2,8,16,32,64,128,256,512,2048,4096]
def s8_QM : List Nat := [4,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 7 31 11 5 32 1162219258676257 36028797018963967 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,7,0,8,1,9,10,13,14,11,12,15,17,18,19,21],[6,2,16,4,20,5]]
def s8_d_3 : List (List Nat) := decSt W_tab 288 [0x4d8630,0x5d2fa3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 288 [0x5ff3530,0x1c8f602,0x5c6424d,0x5736e762,0xe53dc762,0x5b40fa3,0x67f4c8e2,0x1c8e767,0x1c8e646,0x1704f20,0x67f44e4d,0x5b34be6,0x5b5d3ed,0x5b44122,0x5b48ecd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 5 [0x38111]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 15 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 288 [0x5b35602,0x6bf1bc762,0x669b0c8e2,0x1c8e762,0x5b34767,0x5b34646,0x669b04e4d,0x5b5ce4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 15) (nx := s8_x_4) (decHints s8_P 40 [0xebb98db0bb4888876388861995243221,0x890beb0589cb0d91bdb039]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 8 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 8) (nx := s8_x_5) (decHints s8_P 22 [0x88ab28b406000250034124]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 11068609402769217947
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceDA := [(1085102592571150095,5,[0,1,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[0,1,3,4,7,8,11,12,15],[2,5,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,8,16,128,256,2048,4096,32768]
def s9_QM : List Nat := [4,32,64,512,1024,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x8e0]) s9_cfg (LevelNA_nil s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12380302809093876687
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(6148914691236517205,5,[1,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[(0,0,2)]),(1,[]),(1,[(2,0,0)]),(1,[(2,1,0)]),(1,[(2,2,0)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[0,1,2,3,6,7,8,9,11,13,15],[4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,64,128,256,512,2048,8192,32768]
def s10_QM : List Nat := [16,32,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 7 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,0,7,8,9,13,14,16,1,10,11,12,4,15,5,6],[2,17,18]]
def s10_d_4 : List (List Nat) := decSt W_tab 288 [0x294fa9e2,0x5cf1e46,0x20c34e4a,0x6985922,0x5b5cee2,0x5b48f62,0x5b48ecd,0x16f0eca,0x6d00b62,0x44816aa,0x5b347eb,0x170e86a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 12 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 288 [0x669b0c8e2,0x5cf1f62,0x669b08c22,0x2e79834762,0x66a08e762,0x669b04e46,0x5b34646,0x5b5ce4d,0x669b04e4a,0x1704e4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 12) (nx := s10_x_4) (decHints s10_P 35 [0x50b06988580492b381b2018941381281,0x761b04ab7987]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 10 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 10) (nx := s10_x_5) (decHints s10_P 17 [0x886187b0018883124e0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 11221734126597675963
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceDA := [(17361641481138401520,5,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,3,4,5,7,8,9,11,12,15],[2,6,10,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,8,16,32,128,256,512,2048,4096,32768]
def s11_QM : List Nat := [4,64,1024,8192,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x8e0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 10002365921404881615
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[0,1,2,3,6,7,9,11,15],[4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [1,2,4,8,64,128,512,2048,32768]
def s12_QM : List Nat := [16,32,256,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9425896372874216143
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SlicePropA s13_R s13_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,4,[0,3,2]),(6148914691236517205,4,[1,2,3]),(1085102592571150095,4,[0,1,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,0)]),(1,[]),(2,[]),(3,[]),(1,[(2,0,0)]),(1,[(2,2,0)]),(0,[(0,0,2)]),(0,[(2,0,0)]),(0,[(2,1,0)]),(4,[]),(1,[(0,0,1)]),(1,[(0,0,2)]),(0,[(2,2,0)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[0,1,2,3,6,7,9,15],[4,5,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,64,128,512,32768]
def s13_QM : List Nat := [16,32,256,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 14 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,4,10,1,18,8,20,9,23,16,5,6,19,21],[22,15,17,14,24,27,13,25,26,28,30,31,32,33,34,35],[36,38,39,40,42,44,45,47,48,49,50,51,52,53,55,56],[60,61,62,64,68,7,11,12,29,37,41,43,46,54,57,58],[59,63,65,66,67]]
def s13_d_4 : List (List Nat) := decSt W_tab 288 [0x1704f23,0x5b4449a,0x5b39ce6,0x5b624ed,0x5d2eecd,0x19e585d8a,0x5bae2cd,0x17562ca,0x44e6aaa,0x2e0a6aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 10 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := decSt W_tab 288 [0x711b0c762,0x66c881d6d,0x19e581d6a,0x66ace5762,0x689034eb6,0x669af8cc6,0x19e588cca,0x669ea8762,0x6dd024762,0x669af2546,0x66c88254d,0x669ea877a,0x6dd02477a,0x669b0c8fa,0x68900c77a,0x5b347af,0x669b06946,0x5b36146,0x669b0694d,0x5b5e94d,0x669b0c8e7,0x19ee1fe4a,0x6895be762,0x707b94762,0x68900c767,0x68900c646,0x689034e4d,0x669b04e8c,0x24d8e04e4a,0x7131d4762,0x669b08c27,0x66ccda64d,0x76b644762,0x66a08e767,0x66a08e646,0x669b053e6,0x5b34be6,0x669b053ed,0x5b5d3ed,0x17053ea,0x669b04e78,0x66c880ecd,0x19e580eca,0x669af0ee6,0x669af0f62,0x669af0ef8,0x669af0ecd,0x5b48ecd,0x16f0eca,0x669b04ef7,0x19e5816aa,0x66c881786,0x66c881787,0x66c881757,0x44816aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 10) (nx := s13_x_4) (decHints s13_P 62 [0x69bb598fb056eb0498eb003ab811bb80,0x426257587910490b8b40198fb2083b12,0x88914598190b791251b8b]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 55 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := decSt W_tab 288 [0x669b04e53,0x669b04eb6,0x669b04e5a,0x5b3477a,0x669b0c8e2,0x68900c762,0x669b08c22,0x66a08e762,0x5b34767,0x669b04e46,0x5b34646,0x669b04e4d,0x5b5ce4d,0x1704e4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := levelStepA_fast (nl := 55) (nx := s13_x_5) (decHints s13_P 225 [0xd630001133bb38ab2036b23000138b3,0xa3f93182903000303893fb38b46903f,0x7a4226a24812d920311888801d31e188,0x2da111231d8110388889a188a421a036,0x494b2b6a4e01448fa118a41d81031ea2,0xaa22a78151d240350d4988810d0049fa,0x2500d76bdb7eb281d271d2884b10d52,0xd594ba44a194191d4203a0d588b20d7,0xb0459ea197bdb193b4c1d4b1d482b7b3,0xbb015b7ae95be9cb4e1c0d594b1b40d7,0x2b0b4b1b50d]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 14 = s13_d_6.length := by decide +kernel
def s13_d_7 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := levelStepA_fast (nl := 14) (nx := s13_x_6) (decHints s13_P 21 [0xd918888890179188608eb0db0b9]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 8 := lowSearchA s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 67273545946693871
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceDA := [(6148914691236517205,4,[1,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,2,3,5,6,7],[4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,4,8,32,64,128]
def s14_QM : List Nat := [16,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := decSt W_tab 288 [0x5b34762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 11068634828975616187
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (1085086035472220160,5,[0,1,3]) := mkSliceA (w := 16) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (361700864190383365,4,[4,3,1]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (67555025218437360,5,[0,1,4]) := mkSliceA (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (93823560602965,4,[2,3,1]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (16557098929935,4,[0,1,3]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (3689348814741910323,7,[2,3,4,0]) := mkSliceA (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (1080880403494997760,5,[4,0,1]) := mkSliceA (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (2459565876494606882,5,[2,3,4]) := mkSliceA (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (281470681808895,5,[0,2,3,1]) := mkSliceA (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (1085102592571150095,8,[4,0,1,3]) := mkSliceA (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (217020518514230019,4,[4,0,3]) := mkSliceA (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (6148914691236517205,5,[2,4,3,1]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SlicePropA s15_R s15_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SlicePropA s15_R s15_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SlicePropA s15_R s15_T (3674993371882992384,4,[2,4,0]) := mkSliceA (w := 8) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceDA := [(1085086035472220160,5,[0,1,3]),(71776119077928960,5,[0,1,2]),(18374966859414961920,7,[0,1,2,4]),(361700864190383365,4,[4,3,1]),(67555025218437360,5,[0,1,4]),(93823560602965,4,[2,3,1]),(16557098929935,4,[0,1,3]),(3689348814741910323,7,[2,3,4,0]),(1080880403494997760,5,[4,0,1]),(18446462603027742720,6,[0,1,2,3]),(12297829382473034410,7,[1,2,3,4]),(2459565876494606882,5,[2,3,4]),(71777214294589695,6,[0,1,2,4]),(281470681808895,5,[0,2,3,1]),(1085102592571150095,8,[4,0,1,3]),(217020518514230019,4,[4,0,3]),(6148914691236517205,5,[2,4,3,1]),(17294086455919964160,5,[0,1,4]),(12249977906276641280,4,[1,2,4]),(3674993371882992384,4,[2,4,0])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,0)]),(1,[]),(2,[(2,3,0)]),(3,[]),(4,[(1,1,2),(0,0,3)]),(5,[]),(1,[(2,1,0)]),(6,[]),(7,[(0,3,2),(1,0,1),(1,0,2)]),(7,[(0,3,2),(0,1,2),(1,0,5)]),(8,[]),(1,[(2,0,0)]),(0,[(1,1,2),(0,0,3)]),(9,[]),(7,[(0,3,2),(2,4,0)]),(10,[(2,3,0),(1,4,0)]),(11,[]),(0,[(2,2,0)]),(4,[]),(2,[]),(2,[(1,1,3),(0,0,4)]),(4,[(2,0,0)]),(4,[(2,2,0)]),(12,[]),(13,[]),(4,[(1,1,2)]),(10,[]),(14,[(0,1,0),(1,4,2)]),(10,[(1,1,2),(1,1,3)]),(4,[(2,1,0)]),(14,[]),(15,[]),(14,[(2,2,0),(2,3,0)]),(14,[(2,3,0),(2,0,0)]),(7,[]),(16,[]),(11,[(1,0,1)]),(14,[(2,1,0),(2,0,0)]),(14,[(2,2,0),(2,0,0)]),(17,[(2,1,0)]),(18,[]),(11,[(2,0,0)]),(2,[(2,1,0),(2,3,0)]),(11,[(2,2,0)]),(10,[(2,1,0),(2,3,0)]),(17,[(2,2,0)]),(0,[(2,1,0)]),(7,[(0,3,2),(1,0,2)]),(17,[(1,1,2)]),(14,[(0,1,0),(2,2,0)]),(17,[(0,0,2)]),(14,[(2,1,0)]),(14,[(2,2,0)]),(19,[]),(10,[(2,3,0)]),(10,[(2,1,0)]),(7,[(0,3,2),(1,0,1)]),(10,[(0,2,3),(1,4,1)]),(7,[(0,3,2),(0,1,2)]),(14,[(2,1,0),(2,3,0)]),(7,[(0,3,2),(2,2,0)]),(7,[(0,3,2),(2,0,0)]),(7,[(0,3,2),(2,1,0)]),(1,[(1,1,2)]),(11,[(0,0,2)]),(7,[(2,2,0)]),(2,[(2,0,0),(2,1,0)]),(11,[(2,1,0)]),(2,[(2,0,0)]),(7,[(0,1,2),(1,0,4)]),(7,[(1,0,1),(2,2,0)]),(2,[(2,0,0),(2,3,0)]),(7,[(2,0,0),(2,2,0)]),(7,[(2,1,0),(2,2,0)]),(17,[(2,0,0)]),(14,[(0,2,0),(2,3,0),(1,5,4)]),(0,[(2,0,0)]),(14,[(2,2,0),(0,4,0)]),(14,[(0,3,0),(2,1,0)]),(14,[(0,3,0),(2,2,0)]),(10,[(2,1,0),(2,2,0)]),(14,[(0,3,0),(1,2,4)]),(14,[(2,1,0),(2,2,0)]),(14,[(0,3,0),(1,2,4),(0,1,5)]),(14,[(0,3,0),(2,1,0),(2,2,0)]),(14,[(0,3,0),(2,1,0),(2,4,0)]),(14,[(0,3,0),(2,2,0),(2,4,0)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(7,[(1,0,1),(1,0,2)]),(0,[(1,1,2)]),(10,[(1,1,2),(2,3,0)]),(14,[(2,1,0),(2,2,0),(2,3,0)]),(14,[(2,1,0),(2,2,0),(2,0,0)]),(14,[(2,1,0),(2,3,0),(2,0,0)]),(14,[(2,2,0),(2,3,0),(2,0,0)]),(7,[(1,0,2),(0,3,4)]),(10,[(2,2,0),(1,4,1)]),(10,[(2,2,0),(2,3,0)]),(7,[(2,0,0),(2,1,0)]),(7,[(2,1,0),(1,4,0)]),(17,[]),(14,[(0,1,2),(2,0,0)]),(7,[(0,3,2)]),(14,[(0,1,2),(0,3,0)]),(10,[(1,1,2)]),(14,[(0,1,2),(2,3,0)]),(7,[(0,1,2)]),(10,[(2,2,0)]),(7,[(1,0,1)]),(14,[(1,1,2),(0,2,0)]),(7,[(2,0,0)]),(7,[(2,1,0)]),(10,[(1,1,3)]),(14,[(1,1,2),(0,4,3)]),(14,[(1,1,2),(0,3,0)]),(14,[(1,1,2),(0,2,3)]),(14,[(1,1,2),(2,2,0)]),(14,[(1,1,2),(2,3,0)]),(14,[(1,1,2)]),(14,[(1,1,2),(2,0,0)]),(14,[(0,1,3),(2,2,0)]),(2,[(2,1,0)]),(2,[(1,1,3)]),(14,[(1,1,3),(0,4,0),(2,2,0)]),(2,[(0,0,3)]),(14,[(0,1,0)]),(14,[(0,1,0),(2,3,0)]),(4,[(0,0,2)]),(10,[(0,2,3)]),(14,[(1,1,0),(2,2,0)]),(14,[(1,1,0),(2,3,0)]),(7,[(1,0,2)]),(14,[(0,2,3),(2,1,0)]),(14,[(0,2,0),(2,1,0)]),(14,[(1,2,0),(2,1,0)]),(14,[(1,2,0),(2,2,0)]),(14,[(0,2,3),(2,0,0)]),(14,[(1,2,3),(0,1,4),(2,2,0)]),(14,[(1,2,3),(0,4,0),(2,2,0)]),(14,[(1,2,3),(2,0,0)]),(14,[(0,2,0),(2,3,0)]),(14,[(1,2,0),(2,3,0)]),(14,[(0,3,0)]),(14,[(0,1,3),(1,4,2)]),(14,[(0,1,3),(2,0,0)]),(14,[(0,3,0),(1,1,4)]),(14,[(0,3,0),(2,4,0)]),(14,[(2,2,0),(0,4,3)]),(14,[(2,2,0),(0,4,1)]),(8,[(2,1,0)]),(14,[(2,1,0),(0,4,0)]),(8,[(2,2,0)]),(14,[(0,1,2)]),(14,[(2,3,0)]),(14,[(2,0,0)]),(14,[(0,1,3)]),(14,[(1,1,3),(2,2,0)]),(14,[(1,1,3),(2,0,0)]),(14,[(0,2,3)]),(14,[(0,2,0)]),(14,[(1,2,3),(2,1,0)]),(14,[(1,2,3),(2,2,0)]),(14,[(1,3,0),(2,1,0)]),(14,[(1,3,0),(2,2,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,3,4,5,7,12,13,15,16,17,19,20,23,24,27,28,31],[2,6,8,9,10,11,14,18,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,8,16,32,128,4096,8192,32768,65536,131072,524288,1048576,8388608,16777216,134217728,268435456,2147483648]
def s15_QM : List Nat := [4,64,256,512,1024,2048,16384,262144,2097152,4194304,33554432,67108864,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 166 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[19,0,2,17,14,6,20,27,24,35,4,41,8,54,30,25],[22,36,11,7,31,12,32,3,66,23,44,55,69,53,102,52],[68,123,47,40,39,56,26,37,42,77,38,113,1,110,112,126],[83,75,108,109,51,67,104,124,33,133,5,43,46,120,72,60],[28,34,21,127,106,70,156,50,114,74,80,90,18,78,71,45],[99,101,79,92,29,130,64,100,169,182,58,73,154,161,168,178],[63,103,167,170,172,181,15,81,175,176,183,48,202,248,155,171],[173,177,179,180,184,188,189,320,340,341,342,174,185,232,233,271],[272,291,339,412,97,437,128,144,186,190,192,196,205,217,224,226],[241,245,57,251,254,255,269,273,277,278,301,314,316,319,324,325],[326,327,344,423,93,425,442,98,136,137,191,193,194,197,199,204],[209,219,220,221,223,225,228,240,243,244,250,252,253,59,62,260],[261,262,263,267,275,279,283,284,296,300,307,313,315,334,337,338],[350,351,352,353,354,374,376,377,379,380,381,384,387,402,413,415],[420,421,422,424,426,96,431,434,436,438,439,441,129,166,16,198],[203,211,212,214,216,218,222,227,229,230,231,235,237,238,239,242],[246,249,256,257,258,259,264,266,268,293,297,304,309,322,323,329],[333,336,343,349,355,361,375,378,385,395,396,405,419,94,433,435],[107,119,121,9,10,187,195,210,213,215,61,274,276,280,285,287],[295,302,305,308,310,311,312,317,318,321,328,330,82,345,357,359],[362,364,370,371,372,383,386,391,392,394,401,403,409,410,414,95],[427,429,430,444,459,461,633,849,200,201,206,208,247,265,281,282],[286,288,289,292,294,298,299,306,331,332,335,348,356,360,366,368],[369,373,382,388,389,390,91,393,400,404,406,407,411,418,428,440],[443,445,447,450,458,118,477,582,583,734,736,135,804,142,935,1018],[1019,207,236,270,303,346,347,89,363,365,367,397,399,416,417,432],[446,449,451,453,455,456,573,589,594,602,607,613,626,627,628,630],[640,648,649,650,662,665,713,717,735,738,739,743,748,835,848,923],[937,946,947,948,975,976,985,986,1015,1016,1017,1220,1224,1276,1281,1288],[1356,1365,1377,234,290,358,398,408,452,454,460,122,466,478,480,540],[545,546,548,549,551,552,557,559,562,565,574,575,576,577,578,579],[580,581,584,590,592,593,598,601,604,606,608,611,612,618,619,621],[622,623,624,631,632,634,635,641]]
def s15_d_4 : List (List Nat) := decSt W_tab 288 [0xb761d53,0x133d084958,0xb75bb82,0xb75ce86,0x11204646,0x1119f258,0x112f56d8,0x13f43646,0x5b5f274,0x5cb56f4,0x111b43c6,0x13f443c6,0x112053c6,0x11202825,0xb75bc18,0xb75ebc6,0xb765582,0x21db26f,0x13f41825]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 19 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := decSt W_tab 288 [0x808035148,0xce472d873,0x133d138178,0xcd4d38192,0x167133816a,0x66c938194,0x19e86f18f,0x14018ca362,0xe1e645bb62,0xce8b62953,0xce47308d3,0x19ef3c969,0x82d1b4389,0x803d14dc2,0x1344384374,0x1672a64374,0x1672ac9762,0x1344519246,0x136c05ce58,0x1672bf9246,0x16a025ce4a,0x2259cce6f,0x1344384256,0x1344385c22,0x8087f53e6,0x6f5380ed6,0x635595e28d,0x80805e2f1,0x66b20a6fb,0x66b211729,0x808034729,0x13443e9774,0x1672ac9774,0x133e8c9789,0x6cf20c9762,0x133f25bb62,0xce4899762,0x13443ee2c2,0x1344d7bb62,0x13443e9767,0x13443e9646,0x134427ce7a,0x1356aa4e58,0xcee6a4e72,0x90438584958,0x1672ac9767,0x1672ac9646,0x167295ce7a,0x168aca4e4a,0x6862a4e74,0x1812892b67,0x1812892a46,0x80de92fe6,0xd0c50d3e9,0xd0c4f8ed6,0xd0c4f8ec9,0x16c8029466,0x808041426,0x82d0acee3,0x133e801a26,0x82d0ad889,0x669b04f2a,0x6cf1f49466,0x133ee3eb62,0x133e74c4c6,0x1672949466,0xce472d867,0xce4719466,0x134495eb62,0x134426c4c6,0x13450f6b62,0x134427cee4,0x134426a666,0x133d082678,0x134431f3e6,0x133d1373f8,0xcd4d37412,0x1344268f0d,0x133ba6f2d8,0xcd366f2f2,0xd53809466,0x167303eb62,0x167294c4c6,0x167294a666,0x167128266a,0x16729ff3e6,0x16713373ea,0x66c937414,0x1672948f0d,0x166fc6f2ca,0x66b26f2f4,0x733de1466,0x82d0acee5,0x82d0afa27,0x82d09b626,0x3012283629,0x133e8f1f82,0x84b137b67,0x84b137a46,0x82d0acee6,0x808041666,0x823357fe6,0x25022ad3e9,0x2502298ec9,0x60d71374,0x5e8765e28d,0x1867c71367,0x8632717e6,0x6cf1f48ec9,0xd1bfa53e9,0xe6f47a53e9,0x66c8eff29,0x54e99e6749,0x94fc1e6aa9,0x13407dfb62,0x8045bfb67,0x24d7ace49,0xce472ce54,0x1344269e86,0x133d081e98,0x1672949e86,0x66c881eb4,0x8092b6f82,0x952574782,0x80805e36d,0xb75bb74,0xcea224782,0xcea225a86,0x1b40c35a86,0x11202382,0x11203686,0x1119e298,0xce4848774,0xce8b5c782,0xce8b5da86,0xcd1f062a1,0x80db56a46,0x803c07258,0x803d5d6d8,0x133e736a46,0x1672934782,0x1672935a86,0x13f41382,0x13f42686,0x5b5e2b4,0x681e26a46,0x681e4f24d,0x681fa56cd,0x8082d0ecd,0x803e78eca,0x669d78ec9,0x806c096aa,0x81ed1a6aa,0x181265bb67,0x181265ba46,0x13448d0f67,0x13448d0e46,0x134427cee7,0x134e25a7e6,0x134e1f53f8,0x134e1e0ed8,0x181ae417e6,0x180ca5d414,0x180ca48ef4,0x18f6291367,0x136a9a938e,0x111b138e,0x136a9a9367,0x136a9a9246,0x133e75ceaa,0x1350f997e6,0x133e748f2b,0x133e748ee1,0x8164417e6,0x401df5bb67,0x80dc5bfe6,0xce472d3e9,0xce4718ed6,0xce4718ec9,0x8080377c6,0x382424138e,0x13f4138e,0x1b40c377c6,0x3824241367,0x3824241246,0x167295ceaa,0x16851997e6,0x1672948f2b,0x1672948ee1,0x669b562e1,0x19cf0bd45,0x669b562ef,0x21feace6f,0x19e58886f,0x19e86e40f,0x19d1a62ef,0x133fe8a38e,0x134439878e,0x136a9fa38e,0x1120238e,0x136a9fa367,0x136a9fa246,0x134427ceaa,0x1344398be6,0x134427d401,0x1344268f2b,0x1344268ee1,0x1344f9e767,0x1371be27e6,0x1371b7d3f8,0x134427d3f6,0x13442ce2d6,0x133fe762d8,0x13442ce2c9,0x80dbce2f2,0x133d0e7709,0x134443a767,0x133d0820d8,0x134443a646,0x133ba0b0d8,0xcd360b0f2,0x133ba0b309,0x135c5c4e58,0x1344285ae2,0x80dc5bb8e,0x80db577c6,0xcd1f07fc9,0xce8b62ee7,0xce4e0eb62,0xce47308c7,0xce471c4c6,0xce472ce6e,0x381ba5bb8e,0xce484878e,0xb75bb8e,0xce8b5c818,0xce8b5f7c6,0xcd1f07fe1,0x381ba5bb67,0x381ba5ba46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelNA s15_T 5 s15_d_5_0 := levelStepA_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 127 [0x40da3d5b15115cd21d5cd880b40d2181,0xd2b821d82b5582b1e1b40d2b9a3d1a3d,0xdd98b3d163db9863d21d21d863d21d21,0xdb3d888863d40d874d140db90bb3d103,0xd140d04db984d103d35dd984d163d863,0x1d21d14d2921d21d1b1b03d84d40d835,0x4d94d21d21d94d821d21d14db9d914d2,0xc73d2949873d21d21d73d290e0bf99,0xd3dd00c8b4d21d21d8b4d21d5cdd]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := decSt W_tab 288 [0xce472ceaa,0xe9e895bb62,0xe9e895bb67,0xce4848be6,0xce472d401,0xce4718f2b,0xce4718ee1,0xce472ced3,0xce8b6cfc7,0xcd1f562e1,0x19e5e814f,0x19cf0bd4f,0xce8b66182,0xcd29db261,0x19e58ad8f,0x80434c3f8,0x80db54c25,0x80e2877e6,0x1a40f3309,0xcd1f562ef,0x19e58460f,0x19cf0d60f,0xd53808ec9,0x19d873ac9,0x19e5914e9,0x133e734c25,0x808034cd0,0x31af203fe6,0x40267417e6,0x401835d414,0x16729ae2d6,0x81647e2ca,0x8080ae2f4,0x16729ae2c9,0x66c8e9689,0x16712820ca,0x1672b1a646,0x1723228ed6,0x166fc0b0ca,0x66b20b0f4,0x66b20d289,0x681e24c25,0x808b703e6,0x8080ae32c,0x669b5a9a9,0x8aebe7b67,0x85c297fe6,0x6514aad3e9,0x8f18917e6,0x8899c6aaa,0x8080b29ad,0x803c5a9aa,0xb3f0b7f49,0x300f5562c9,0x66b216b89,0x406e1a6a9,0x12ebf3f0ec9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelNA s15_T 5 s15_d_5_1 := levelStepA_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 10 [0xc4d3ba4da4d24d813d13db9d9]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ s15_d_5_1)
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := (LevelNA_append s15_l_5_0 s15_l_5_1)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 297 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 288 [0x7f3e6e053e9,0x808034782,0x90903af1d9a,0x90451f91d6a,0x96923b35bb3,0x90903ba819a,0x9045204816a,0x15acae35d873,0xe8766905873,0x15a7e5b7d873,0x134427d873,0xe85cc805873,0x90438638178,0xe6c2e638169,0x7abd2105873,0x15a17663816a,0x736e6638192,0x1940e5b05873,0x167295d873,0x7522173816d,0x20716263816a,0x904386daa6a,0x90777f19aaa,0x73a25f19aa9,0x4f5081b05873,0x932a9505873,0x4f4bb663816a,0x1d22ff19749,0x736e6638185,0x9103ea7c762,0x90f7e72ce53,0x736e6581d8f,0x15a7e5b7f7f3,0xe6c2e86f169,0x15a7e5b80213,0x15acc0b84e53,0x15a7e5b7e167,0x15a7de981d78,0x15acacc81d69,0x90f6ec81d92,0x9e480354762,0xfe2312b5c762,0xe85cc8088d3,0xe8115184e53,0xe85cc806167,0xe6c2e581d81,0x904386d93f8,0xe6c2e6d93e9,0x1d223212709,0xe6c2ea7d969,0xe6c2e581d8f,0x9043892556a,0x9f14b05ce4d,0x9f146c04e4a,0x9190b281d6a,0x90906881d94,0x90906881dcc,0x90783466aaa,0x73a31466aa9,0x932a9506167,0x1d23b466749,0x56b453dff49,0x73a72d49aa9,0x36113a581d69,0x90438effd6a,0x9043858992a,0x1d223ac4f49,0x1d27cd49749,0x90903b04efe,0x736e6589945,0x736e658ddc9,0x15a7e0164389,0x9044adbfa2a,0x736f8dbfa29,0x15a6612d1362,0x976551da1362,0x90923a40b62,0x90903c0c3d3,0x9279c3b4362,0x909190c176d,0x736f8dc1769,0x96f8c064362,0x15a7e5c85f82,0xe85cc90df82,0x9044afb7258,0xe6c40fb7249,0x91c62e096aa,0x74f10e096a9,0x932a960df82,0x1e71ae09349,0x90f6c00c374,0x15a641c0c374,0x7521ea0c374,0x90903c0c382,0x909190be28d,0x9044adbe28a,0x736f8dbe289,0x1b14a01a1362,0x7a7040a1362,0x1b0e37b04ed6,0x1b0e6985ce4d,0x1b099b55ce4a,0x7371555ce8e,0x7521ea71762,0x90903b04e7a,0x90451fa4e4a,0x736fffa4e49,0x15b7ea684362,0x1b0e38510b62,0x1b1e40a64362,0x15acae5f9362,0x1344519362,0x90f6c1a1246,0x9046755ce58,0x15a641da1246,0x15a1a555ce4a,0x39b0a9da1362,0x1672bf9362,0x7521eba1246,0x20719155ce4a,0x90903af0f56,0x90935848ecd,0x90467548eca,0x73715548ec9,0x9043858b0ca,0x93c488816aa,0x4f5081da1362,0x932a97a1362,0x4f4be555ce4a,0x20700881349,0x7371555ce65,0x15a7e07e0b62,0x90904288a46,0x7376d9cce49,0x15bb18d64362,0x90f7e834362,0x1955bcd64362,0x1ea8dbc0c246,0x736f8dbce61,0x90903c0c277,0x736f8dbce6f,0x15a7e5c88ec2,0xe6c41309a49,0x15a7e6300b62,0x90f6c688a46,0xe6cb59cce49,0x15a7e5c8ca62,0x15acc0c8c362,0x15a7e5c84246,0x15a7f11bce58,0x15acbf4bce49,0x90f814bce72,0xe85cc9169e2,0xe811528c362,0xe85cc90c246,0xe6c40dbce61,0x90f6c00c277,0x90f6c00c256,0x9044ada8ed8,0xe6c40da8ec9,0x1e6f7482309,0x90f6c00dc22,0xe6c40f7a649,0xe6c40dbce6f,0x90904510a46,0x904ed2cce4a,0x15a641c0c256,0x90903c0c295,0x15a641c0dc22,0x90903c16b02,0x90903c0c3d4,0x9190ca6ff42,0x37e504534362,0x9190ca64246,0x9191dabce4a,0x909190bce74,0x1940fb0bce49,0x90903b04f31,0x909046e2646,0x909dc1c4e4d,0x737bbec4e49,0x90903c0c296,0x909190bceac,0x909190aa0cd,0x9044adaa0ca,0x91c3de0a6aa,0x74eebe0a6a9,0x932a960c246,0x1e6f5e0a349,0x1cd9f1197f49,0x9091927a64d,0x74f0c9b16a9,0x909049e3f62,0x36114cdbce49,0x90544074e4a,0x9044af7a64a,0x1e7169b1349,0x90903c0c3b7,0x90903c13082,0x736f8dc2de9,0x736f8f7a665,0x736f9569249,0x9645140628a,0x1b0e37b04eda,0x1ba195704e4a,0xa3627704e4a,0x909bcc6c774,0x90903b04f32,0x9d471a04e4a,0x8071fa04e49,0x90903af0f5a,0x99c616f0eca,0x7cf0f6f0ec9,0x9043858b54a,0xad005e581349,0x6dee26f0a349,0x736e7890e49,0x90f6c2aa382,0x90903cff2c4,0x9094827f24d,0x9090484ee46,0x90f6c2a8646,0xe6c6fd84e49,0x37e4f1fa8646,0x37e536184e4d,0x909480853ed,0x73727d853e9,0x90903af0f44,0x90948070ecd,0x90479d70eca,0x73727d70ec9,0x90906889c8d,0x736e6589c89,0x783c95816a9,0x90a5dab4762,0x90a150dc646,0x90977024be6,0x7b8a29053e9,0x90903af0fb5,0x7b8a28f0ec9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 218 [0xb112b1a3d152b15cd88b56b298452929,0x254163d42da3d1863d3b2929a3d293b2,0xb3d218b3d2b55a3d552b5225a3d103d4,0x984d29010f9c3d290f9a3d142224140d,0x804da1d35d8684d2903d14963d40d6b2,0x73d5889ba974d40db3d20c3df980b35d,0x81db4d4213d48ea8b4d18a4dcba973d5,0x49c4d4924dc2d494981d1bfd79798d3d,0x6d7945d549797913d2524dc4d024d69,0x9dfd4b2fb497915b79c9a906d645d349,0x4e4d48dfd1e4d1d4d496b13b824dd4d4,0x23beb42244092291d11cb01549845d5,0x5be983b0b692beafb]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 288 [0x9090454d767,0x9090454d646,0x90903b04f36,0x8087f4f67,0x9098f394e46,0x8087f4e46,0x909041be7e6,0x736e55866d6,0xb607c3af1466,0xb609859bc646,0xb60962034be6,0x90903af0fb7,0x9310f3f60e6,0x93112366fed,0x3443e8766fe9,0x93110c9eecd,0x3443e709eec9,0x34471b29f6a9,0x90a167cce4d,0x90f6c0d6fe6,0xe6c2e766fe9,0x90438582577,0x9043709eef7,0xe6c2d09eec9,0x37e4f1dd6fe6,0x37e4f4b66fed,0x90438582596,0x9043709ef16,0x37e4f349eecd,0x909041083e6,0x909274de2cd,0x904591de2ca,0x737071de2c9,0x73a3b3deaa9,0x90904e66246,0x738a12ca6a9,0x6355934774,0x96c57d34782,0x96c57d5e28d,0x1b6b2395ce4d,0x1b0e37b04e9b,0xa3af9e5ce4d,0x90903b04f39,0x1b0fd605ceb1,0x9a602134774,0x9a60215ce4d,0x90903b04f04,0xb7d515b04e49,0x965ef948ecd,0x90903af0f1b,0x6fc045af0ec9,0xb83201934774,0xb8320195ce4d,0xb7d515b04e9b,0x6fc045b04f04,0x6355948ecd,0x6fc045af0f1b,0x669af0f1b,0x66c8816fb,0x808048f31,0x76f58f20a6a9,0x669af0f85,0x90906888729,0x66c888729,0x90903b12ac2,0x736e7501a49,0xa4160b8146a,0x90903af9efa,0x90451f99eca,0x90fa6679762,0x9098f501762,0x1b0e37b04e5b,0x15acc66a4e4b,0x1941022a4e4b,0x909f7274774,0x90f6c071774,0x15a641c71774,0x7521ea71774,0x90903c71782,0x90903b062ba,0x909202a628d,0x90451fa628a,0x736fffa6289,0x90903c71789,0x15a6611a1762,0x90903c717a3,0x6a584fc71762,0x90903cff27a,0x9045219f24a,0x90903c717d3,0xa4492f9a362,0x90903c7185a,0x90904603b62,0x15acae4c9762,0xe8766a71762,0x1ea8dbc71762,0x90f6c0762c2,0x90f6ca03b62,0x15a7e5ce9762,0x13443e9762,0xe85cc971762,0x90f6c071767,0x90f6c071646,0x90f6bf04e7a,0x90451fa4e58,0xe6c47fa4e49,0x7abd2271762,0x15a641c71767,0x15a641c71646,0x15a641b04e7a,0x15a18ffa4e4a,0x736fffa4e72,0x9190cac9762,0x1940e5c71762,0x1940fdfb9762,0x1672ac9762,0x7521ea71767,0x7521ea71646,0x7521e904e7a,0x7523b0a4e4d,0x736fffa4ea1,0x20717bfa4e4a,0x90903b0541a,0x909202a53ed,0x90451fa53ea,0x736fffa53e9,0x90903af0efa,0x90920290ecd,0x90451f90eca,0x736fff90ec9,0x9090470ae7a,0x9090688494d,0x9043858494a,0x736e6584949,0x924419816aa,0x756ef9816a9,0x4f5081c71762,0x932a9671762,0x4f4bcffa4e4a,0x1eef9981349,0x79565471762,0x736fffa4e65,0x1b14da50ce4b,0x90fa64f9466,0x945e4e81478,0x1812892b62,0x1b0e720e4767,0x1b0e720e4646,0x80de92b67,0x90fa650ce46,0x80de92a46,0xd0c50ce49,0x9093e0e4be6,0x778901053e9,0x90903af0fbb,0x778900f0ed6,0x778900f0ec9,0x9692014d762,0x9098f381466,0x9691f6f6b06,0x73c63be04e4b,0x3a10c5704e4b,0x16c803ce4b,0x7371568f1466,0x9090688155c,0x808034819,0x4d84ce036266,0x9043858bf6a,0x1b0e37b05889,0x133e75d889,0x90903ba9a26,0x90438639a2a,0x15a661034e5b,0x15a661035867,0x15a661021466,0x976551b04e5b,0x976551b05867,0x976551af1466,0x9279c2ace4b,0x90f6cb1f362,0x90903b04f3d,0x909e061ce4d,0x11af1b3b04e5b,0x1b0e37b04eed,0x90903afcaa6,0x1b0e37b058a3,0x90903bab766,0x34b405e04e4b,0x39b0a9b04e4b,0x6cf1f5ce4b,0x6a584faf1466,0x90903b04f3e,0x3443e8581485,0x9578398146a,0x1b0e37b0629b,0x1b0e37b05882,0x1b0e37b04e76,0x9597ffb04e4b,0x1b149ff04e76,0xeef84a04e4b,0x1b149ff04e5b,0x1b149ff05867,0x1b149fef1466,0x1b096c581478,0x7a703e04e5b,0x7a703e05867,0x7a703df1466,0x1b0e37b06a67,0x1b0e37af2666,0x1b0e3a88266d,0x1b096c58266a,0x736e65826ae,0x1b0e3a9373ed,0x1b096c6373ea,0x736e663742e,0x1b0e3926f2cd,0x1b096af6f2ca,0x736e4f6f30e,0x1b0c9f16faaa,0x909041e6b62,0x133e75ce76,0x90903af44c6,0x167295ce4b,0x15acae35ce5b,0x15acae35d867,0x15acae349466,0xe9dd3704e4b,0xce472ce4b,0xe8766905867,0xe87668f1466,0x3f189fb04e4b,0x1ea8dbaf1466,0x90903b04ee4,0x90f6c5e6b62,0x134427ce76,0x90f6bef44c6,0x90f6cd7eb62,0x15acad1e1a4b,0x15a7e5b7d867,0x15a7e5b69466]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 396 [0x916d098b6928db9795892916d09529d9,0xda1d3b6bdbb9e9398a928d1916db9696,0xb1338d9b1526d26d38d5295226d35421,0xd48d2a6b331d48dba00da93bb7526d49,0xaefd6900d03696941d48d72dcb1b4931,0x41aefd72df901aebb91b2a431b2aefda,0x8d134d8858d158d2510b2281d112936d,0x188cd13d144d113d13f113ffb4403f26,0x188881b44d4978d498cd158d13b2b16b,0xfb946d13d410b33f42d1b823faa1b44d,0x94b27cd22b5130c244d1179188d42823,0x9b99b99bcd2218acdb99cd88887b44d4,0x1eaea8ccdea218f1d44227b24140d6bb,0x91b56d4998d8929dcd0897a29ccd8ccd,0xddb490b98d021149b8d6969dcd0695a6,0x9490ecd49c0decd5fb490b5baba888dc,0x8d2929c0d68d066d09c8dbb2b49c8d74,0xa20b66d70bd8d29c0d08d8d69c0dc0dd,0xe8d349c0de8d5fb0b5797903f593b2be,0xdd999933983a3aea8ccddbea2ea2735,0x3d1dd0b6949c0d1dd29fb492b29790dd,0xe4944d81dd529fb4b22dd5fb0b579791,0xdd32bea65d5955d39c0d49855d49a3d1,0x9c0d3dd2929492b29bafbaf292949c92,0x18cda6f83dd694]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 288 [0x15a7de981478,0x134427ce5b,0x134427d867,0x15acacc81466,0x1344269466,0x133d081478,0xcd4c81492,0x3f1f07f04e4b,0xe85cc805867,0xe85cc7f1466,0x90f6bf04ee4,0x90f6bef2666,0x90438582678,0x90f6bfa73e6,0x904386373f8,0xe6c2e6373e9,0x90f6bef0f0d,0xe6c2cf6f2d6,0x90436f6f2d8,0xe6c2cf6f2c9,0x1d223170709,0x7abd2105867,0x7abd20f1466,0x15a641af2666,0x15a17658266a,0x15a641ba73e6,0x15a1766373ea,0x736e6637412,0x15a641af0f0d,0x736e4f6f315,0x15a174f6f2ca,0x736e4f6f2f2,0x9190c949466,0xd2dcfbe25066,0x196dc3b5ce4b,0x39b0a9b058d4,0x39b0a9b04e5b,0x39b0a9b05867,0x39b0a9af1466,0x39b0ac88146d,0x39abde58146a,0x736e65814ab,0x1940e5b05867,0x1940e5af1466,0x1940fde39466,0x167295ce76,0x167295ce5b,0x167295d867,0x1940e8881466,0x1672949466,0x167128146a,0x66c881494,0x7521e8f2666,0x20716258266a,0x7521e9a73e6,0x752217373ed,0x2071626373ea,0x7521e8f0f0d,0x736e4f6f347,0x7522006f2cd,0x736e4f6f321,0x207160f6f2ca,0x90903b04f3f,0x90903ceb308,0x9090470ae46,0x90510c54e4a,0x90903ceb3e6,0x9043877b3ea,0x736e50b32d6,0x909053b32cd,0x904370b32ca,0x736e50b32c9,0x9076b2b3aaa,0x4f5081b04e5b,0x932a9504e5b,0x4f4bb658266a,0x1d2232b3749,0x736e6582685,0x90911f262cd,0x90443c262ca,0x736f1c262c9,0x90777e26aaa,0x73a25e26aa9,0x4f5081b05867,0x932a9505867,0x4f4bb66373ea,0x1d22fe26749,0x736e6637405,0x90438585eaa,0x1d2231704ca,0x73705ab1466,0x9090520eead,0x90436f0eeaa,0x736e4f0eea9,0x7c8a72f1466,0x7388bd130cd,0x1d095d130ca,0x905ddd126aa,0x7388bd126a9,0x4f5081af1466,0x932a94f1466,0x4f4bb4f6f2ca,0x1d095d12349,0x795652f1466,0x736e4f6f2e5,0x56b39d9ff49,0x1f561d8146a,0x7377075ce4b,0x4dce78a04e4a,0xa462c104e4a,0xa47ca65ce4d,0x4d9806c34646,0x9ffb5934646,0x4d89aa848762,0x4d89aeb5c646,0x4d8997f04e61,0x9104b784646,0x4d84c9bf0ed8,0x4d84cb30a6aa,0x15b7e4a5ce69,0x15a7e004b626,0x9043858c1aa,0x90438896bea,0x904371ceaca,0x736e51ceac9,0x82d0ace69,0x1d2233cef49,0x15a661034e54,0x133e8f1f74,0x9092300c782,0x90903b062cc,0x92772e0628a,0x1b0e57034e70,0x15b7e4bf1f67,0x1b0e7edec767,0x1b5980a04e4a,0x90923034ec8,0x90923038207,0x90923023e06,0x75a23b83e09,0x15a7e0428e46,0x15dff04f1f67,0x15a7e01f23e6,0x15a6610353e9,0x15a661020ec9,0x15a6611f2762,0x909a1b94be6,0x9094adecbe6,0x9544ca053ea,0x9544c9f0eca,0x786fa9f0ec9,0x9043858c2ca,0x84b137b62,0x5be8f4581349,0x90903af8966,0x909042edfd3,0x80803481b,0x80803c566,0x9766f0034be6,0x9279c2ace47,0x75a792753e9,0x7d4c14767,0x90a702dc767,0x92772e562ca,0x75a20e562c9,0x736e65eb189,0x823357b67,0x2973fc5e6749,0x823357a46,0x2973faf0a349,0x87c0e2f0ec9,0x25022ace49,0x736e6592a49,0x7f580f053e9,0xe6c2e9dabe9,0x73a67616aa9,0x90903afeea6,0x909056dd2cd,0x736e53dd2c9,0x73a195ddaa9,0x5e87634774,0x93113834782,0x9311385e28d,0x93172e8c767,0x1b750e469362,0x1867c71362,0x1b6655634767,0x1b665565ce4d,0x1b0e37b04eee,0x935e1b34767,0x90903b04e8b,0x96fda469246,0x863271367,0x863271246,0x6cf1f5ce49,0x96121634be6,0x9612165d3ed,0x96121648ecd,0x90903af0f6e,0x6a584faf0ec9,0xaa17de34767,0x931138ae2cd,0x3448b3b562c9,0x3448b68e6aa9,0x9310f405405,0x3443e85e6645,0x3448b520a6a9,0x9310f3f0ee5,0x3443e6f0a245,0x736e6592c89,0x344407ac4e65,0x80df71767,0xd1bfa4e49,0x78a2ec053e9,0x8cf9b1767,0xe6f47a4e49,0x80805d471,0x84dca53ea,0x6b3ba53e9,0x66c88ab29,0x54e9981349,0x886be53ed,0x94f94053e9,0x94fc1816a9,0x90f6c639782,0x15a7e5b7eb87,0x15a7deb8f258,0xe85cc806b87,0x9043878f7f8,0xe6c2e78f7e9,0x8045bfb62,0x1d24810a309,0x90903cff28b,0x9079016eaaa,0x73a3e16eaa9,0x804c13b67,0x932a9506b87,0x1d24816e749,0x594d2a97f49,0xe8766904e54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 543 [0xdc2d1294985dd2b12b292b294dd2b129,0xbfd09dbfd23fc2d2988f8d2b155d2946,0xb6dd163d33fc0dc0d82b0b5dd165d3dd,0x9eac0d1b7dd6b103d4988d16b1c0d1b0,0xcd6dda95dde9494ddc965d596955d398,0x9a8da6d8dde909da6d6998d86d89f8dd,0xa96d34d09d34d0b0b5b2dd51ab8d19d6,0x9c0d54d5fb490b57943fba855d7757bb,0xd559cd23d154989dd520b54979791fb4,0x54decdcfdc6dcfdacd23d7988b6d5255,0xd1b0b29d2b3dc0dbcd1282b0b9dd265d,0x6d389ddc0d1b49d4b274d4910f4949c0,0xee3d7d6dcbbabdd3c6d59d339d39dab,0xe2d01d7b5969de98dd20f8820f3971d0,0x76d073d66d0a988cddd8d295959e9e2d,0xd21d34d99d3b13b1292989d89d088cdd,0x53ba592e2d3140c3321de2d21d99d121,0xd53f631dab5969edd8a89a9dd0d3790a,0x91a2e2de2d53f08a9d000e2da90e2d66,0x2953addd03b96969fdd46958929fdd42,0xd0a9d4a8989b9d73933eb529140c0529,0x9b9d0edd6979da901da90ed0ed897ab9,0x1d20d11a180ed0f91a89d1ae6de6d69e,0xfe2d5d1d575d55275d59d554b6f821da,0x85d5ba575d85de2deaead1d85da9eab6,0x969f6d0698b69e8dd1d58989f6d05589,0x900d293f6d491a30f5049a97979530f6,0x9c9d8989fa0897a8989fa2330a30f0ee,0xfa08989fa61dc9ddb4962dc9d04b2114,0xd0300d89db4962d40f0db494940f8989,0x807d2a1340f517d898a038a8907d8900,0x3891a12d17d101a12d1a33d07d104949,0xd9d21b4961dd9d2a2361dd9d90d00da9,0x959a4d61dc9d8963f398950f8941d33d,0xd71d891a73f73fc40ce959850f59095,0x9d9b1a17dd9898bd93b38a0b898ad9d2,0xe]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := decSt W_tab 288 [0x134427ce54,0xe85cc804e54,0x90f6bef1e86,0x90438581e98,0x15a641af1e86,0x1940e5b04e54,0x167295ce54,0x7521e8f1e86,0x75221681e8d,0x90903af2e46,0x90438582e4a,0x904386ed7ea,0x909053256cd,0x904370256ca,0x736e50256c9,0x9076b225eaa,0x90903b0730f,0x1b0fd6036a46,0x909fb6cda86,0xa1aec60628a,0x9de12434782,0x9de12435a86,0x9de1245e28d,0xcea224774,0x1b40c34774,0x90f70334782,0x90f70335a86,0x11202374,0xce8b5c774,0x80db54782,0x80db55a86,0x803c06298,0x133e734782,0x133e735a86,0x1672934774,0x13f41374,0x681e24782,0x681e25a86,0x681e4e28d,0x90903c5f646,0x904386ef64a,0x808036a46,0x80805f24d,0x803c0724a,0x669b07249,0x8081b56cd,0x803d5d6ca,0x669c5d6c9,0x806aedeaa,0x181265bb62,0x1b14b8224767,0x1b14b8224646,0x1b230ec34767,0x1b230ec34646,0x1b0e37b04e61,0x98792e34767,0x98792e34646,0x90903b04ee7,0x15b7ea57ce67,0x13448d0f62,0x15b7ea57ce47,0x134e25a367,0x134e25a246,0x134e1f4e58,0x1b14b2848762,0x1b14b6b5c767,0x1b14b6b5c646,0x1b149ff04e61,0x90fe0aec767,0x90fe0aec646,0x90f6bf04ee7,0x1b0fdbb54be6,0x1b0fd1c053f8,0x1b0fd1bf0ed8,0x1b0e37b04ec8,0x1b0e37b08207,0x1b0e37af3e06,0x15b7e4f1bf67,0x15b7e4a34be6,0x1b0e37b04ebc,0x1b1e40934767,0x1b1e40934646,0x1b1e4095cebc,0x1b1e4095ce47,0x181ae41367,0x181ae41246,0x180ca5ce74,0x1bb66c834762,0x1bb66c834767,0x1b0e4fe24be6,0x1b0e4fe4d3ed,0x1b0e4fe38ecd,0x9096758cbe6,0x90a2a694762,0x90a2a694767,0x1c0683a34767,0xaa4b2034767,0x1b0fd60ae2cd,0x1b0fd1c562ca,0x1b0e37b562c9,0x90903b5630e,0x1b0fd49e6aaa,0x1b0fd330a6aa,0x15a7e078fb62,0x90904237a46,0x73767eace49,0x15a7e004b3e6,0x90903af8846,0x90903dde3e6,0x90903af0f91,0x904371a62f8,0x736e51a62c9,0x15d800699362,0x136a9a9362,0x1350f99367,0x15bb18c5ce46,0x1350f99246,0x133e75ce61,0x816441367,0x816441246,0x15a7e5b917e6,0x15a7e005ce77,0x15acae35ce56,0x15a7e0048ef7,0x15acae348ed6,0x90f98114767,0x90f98114646,0x90f6bf04e8b,0xe9dd3704e49,0x90f7e72ce47,0x80dc5bb67,0x90f7e72ce46,0x80dc5ba46,0xce472ce49,0x4821ba224767,0x90f84224be6,0xe87669053e9,0xe87668f0ed6,0xe87668f0ec9,0x93abe241362,0x93aafe3478e,0x80803478e,0x93aafe34767,0x93aafe34646,0x90903b04eaa,0x3f189fb04e49,0x9191f199246,0x91ddac34be6,0x90903af0f2b,0x1ea8dbaf0ed6,0x90903af0ee1,0x1ea8dbaf0ec9,0x1ea8dc1e6b62,0x3f189fb04e76,0x1ea8dbaf44c6,0xbb8490c34646,0x3f2d76c3478e,0x1b40c3478e,0x3f28bb199362,0x3824241362,0x3f2d76c34767,0x3f2d76c34646,0x3f189fb04e61,0x1ea8dbb04eaa,0x1685199367,0x1955bcc5ce46,0x1685199246,0x167295ce61,0x1ea8dbaf0fe6,0x1ea8dbb053e6,0x1b40c34be6,0x669b05401,0x736e6580ee1,0x1ea8dbaf0ee6,0x1ea8dbaf0f2b,0x1ea8dbaf0ee1,0x669af0ee1,0x736e6582df2,0x19e582d45,0x736e658100f,0x90f7033aee7,0xa1154434767,0x90903b05417,0x90f6bf562f8,0x90903b562f7,0xe70f9b562c9,0x669b0540f,0x736e65845e9,0x736e6580eef,0xe6c2cf0d709,0x736e4f0d5e9,0x669af0eef,0x90903b0dae2,0x736e65894a9,0x736e6f63e49,0x15a7e62afb62,0x90f6c637a46,0xe6cafeace49,0x15a7e5b7ceb2,0x15a7e5b7f7e7,0x15a7e5b6b3e6,0x15acacc833e9,0x90f6bef8846,0xe6c2e588849,0x90f6c1de3e6,0xe6c2e86e3e9,0x90438583417,0x90f6bef0f91,0x904371a62f7,0xe6c2d1a62c9,0x19e58340f,0x15a7e5b81ac7,0x15acad1e1a49,0xe6c2eae1fe9,0x15a7e6365f62,0x15a7e5b80207,0x15a7e5b6be06,0x15a7e5b85667,0x15a80c2fa362,0x15a7e5c98767,0x15a7e5c98646,0x164679f98762,0x15d7f3a98762,0x136a9fa362,0x15acc0b84e47,0x1344398767,0x15acc0b84e46,0x1344398646,0x134427ce61,0x15a7e5ecf762,0x15a7e5b68fe6,0x15a7de980ff8,0x15acacc80fe9,0x90f6ec81012,0x15a7e5ecf767,0x1371be2367,0x15a7e5b7d3e6,0x133fe8a7e6,0x133fe253f8,0x134427d3e9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelNA s15_T 6 s15_d_6_3 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 915 [0x8e9d18f9d2929e9d11829b4d2b12981d,0xf55e9d21d522d3d5513de9d3b1f9daa8,0x95d2126dcaf3aa5293d980b83f70f283,0x981ed85b3f4b521c3f514221111b2188,0xadbfd80f2b195d11121d7b1182958d2,0x80f6b29a1d27d186b95dd3f1112ed21d,0x3edaa90f12b0adb9aa10dc6f2990f12b,0x9d2942d42d8c6f12ed40d42deb840daa,0x4b90adb90eaad96b29a0f4d980f6b299,0x81b218f3f1495d2113b13b1b9b9aaa0f,0x24edcfdb0f595d2221d6b2221d5227cd,0x4edb92ad4b58d0f4b3fb0f5f3fc0f1b2,0x1b90f40d40d8e0f4111b9b90bd0f41ed,0xed910d1b37d199e0f29298837d3994b,0xdaaaad910d47d49910d4b5d90b4ad299,0x43aab9aab91b4ad230eb9aa2b37d133a,0xa995d1e9d40d8f0f21fb40d9bb9aa47d,0x4b5b9c3fd939f4d1ed57d1eaea857ddb,0xa8811f1dba9eaea0e1b40d59e9b93929,0x952dd9d9867d17a57d11f6b296b2b11e,0xaeab9b90b67d15af4d5ed0adb9f9d494,0x57d39d3fea40d877d1a9ea2ed40d60fe,0x77d3967dfa6ed595ed3911f27df4d1ad,0x54b5155159bb2ada2d57d2367d87d3ed,0x9b4edb983f79d1dd921fd997d1a2d57d,0x821f1c0f40d70f49eab97edb997d122d,0xd2a8adb7731f3cb77db673ad97d40dea,0x1f55be959e9fa1dd5a5594b001ff3de3,0x58ed29ea24fea88eda9eaea49804f294,0xed06969ba1dd1b5ad1beb5899ed089eb,0x4b5491a7ad504949a90e7929697ad699,0x9a5d09698b692ddd1d58989a5d09558b,0x55d12d1d6ad6ad5a0e79c91b9edb9696,0xdf4d4925d898915d0b89897a8957d05d,0x19b16b1a7d696915d0969695a6965dae,0xa7db9aede925dd9805ddb490b25d0911,0xed75fb2951f995514f50e29504f10ea5,0x980d9eda5d69ba5ea24f7595ad51f398,0xbea43f55cab969b97add1d3b696ad0b6,0x450c34f555e6f821da1da1dd6f54d592,0x9adeaea8beda9eaea498d6f541f55a1d,0x9aad089eb5bed59ad395ea0b34fbed39,0x569cad69aad06969ba54d1b8ad1beb58,0x9d0daadd0dd0d491acad504949a90e79,0x650cced793961d61d55cedd0d550cbb3,0x31d44f750c31dcad69b9bad59695961d,0x4f50f979795494931d750cced799b31d,0x93b61d61dd961ffa2939294b57bf9494,0xa61f45baa0eb9cab931d21d910d61f43,0xc13dd2b1f9daf5949014121449c9b9a,0xd2daf850cf6ff6fded59e9bb39871f85,0xd97a89f1d2b149049d9f6f8871f61ac3,0xfa9eaea149ea891f2907f6b8910ea81f,0x498989884f0898964f0e29ea74fea864,0xb6b1492b2969691b84f069693dd2b27f,0x1292986d40df8d5b1491a0ba1f049491,0xd6b298dad17a05d94f29296b29c2d7dd,0xeed898988fed87a15d84fdadfad67dea,0xbd17a25d29d9d9a4f29891bfed07a77d,0xd90b0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := decSt W_tab 288 [0x80db7d412,0x15a7e5b7ce66,0x15a7e5b7ce77,0x134427ce56,0x15a7de980ed8,0x15acacc80ec9,0x90f6ec80ef2,0x15a7e5b68ee6,0x15a7e5b68ef7,0x15a7e5b68ed6,0x1344268ed6,0x15a7e5b68f15,0x133fe10ed8,0x1344268ec9,0x80db68ef2,0x133d082309,0x134443a762,0x9a93bf5bb62,0x90f82b5c78e,0x93ab5a5bb62,0x93ab595478e,0x80db5478e,0x93ab5954767,0x93ab5954646,0x90f6bf04eaa,0x3f1f07f04e49,0x90f7e848767,0x90f7e848646,0x4821b8b5c767,0x90f82b5cbe6,0x90f6bf05401,0xe85cc8053e9,0x90f6bef0f2b,0xe85cc7f0ed6,0x90f6bef0ee1,0xe85cc7f0ec9,0xe85ccee6b62,0x3f1f07f04e76,0xce472ce76,0xe85cc8088c7,0xe85cc7f44c6,0xbb7634848762,0xbb7638b5c646,0xbb7621f04e61,0xe85cc80f5e7,0xe85cc804e6e,0x3f1f1eb5c78e,0xce8b5c78e,0x3f1f1a848762,0x381ba5bb62,0x3f1f1eb5c767,0x3f1f1eb5c646,0x3f1f07f04e61,0xe85cc804eaa,0xe8115184e47,0xce4848767,0xe8115184e46,0xce4848646,0xce472ce61,0xe85ccb57762,0x10725acb5c762,0xe85cc7f0fe6,0xe6c2e581001,0xe85ccb57767,0x10725acb5c767,0xe85cc8053e6,0xce8b5cbe6,0xe85cc805401,0xcd1f05401,0xe85cc804e66,0xe6c2e580ee1,0xe85cc7f0ee6,0xe85cc7f0f2b,0xe85cc7f0ee1,0xcd1ef0ee1,0xe85cc804ed3,0xe6c2e582db3,0xe6c2e582df2,0x19e582d4f,0x90474264e58,0xe6c6a264e49,0x90436f1e2d8,0xe6c2cf1e2c9,0x1d22311f709,0xe6c2e58100f,0x904742653f8,0xe6c6a2653e9,0x80db5aee7,0x9105b21c767,0x481cddb54be6,0x481cd3c053f8,0x90f6bf05417,0x90f6bf053f6,0x904385e62d8,0xe6c2e5e62c9,0x90f6bf562f7,0x90f6bf562d6,0x803c562d8,0x90f6bf562c9,0xcd1f562c9,0x904385e7709,0x19e5e7709,0x90f6c0c2767,0xe6c2e77b3e9,0xe6c4dac53e9,0xcd1f0540f,0x904385832d8,0xe6c2e5832c9,0xe6c2e5845e9,0x904385820d8,0x1d22310b309,0x90f6c0c2646,0xe6c4dab0ec9,0xe6c2e580eef,0x90436f0c2d8,0xe6c2cf0c2c9,0xe6c2cf0d5e9,0x90fed808ed6,0x80e287246,0x90436f0b0d8,0xe6c2cf0b0c9,0x90436f0b309,0x19cf0b309,0xe6c869f0ec9,0xcd1ef0eef,0x90457ac4e58,0x1d27cbf2309,0x1f561d82309,0x90f6bf0dae2,0xe6c2e5894a9,0x19e5894a9,0xe6c2e5869e9,0xe6c2ef63e49,0x909042edf67,0x909042ede46,0x90903b04f46,0x904c6bb4e4a,0x73774bb4e49,0x90903afa106,0x9043858a10a,0x90903e947e6,0x904389247ea,0x90903af0fc7,0x736e525c6d6,0x9043725c6ca,0x736e525c6c9,0x9096b9e4be6,0x7abd20f0ed6,0x15a7e051c3e6,0x15dff0334be6,0x17c429e034be6,0x15a641b053f6,0x90903b05435,0x15a641b562d6,0x90903b56315,0x15a7dbc562ca,0x15a641b562c9,0x90903b562f2,0x15a641cc2767,0x909046ce367,0x15a1765820ca,0x904385867aa,0x15a641cc2646,0x909046ce246,0x15a174f0b0ca,0x736e4f0b0f2,0x90436f0f7aa,0x736e4f0f7a9,0x919ad7b9246,0x91934751367,0x91934751246,0x9190c95ce8b,0xa5634f347d4,0x90903af8a86,0x90438588a8a,0x37e51de14767,0x37e51de14646,0x37e4f1c04e8b,0x484817b34767,0x935e1b34be6,0x935e1b5d3ed,0x935dd7053ea,0x90903b0542b,0x39b0a9b053e9,0x935e1b48ecd,0x935dd6f0eca,0x90903af0f0b,0x39b0a9af0ec9,0x909068816eb,0x39b0ac8816a9,0x9043858138b,0x736e6585c69,0x90904ba1762,0x90903af9386,0x482b42934767,0x9190c934be6,0x1940e5b053e9,0x90903af0f96,0x1940e5af0ed6,0x1940e5af0ec9,0x9190ca8cfe6,0x1940fde38ed6,0x9190d9f9762,0x9190c951386,0x9190c968b47,0x31af203b67,0x37e50442ce46,0x31af203a46,0x9190c948fe6,0x9190b280fea,0x90906881014,0x4026741367,0x9190c95d3e6,0x8164417e6,0x81642d3ea,0x80805d414,0x167295d3e9,0x167295ce56,0x9190b280eca,0x90906880ef4,0x1940e8880ec9,0x9190c948ee6,0x9190c948f96,0x9190c948ed6,0x1672948ed6,0x816418eca,0x808048ef4,0x1672948ec9,0x66c884289,0x1672b1a762,0x37e509f24be6,0x9b138834646,0x9b134404e4a,0x9b138834be6,0x9b1344053ea,0x481b51e24be6,0x481b51e4d3ed,0x90903b56347,0x7521e9562d6,0x9091be9e2cd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelNA s15_T 6 s15_d_6_4 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 612 [0xb12b292b29d9891bd07a8bd96b298989,0xb9493bd187dd1f49d1f52dead149d4d6,0x86bfad493bdaed32db1f09db1f32d09d,0xa7de91eb9697bfed05a19d0fd696952d,0x691bd05a6996de1f0b6969b96b0bd15a,0xf29e4d1a4b2bd10ab8b40db4f40debb9,0x10ead4f07fd4f01b4f490ba4f6b149c4,0x902ffb29f1f29a1da1d1b81f29a1d91f,0xf4f6b8902fe4f74f395927ff1f3964f3,0xed0b69b1f6925d10da2da1f2984f805d,0x914d12fea12fa1d04da7daa22dc1fe9a,0x47f21d837f892fd691fd89c0d4981fd4,0x5fdba9ea490b837f47fa1d32f450c888,0xd825f3932fe4f1b5bd15f3925feaea81,0x1b42f02fd4b3fd498989842f015fbb1f,0x35f59db490b52f011491b49496bd6969,0xc52f10dabd0d7bd550cbb398faf62f39,0x2d45f695961d650c7bd493910d57f650,0x55f31d750c7bd495baa67f750cb5daa2,0x954ff949857f18249498bd494984b6bd,0xabd3994f10d9bd29fa1f4fd91efab2d3,0xfedd0dc7dd0dfadb7dead89eed9bddad,0xd5fd88fad7d5fd0bd80dbbdc7dbb2bfa,0x72fbbdf920d39d961d72f61d2bd71dbb,0xd61d10dd7d13961d61dd920d20da4f29,0x8dd52d82ffb9b31dcbdca3bde9d1f0cb,0xd4bd01d65f0fd6965f6969b7d0695a69,0x82fb992fcadbdbbdf9ca59b931ddbd31,0xc4fc991d91df9b4fa931daad7d159ded,0x992fb2da2f3994d249491bf6f1f6f149,0xd77f3dadebd3d1da5dc5dc5d40691114,0xd3905d0b9b05b9bbd9ba0b0b0b80b8ea,0xb08caa7db9aed0b6920d25dd9d0dfa15,0x969ba4b590d6fd0b8bd9d990d54ddb4,0xa2d05d5549d40d39d2b6db9bab9ba6fd,0x695aad6fd15dfbd0cd97d557fdd9fbd1,0x7fd898bd989d5d0958bd9d9898988d5d,0xfd92cd1525d4b55575f891cd0590d21f,0xed8b93cd493cdd1d520b579791797975,0xedd1dbad85fc6dbabadbad1dc6de7d17,0x9d5d096969d6db2f696986b0cd79e7da,0x7d1eb987f691cd069baadd95f6969b96,0x551a4b75f100e5b40d4987fb92cd169a,0x80d0cd3cbfbdcb6fd4b279e7d5494b2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := decSt W_tab 288 [0x90903b56321,0x91f709562ca,0x7521e9562c9,0x752216e6aa9,0x2071625820ca,0x7521eac2646,0x808b6fe46,0xe6c5d68f0ed6,0x7522000b0cd,0x736e4f0b121,0x207160f0b0ca,0x7522000a6a9,0x90903af0f97,0x90904faa362,0x90904770246,0x909e613ce4d,0x737c5e3ce49,0x90903affb06,0x909041d2be6,0x90903af0fc9,0x9043759aaf8,0x9090589aacd,0x736e559aac9,0x9090688104c,0x90903b05436,0x37e4f1c562f8,0x90903b56316,0x37e4f60ae2cd,0x37e357b562c9,0x80805d44c,0x909068868cd,0x736e65868c9,0x90906880f2c,0x37e4f330d70d,0x9090520f8cd,0x736e4f0f8c9,0x808048f2c,0x94ab31816aa,0x77d611816a9,0x932a9857762,0x2156b181349,0x90a3739c762,0x909ae89c646,0x79a335f0ec9,0x808034685,0x905d81f26aa,0x738861f26a9,0x932a94f0fe6,0x1d0901f2349,0x90903af2666,0x90903b56308,0x736ec0f2268,0x56b3427ff49,0x904393447ea,0x36113a580fe9,0x90438efefea,0x9043858266a,0x9090411c367,0x808039e07,0x73753fbd3e9,0x66a11c7e9,0x94ab31e6aaa,0x77d611e6aa9,0x932a9857767,0x2156b1e6749,0x90a38a64be6,0x90a3739c767,0x909ae89cbe6,0x9c46d0053ea,0x967856562ca,0x79a336562c9,0x85c297b67,0x7188cc5e6749,0xaacb4534767,0x8f1891367,0xa014fa34be6,0xa014fa5d3ed,0x9b2d29ae2cd,0xc63fa5b562c9,0xc63fa88e6aa9,0x8087a43ed,0x80434c3ea,0x66a24c3e9,0xaae4e634767,0x90a3a12cbe6,0x481cd8034c25,0x808034c25,0x481cd80ae2cd,0x481cd3c562ca,0x481b39b562c9,0x481cd69e6aaa,0x909068e74cd,0x904385e74ca,0x907722f26aa,0x73a202f26a9,0x90904130be6,0x904a76d62ca,0x932a95053e6,0x1d22a2f2349,0x90903cc2be6,0x73705b162c9,0x909fe45cbe6,0x18c7a80034be6,0x9090c3f570d,0x9043e0f570a,0x736ec0f5709,0x909853f4be6,0x9090c3f30cd,0x9043e0f30ca,0x736ec0f30c9,0x9090c3f26aa,0x80c4f26aa,0x9090c3f26a9,0x6723f26a9,0x9092cf84be6,0x4f5220034be6,0x736ec0f2349,0x904a49462ca,0x932a95562ca,0x82d084be6,0x4f521bc562ca,0x9043e0f2349,0x1a40f2349,0x90957af4be6,0x90903b562e5,0x736ec0f226e,0x737088a62c9,0x795653562c9,0x736ec0f2245,0xbd3d0bb562c9,0x90903b562c9,0x73a2037ff49,0x9077237ff49,0x4d837ff49,0x90925dc53ed,0x73a3caa6aa9,0x75d57de6aa9,0xbd3d0e8e6aa9,0x300f5053e9,0x90457ac53ea,0x1d246aa6749,0x1f561de6749,0x6c20d65e6749,0x909042b1367,0x736e677b405,0x73705ac5405,0x7377075d3e9,0x9076b3926aa,0x73a193926a9,0x932a9504e66,0x1d223392349,0x9076b24e6aa,0x4f5081b04e56,0x932a9504e56,0x4f4bb65820ca,0x1d22324e349,0x736e65820e5,0x56b32bb7f49,0x90925db0ecd,0x75d5670a6a9,0x90903b04eca,0x36113a580ec9,0x9043858a34a,0x90457ab0eca,0x1f56070a349,0x9090411c246,0x90903af69e6,0x909042b1246,0x73753fa8ec9,0x73705ab0f08,0x795654c2646,0x73705ab0ee5,0x736e55722c9,0x73770748ec9,0x905d6db26aa,0x73884db26a9,0x932a94f0ee6,0x1d08edb2349,0x90903b03586,0x90a8143c646,0x850ce7f0ec9,0x90903b037c6,0x73884f1eea9,0x90903b038e6,0x7c8a72f0ec9,0x909cdde0ed6,0x9cfa36f0f47,0x905d6c6e6aa,0x73884c6e6a9,0x4f5081af0ed6,0x932a94f0ed6,0x4f4bb4f0b0ca,0x1d08ec6e349,0x736e4f0b108,0x795652f0ed6,0x736e4f0b0e5,0x73884bb7f49,0x905d6bb7f49,0x33cbb7f49,0x79d68f0a6a9,0xbd3d0d20a6a9,0x90903af0f4a,0x90903af9146,0x300f4f0ec9,0x90436f1334a,0x90437836eca,0x23572f0a349,0x6c20d4f0a349,0x736e4f6f2c9,0x66b04c6c9,0x19da456c9,0x92aa9d816aa,0x5d016f97f49,0x2d11d3197f49,0x66c88db89,0x4d1c45ea9,0x73a19772aa9,0x90904c43762,0x9056ebe4e4a,0x90438593b2a,0x904385869ea,0x6c20f5ac4e4a,0x1d223772749,0x9090411c285,0x736e65855a9,0x73753fad5a9,0x669af55a9,0x12ebf404e49,0x736e6586a05,0x736e658a349]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelNA s15_T 6 s15_d_6_5 := levelStepA_fast (nl := 297) (nx := s15_x_5) (decHints s15_P 300 [0x9690c1c098b69bdd83cd620d0bd5d80d,0x5fd97f9ba9594a9dbcab2f59e985fb96,0xf0592e69ba010d8997f0398990d90d89,0xa3c7d69b9b9aa34b9b9aa59300fb6997,0xdb5f49910d4b556b29345292972f1a2,0xf3989a7fd0d37b782d89f7d72df3dd91,0x931f297b7fb7f89290bf0a7f4a89890b,0xd130e00d2929da2931bf589891bf0558,0xd2a2a55d9c7f8a230e8ad98a10dc7f00,0xf84bb5f8d7f399eb7babdd910d2a4310,0xfdc5f6b898a00dc7db7dfab9d71d3bb5,0xc7d694ac7d0bfc7dd0dc5f820d0b00d5,0xd9eb8972f47dc5fb9d92a8ac2fc2f80d,0x1da9a9d9d972fc2f24a0edb7fd9c5f9b,0xb0b6969e912d92d01d33df2d0a0ae6d9,0xb980bc5febb97b69dbd0b01dbaba65f5,0x31b1e2ab9dbd31db9dbdc2f269dbddbd,0xb06b11a41dd2f2a3b23ec1c2ab91b2a4,0xd2209091d2f72d1a205b40d1a2bf72d4,0x49ec1cb2d09222b9aab5f43aab9aa291,0x4db]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2)) ++ (s15_d_6_3 ++ (s15_d_6_4 ++ s15_d_6_5)))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append (LevelNA_append s15_l_6_0 (LevelNA_append s15_l_6_1 s15_l_6_2)) (LevelNA_append s15_l_6_3 (LevelNA_append s15_l_6_4 s15_l_6_5)))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 1430 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 288 [0x90a88624762,0x909abb0c767,0xa2ae126e04e49,0x7f3e6e04e49,0x140c96db04e4b,0x90903b04e54,0x808034774,0x140cb0c034767,0x90903ea8653,0xa24bf6329fd6a,0x90903c71653,0xa24bf6317016a,0x90903b0628b,0x90903c72073,0xa964829b05873,0xa315e39b05873,0x90f6bf05873,0x185cdc03b05873,0x15a641b05873,0x7521e905873,0x3ee194c3b05873,0x90903b0617b,0x9090693816d,0xa2a242663816a,0x9043863816a,0x736e6638169,0x90903b077f3,0x185ce27035ce53,0xa3174a6904e53,0x1ea8dbb04e53,0xa315e39b06167,0x103f18e6581d69,0x90f6bf077f3,0x15a7e5b7ce53,0xa31730c804e53,0xe85cc804e53,0x90f6bf06167,0x90438581d78,0xa31596e581d69,0xe6c2e581d69,0x185cdc03b08213,0x90903b08213,0xa2a9912104e53,0x185cdc03b06167,0x185cd738581d6a,0x185b09e6581d69,0xa2a2426581d92,0x9f14b034762,0xa3c2e25b04e53,0x9190c95ce53,0xa2a3f61681d6d,0xa435ea2581d6a,0x90903b0b033,0x3ee194c3b06167,0x3ee194c6881d6d,0x3edfc2a6581d69,0x909069d93ed,0xa2a24266d93ea,0x904386d93ea,0x736e66d93e9,0xa2a2759211aaa,0x9076b211aaa,0xa2a2759211aa9,0x73a19211aa9,0xa2a5297504e53,0x593c6403b04e53,0x81dc323211749,0xa58fe7a581d6a,0x932a9504e53,0x593c5f38581d6a,0xa24bf63211749,0x1d223211749,0x90903b04ec1,0xa2a2426581d85,0x736e6589929,0x736e6a7d969,0x81dc323211645,0x90903c0c389,0xa2a47610a1362,0x185cdc2313c362,0xa2ad5f080c362,0xa2a743ab0c362,0xaa53ce03c0c362,0xa2a2438dbce8c,0xa4c614edbce4a,0x845650edbce49,0x90903c0c3a3,0x931101f0f62,0x90903ea8762,0xa5735f3da1362,0xa8d458fc0c362,0xa5736090bce4d,0x3ad1ca38dbce49,0xa315e39c0df82,0x90f6c00df82,0x185cdc03c0df82,0x3ee194c3c0df82,0x909192b724d,0xa2a2438fb724a,0x9044afb724a,0x736f8fb7249,0x1e71d0c3c0c374,0x90903c0c374,0x1e71d0c3da1362,0x1b0e37da1362,0x1e71d0c3c71762,0x90903c71762,0x1e71d72c00c362,0x186ee137c0c362,0x1e7019dea0c362,0xa2a9443f0c362,0x1e71d0d90bce4d,0x1e71cc0adbce4a,0x1e6ffeb8dbce49,0xa2a2438dbce8e,0x909048f0e46,0xa2a2440241362,0xc1282bfda1362,0xa315e39da1362,0x90f6c1a1362,0x15a641da1362,0x7521eba1362,0x3ee194c3da1362,0x90903da1246,0x90903b04ed6,0x9093585ce4d,0xa2a245555ce4a,0x9046755ce4a,0x7371555ce49,0x90904288b62,0x185ce270464362,0xa3174a6a0c362,0xa41961bc0c362,0x1ea8dbc0c362,0xa315e39c0c246,0x103f18f8dbce49,0x90f6c010ec2,0x90f6c688b62,0x15a7e5c84362,0xa31730c90c362,0xe85cc90c362,0x90f6c00c246,0x9044adbce58,0xa315980dbce49,0xe6c40dbce49,0x185cdc03c14a62,0x90904510b62,0xa2a991220c362,0x185cdc03c0c246,0x185cd74adbce4a,0x185b09f8dbce49,0xa2a2438dbce72,0xa5c9de9c0c362,0xa3c2e25c0c362,0xa3c2e3df54362,0x9190ca64362,0x3ee1ab30a0c362,0xa2a3f5ea0c246,0xa2a3f73ebce4d,0xa2a2438dbcea1,0xa435eb4dbce4a,0x83c6274dbce49,0x909046e2762,0x3ee194c3c0c246,0x3ee194d90bce4d,0x3edfc2b8dbce49,0x90903c0c256,0x909190a8ecd,0xa2a2438da8eca,0x9044ada8eca,0xa2a2438da8ec9,0x736f8da8ec9,0xa2a3c2d4816aa,0x91c3f4816aa,0xa2a3c2d4816a9,0x74eed4816a9,0xa2a24393e8762,0xa2a529760c362,0x593c6403c0c362,0x81dd7f7481349,0xa24d4a6584e4a,0xa58fe8cdbce4a,0x932a960c362,0x593c5f4adbce4a,0xa24d437481349,0x1e6f7481349,0xa2a2438f7a762,0x90903c0dc22,0xa2a82a540c362,0xa2a2438dbce65,0x81dd8169c4e49,0x736f8f7a649,0x88811e8dbce49,0x81dd7f7481245,0xd4e4ad38dbce49,0x909591bc774,0x1b0ebef14762,0x90a13a14762,0x1e722c11404e4a,0x909e77dc646,0xa2af4e6e14762,0x909bcc6c762,0x9098af14646,0x90903b04eda,0x99c61704e4a,0x7cf0f704e49,0x964513f0eca,0xa2a843f3f0ec9,0x796ff3f0ec9,0xa90db68581349,0x6dee28581349,0xa2a843f5c2762,0x889df47ac4e49,0xa2a2467d72546,0xa2a2467d84e4b,0x90903eaa382,0xa2a2468acef62,0x9090484ef62,0x90f6c2a8762,0x37e4f1fa8762,0x90903ea8767,0x90903ea8646,0x90903b04ec4,0x90948084e4d,0x90479d84e4a,0x73727d84e49,0xa2aa5e2906b82,0x90a150dc762,0x90977024767,0xa2aa5e2904e46,0x90977024646,0x7b8a2904e49,0x9090454d762,0x8087f4f62,0x90903b0af07,0xa2a2426586b06,0x90903af6b06,0xb607c3b04e4b,0xb609859bc762,0xb60962034767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 2702 [0xe9290666a3b1e0eb02bc98c91929c999,0x9293bb892939298929293733734b04b0,0x93d10a0a1559b493d40b2b04295cd892,0x99241474321ab1a1a93d0a5cd198293d,0x13399241443231336b763b0cb3742133,0x3a3d99421e4111442313442211e0d342,0x1939558929d910d37333733442211e0d,0x6090953929393339297b730955d910d3,0x3d2259503d2963d33529299933799339,0x299999421e0d999924144472211e0d30,0x7529b3d25c3d2974d999952929e0db3d,0x4d29a6d2929a6d2b12b11295884d991,0x34d0e2944292904d4873d29a6d292988,0x258d3d2934d29292b1b84d2934d34d29,0xd545d59d5535dc4d524d59d5759d5552,0x5dfd29e3d7b7529297b57b72e9929406,0x8d4d69d2929745d69d69d2b12b110e29,0x3d7d3d83d83dc3d283d2283d83b06d28,0x7a4d20f544548d5575543bd4d83ddfd8,0x292959999959eb6fb066992be4d20f55,0x5d1efd095584d510a905592959999955,0x59960c591e559595bb3953b800a936d3,0x95929629066295f958258d5393392975,0x32d49032d68d592959292959597cd592,0xd36d13f32d03f804d297cd32d8b06b11,0x93b36d94d2b15923f29888cd32d44d32,0x60c59ffd5988d5933fbb3965996f590a,0x6b44d10d29390e29c1dc1d1e29599cd9,0x3942d590a9598fd0e5968acd29fa2929,0xb29c1d6b1bcd8fd59acd59298cd73dbb,0xb2df962d93d1ccd93d10f6b178da4d12,0x3f294404bcd93d62d00f62d2968d62d,0x5d999929c5dc5d7c5d994996a0994499,0x592044d3b3d98975b4d46aeb0556d29c,0x9946d13d407491978d545db4956dd3d0,0x3b558dcda0d5db659b3b0c9efd097557,0x55d1d52154b05a909529bb24d9910eb0,0x945d1dcd02958a8dd1d1e536dd1dc4d5,0x999529597599946eb6699a8d06d298d0,0x545f9295b29a9ecd29393cb755929599,0x38c8d00d2929710d2990d29da4e2993d,0x98a898ab0d8a398ab0dd8d8939398a3b,0xd2a55700f61d55cd5e51bc8d8acb597d,0xdf2df3d40df2da900a98fda900a90b66,0x6b1e4d149da6b1fcdf2dc8df2d5929d4,0x3d66d33d52933d72d41d1a93d193de8d,0x2b682259916d0919465960909eb0fcd3,0x2d28d4b1bf7d292dbba90092da9bba90,0x1dd26d09592090dd294b92dd8d92d4b9,0x2d1a91d0dd2f9855d238d212db0d2dd2,0x3b63b0fb47799fcd12d76d12d55912d8,0x97baf8b792dd490a58bfb4949797958b,0x579fb0b579279140a453dd790a548d4f,0xdd3aa6f43be8d2a55710f555455d490a,0x8f8d010585dddb33e94dde9e95037f93,0x6d109d4b191716b7bba9190bf8dc94dd,0x6a973a116dd0a9a95dd19d8ab07781d8,0x323905b3320206b768dd3996d330e395,0x28b3b626523b0393320426b70cb30976,0x10e50d295198228dda90096d1943f797,0x9f60c8f60c54d829df60cfa50dfa854d,0x230d30dc6d30d839d00d60d5b19160d2,0x49d2a5519b6d5554551b39d8a30d8a19,0x1958879d33888add45323174e0de0d0b,0xe0d488853f33edd86da9d2ea6b7e0d43,0x6f33e6d81d81d6b763b0cb374e0d4333,0x30f81d119bddf6d181d5badd875d81db,0x89d181d4b79dedd7094be6d2cdd19f6d,0x969db319331930ed745748b99d422b4b,0x63b63b07fb496b335b90ebb37b969b96,0x96490049c9a9d81d139391a6dfb4940f,0x8d875434d49d9d494917dc1d4907d494,0x7254963f494950f02d49840f494b798f,0xfb4979f9d549e9dfb49679767a9bbe6d,0x72b0b17d596969db319331933490960f,0xfb494953f5573b63b0c986b7488883f3,0x81d1da60d169d4949ab079caf4983f57,0xf609b3f2b64995d4970fda749a90fdd,0xd763f0a9b9d75d23939283d81ed2b66,0x826b185d45450ad797797972b80b93fb,0xb709c9394b19cb765980f4979a3f573b,0x3f39370c39d3f39392ed3939479c9c9c,0x977951927d49fb0923d1ad40f2eda90e,0x93990f0eeb3b8003b5bb39391ad23d17,0x20a1bc6f3d3f596983ed39470c39c6f3,0xf39570c3950d39392ad8050d8f9e3f8,0xc39c0f0e394ed1490c9393963939659b,0x4ede0ff6d54d2adc2d32dc2dd0f39370,0x884adc2d37dc2d27d3ad06b107d498b0,0x490a93901fbb39ab27d14939499dd50d,0x950de9293911f470c39f4d3957d63939,0xffafa394b37dfa17d59c0fd5fe985ed2,0x9d9d0a929dbb39399fd3939639867dd5,0x149b6d51d391887d9fd3967d39394ad3,0xf9d0fafd1b0f62db2d7edafd6b1ab47d,0xd81d6b74c5de0f487dafdb2d77db2d39,0xb4904f494931f02d492b763b0c930f7d,0x3fa930d37d331f50f5a814f23d497bb1,0xa0df0f6b17424f47d46b10a45ad004f6,0x923d09393927d497490a91973f7099ed,0xd1e9d7923d049a909c9d56ad23dd1d57,0xd36957ad098805d23da5d23d90f7ad27,0x5d60ffb097951d7aed49da051da5df9,0x7d0efb097670c9394b6b765925d3a245,0x951f060d34fd5f3a7db98d6f3951f39a,0x9d5f58bed33557b6ed4e3afd4d6f20aa,0xd51d1900d70f8b69bed2960de929d5fe,0x8a30d598abad695959bb35989ad00d00,0x53b9191b9ad8a8a4b198a93f6901d8ad,0x2a0a1977d2ab93bca50a0a52a852aa3f,0xd39df2df3da900a99fda900a90baad2a,0x14949d6b18cedf3d9adf3d3951d40d95,0x72d0a51d41d1a33d72dafd1afd6b161f,0xb3f0919396097a9a9097659ced72daad,0x9fd1bf7dbba9a92b62b6596822f97daf,0x7dbadf7d9fd21edbba90a9a99fd8b19d,0x80fd6d392ded0954fc3f30d671f89fdf,0x82d0a391a91d12d82d71f2f982d281f2,0x97d4519540b4559b797456bced82dcad,0xf40ad0970991f797153b44f6cd19555b,0x3b61f8b55521f40b45564f50b459b417,0x21d413211334b7922464f3a427f79145,0xb41411884f133020116b714174f31329,0x80b74f1b1f2b133ea6b7609110cb37f,0x4c1f4331b90ebb37ba8b0e69db2e3193,0x1e31938894f9b33ea6b7609ea7b0cb37,0x792bfb488eadf1d3769596969f1d69db,0x90bd29ead29779292984f2973b63b04b,0xbd0fadb0d7000a1fdadbb397b202b807,0x1bd791fed5782114eed7914071079780,0xb92bd69698a0369fad69cb598a695969,0x3bca2a132ab9caca2a0a2a2ab92afed3,0x82d101a12d1a91d2f91a1a221bd022bd,0x99393b9933090979a4f4797291a1a2bd,0x96b79923032283bd332d1f435b31934,0x3960b224979e1f5249198b83b0079c92,0x22639b4f00394bd39000149800c9d1f0,0xe3953739293337322d4f39c4f3902220,0xf19369e91935095b3302f39f1f393090,0x796b705b09cb76888f4f3090b4bdb9e1,0x290ab0eaf392bf4ffb0939393bd39394,0x947f01b1bf1f09d4f149000fd051d5b,0x55224220391fdfb0922002396fb0e2b6,0x9991a90eb0280b2b02f09b4f221a120a,0xf296a0c9c96a3b2e03b009c9205f192c,0x9b3929789292939393297b799204b022,0x8b699b09192932f3929295bd09393929,0x6922f5a59bb30e69ba383bf691915fe9,0x241d1a0a41d15522423fd0e695bd098b,0x3b0c92097999921a1a0b32f09111a21a,0xb0022093b0023d9923b08825f201929b,0x93b008842f996a093b0000909222093,0x9b5dab09529d942f29999925f3999922,0x6969e96bd3b69b91b35f8b799b095892,0x97b7414cb7fbb96969b5d4bfbb96945f,0x7992239e4f7bd3933900db63942162f9,0x3953910d57f09cb7393929393933b7b]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 288 [0xccca8e43b04e46,0xb60962034646,0xa2a243ffa4e5a,0xa57312858147a,0xa2a2424f70946,0x9310f404e8f,0x9310f406947,0x9310f3f2546,0x9311218254d,0x3443e8582549,0x90904a20b62,0xa31596e78f25a,0xa2a277e10a54d,0x90f6bf06947,0xa31596e582546,0x90f6bef2546,0xe6c2e582549,0x37e4f1c06947,0x3ee18ff8582546,0x37e4f1bf2546,0x37e4f498254d,0x90903b0a4e7,0xa2a24265860e6,0x90903af60e6,0x90903cd6fe6,0x90906a66fed,0x90438766fea,0x736e6766fe9,0xa2a275929eecd,0xa24bf6329eeca,0x81dc32329eec9,0x90903af0fd4,0x9043709eef8,0xa2a242509eed6,0x9090539eecd,0x9043709eeca,0x736e509eec9,0x73a1929f6a9,0x96c57d34774,0x1b6b23934762,0xa3af9e34762,0x1e723417d5ce4d,0xadb1f41934762,0x9a602134762,0x965ef934646,0x965ef95ce4d,0x90903b04e9b,0x6fc045b04e49,0xb83201934762,0x6355934646,0x635595ce4d,0x6fc045b04e9b,0x669b04e9b,0x96c57d48ecd,0xa99e2cdaf0ec9,0x76f58daf0ec9,0x80805ceb1,0xa99e2d08816a9,0x76f5908816a9,0xa99e2cdcc2762,0x85d43f85ac4e49,0x669b04f05,0x90a1d9b4e4b,0xabe4ec04e4b,0x90903c716c6,0xa24bf631782ca,0xa2a65d0271762,0xa2a243ffa4e98,0xa964829c71762,0xa2a243ffa628b,0x573567c3c7176b,0x1e6ffebffa4e4b,0xa2b360c304e4b,0x1b0e37b04e4b,0xa315987fa4e4b,0x185b09fffa4e4b,0x83c627bfa4e4b,0xa2a243ffa4e5b,0xa2a243ffa5867,0xa2a243ff91466,0xa2a242658149a,0xa2a442f98146d,0xa24dc3998146a,0x81ddff9981469,0xa2a243ffa4e54,0x90903c71774,0xa2a243ffa4e4b,0xa2a4760f71762,0xa5735f3c71762,0x90903c73382,0xa2b360c471762,0xa2a2440f3a362,0xb8d290bc71762,0xa315e39c71762,0x90f6c071762,0x185cdc03c71762,0x15a641c71762,0xa2a3f5ea71762,0x7521ea71762,0x3ee194c3c71762,0x90903c71767,0x90903c71646,0xa2a243ffa4e7a,0x90903b04e7a,0x909202a4e4d,0xa2a243ffa4e4a,0x90451fa4e4a,0xa2a243ffa4e49,0x736fffa4e49,0xa2a479b40ce4b,0x1e704050104e4b,0xa315e7410ce4b,0x90fa650ce4b,0xa2a65d00f1466,0xa6e9e5258146a,0x1b0e720e4762,0x80de92b62,0x9093e0e4767,0xa2a65d0104e46,0x9093e0e4646,0x77890104e49,0xa2a24df724e4b,0x9098f394e4b,0x9691f704e98,0xa2a2424f74f06,0x1edc22a9b04e4b,0x737156904e4b,0xa964829b04e5b,0xa964829b05867,0xa964829af1466,0xa96482c88146d,0x81c646e6581469,0x4d84ce03477b,0x4d84ce035066,0x90903b04ee3,0xa2a4760e05889,0x90903b05889,0x1e7021e0e04e4b,0x185cdc23034e4b,0x15a661034e4b,0x976551b04e4b,0xa2a4760e04e5b,0xa2a4760e05867,0xa2a4760df1466,0xa2a24265814ac,0xa4c613c58146a,0x84564fc581469,0xa2a250031ce4b,0x9090471f362,0xa2ae2c0f04e4b,0x11af1b3b04e4b,0xa31596e9da64b,0xa2a24269da65b,0xa2a27a75b146d,0x90903b04eed,0x90903b058a3,0x1e9d1073b04e4b,0x6a584fb04e4b,0xa5735f3b04e5b,0xa5735f3b05867,0xa5735f3af1466,0xa5735f688146d,0x3ad1ca26581469,0x9094dba4e4b,0x99793404e4b,0xa24bf8810946a,0x1e71d0c3b04e5b,0x1e71d0c3b05867,0x1e71d0c3af1466,0x1e6ffea6581e8b,0x1b0e37b0628b,0x1e7738b9b04e4b,0x1b149ff04e4b,0x7a703e04e4b,0x1e6ffea658147b,0x1b0e37b04e5b,0x1b0e37b05867,0x1b0e37af1466,0x1b0e3a88146d,0x1b096c58146a,0x736e65814ae,0x90903b04e76,0x15acae35ce4b,0xe8766904e4b,0x1ea8dbb04e4b,0xa315e39b04e5b,0xa315e39b05867,0xa315e39af1466,0x103f18e6581469,0x90f6bf04e76,0xa31596eae1a4b,0x15a7e5b7ce4b,0x134427ce4b,0xe85cc804e4b,0x90f6bf04e5b,0x90f6bf05867,0xa31596e581466,0x90f6bef1466,0x90438581478,0xe6c2e581469,0x185cdc03b05867,0x185cdc03af1466,0x7abd2104e4b,0x15a641b04e5b,0x15a641b05867,0x185b09e6581466,0x15a641af1466,0x15a17658146a,0x736e6581492,0xa5c9de9b04e4b,0x9190c95ce4b,0xa2a3f5e8f1466,0xd2dcfbe2476b,0x40e6da1e904e4b,0x39b0a9b04e4b,0x1940e5b04e4b,0x1940fde4ce4b,0x167295ce4b,0x7521e904e5b,0x7521e905867,0x83c6262581466,0x7521e8f1466,0x7522168146d,0x736e65814c1,0x20716258146a,0x3ee194c3b04e5b,0x3ee194c3b05867,0x3ee194c3af1466,0xa2a2424f70a66,0xa24bf63170a6a,0x90903b06aa8,0xa2a2426582776,0x9090470af62,0xa2a2426582777,0x90903b06a67,0xa2a2426582666,0x90903af2666,0x9090688266d,0xa2a242658266a,0x9043858266a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 2982 [0x969e9aa39a62f1967fb9b9197bd19509,0x62f9a8b639662fbfb0eb9aa57f095936,0x3763239055f39620fb5b30909db6099a,0x69abb37bdeb5b3198bd394fd33961e39,0xda90b4fd06a9a9e4f000abd9a9bd355f,0xcb30919376f980b8bd26f9f941d222b7,0x980d1ffb0922bbd39332fb0921919370,0x39398939390e2939297629a90fdbbd0a,0xf0b69694bde982ffb09cbd3929d7d296,0x3e2192f6969d7d8b60ebb3fb6969e965,0x39539cb7639f91a1bcbd26f9f91a1b4f,0x3b9ba6fdb99ac4f77f093958a2f3960e,0xebd06a9a90d4f1e09ab92ba2fb96699a,0x939293b99cb799992999399998b40d1b,0x696919f4f55f699b091939539297fd70,0x969697fd3fbb969698a69b936969e959,0x98887fd373b7b2b8b5bd80d593591e3b,0x90cd2907ab4fd10d29f1f295b295b1e2,0x396739893989398a6390e897cb762cd8,0xb0d981cd5274bfb32f502f5e5d989d5d,0xd2fd0a20a21fdbbfb098b69bd12fbb0b,0x3319319b969bb30969b969b96969e9ab,0xd199a75f69b9bb34b0969b9bb319b9bb,0xcd9b03fbd6900dfb69690b69690b696b,0x5d8b63b90e69590ebb3593699a3cd690,0x1b1cd3b2392fb92a3fdb9b90a2eb969d,0x2cd1a20b7d1a72d47f1a1a11adb6b1b9,0x4232b2f385f4e7d232231312b3381a0b,0x42287f295f336246aa9eaf0d6b7e7d23,0xc1c2a5f336b773260920c9f0d3373742,0xc9f0d33374b5f437332a90b8b2f97f20,0x319380bff0da7f336b773f0d609130c0,0x7f9a1bf37599a59a0dbad70c69e99a3e,0xea9095f49a7fe9da4901a9a9ab0a98c,0x7957973b63b04b796b744949a91bfda7,0xaa96b37279f949c7f57f9fb49fb4987f,0xc3379249d7f57246b149b7f792472626,0xdc5f3362f0d6aa9130cf0d337e7d9c1,0x9d2fba3373599aba0b9acbbabe38c2ff,0x5f49a9a9da49a9a9dada6ea98ec1c9a5,0x96b3720d1c49a9a9d2f00ddada70ea9c,0xf949ec1c5f9fb49fb49c2f7953b626aa,0x9f941d3bf953a53a579f9fb49792a795,0x9baf9f90d1c49fc1c2a3a5779f9f93bf,0xa00d03ba5b1bf8b698be98be91d1c8b6,0x2a0a2a2a3d1c2ab92ad7fca3b94bfbab,0xdada6e0831d4bf2a233bca3bca31db9,0xc001d1c00ddada700097f00d00dada00,0xd1c41d1a41d6b141d11494d1c9b184d1,0x76d1c41d41d4bf72d2041d33d1a72d15,0x741112211222113a3a5e41797d1c4791,0x7929291e36a009931922113d1c2a3a3a,0xb7929291e36996aa938b798d1c29339b,0x79ad1c299d1c33291999337970d29339,0x2b3d22cd1c81dbd1c103131290b8d1c2,0x5f2417432119444e0d554999936b6323,0x535bf4142981d5bf1129bd1c2942133e,0xc77193e0d7999337e5f9981999fd1c32,0x3993457977922c3dad1c11292974d9d1,0x38885e1ce0d8881e1c45a1d26bf15399,0x909be1c2e0dae1c0c9c99e1c1e0d4499,0xbf79ee1c49de1c334919331953ce1c60,0xc65b31381d0f1c1f1ca1d0f1c281ddb6,0xc9496f1c3911e1c1a6d29883f1c62f1,0xcb348ef1c81d888888f1c81d14967f1c,0xd49ae1ccb42e1c434d2981d8f1c43449,0x38b48402c81d8885b4b3f1c81d491b81,0xf1c88702c6f0d7b23e1c259d5602c46b,0x398989293337336b635b3488888a02c4,0xde0d37999333888012c337b4bbf1c37,0x3888412c337b4bcf1c193596969e919e,0x1ce3d63d6b763b0c999812c7845e1c99,0x9d2981d81dab0883b2b012c37b4bebde,0xb2b2b112c3d02c149a904951d16e1c16,0x283d03d8f12c2b6f02c6092e12c2b681,0xb2b2b212c3402c2b0d0a9ee1c3927e1c,0x8e1c420f589bf9b49b4799b478b793b0,0x1d399992b0b2b2b312c3ff1c821a10a4,0xf12929029bd1c29fb4b22996a04abf1b,0xbff1d49622c29bbf292949b1d12929ab,0xaea18dbf321cbfea17bea1412e5df1db,0x29000ab2e0cbf1491e01291e0c2d2b1e,0x2c8929dbf3b3897b799ebf11e088a22c,0x49192b1fbf892929e22c07a7392929a2,0x3f1df1d132c19032cf1d0b922c693b69,0x490cf0e69e22c05a35969f1dc22c69bb,0xbdb6b11bfbf082ebf1a1db491a141141,0x996a6aab3b099cd1c9949999332c399b,0x296a6a2332c2229432c99992220b222,0xc79563632c18432c270d291cf992094b,0x2b670dfb49932c5fb4949832cfb49732,0x92b29a32c3932cf1d1cf75299b797929,0xaa35bb2b49c32c70b5b32c5797791244,0xeb66ab0919193bc9c9193b9b9aac32c7,0xc0dc0d00079e7f29e9999b79790e29e9,0xf999953cf50e292cf00999e1c47b7440,0xeb5b79ae1c37959b42cf4bea55cf294c,0x134d0ec0d886cfc0d49c0d493cfc0d29,0xcf89cb8971b6cffb08fb421889cf2174,0x7f0acfc0d0797bb01b2b4cf690b691b7,0x63b0cb336b743451a0b1a792c0d5cf0e,0x733b0194120fb0228a42c3322942c6b7,0xc0c42c819210942c8b42133c42c24143,0x99b7929f7f1919ab3b003b5b09191b42,0x9f42c699a9be1c47b76467970d29bcf9,0xa9ce1c80b0bf7f570d29ccf999955292,0x52c579792352cfb494908f79757676cb,0xbcf5953b99cb779eb6552c097970d494,0xb3195f979f94ecf2b295b29a92bccf59,0xaa938b79752c493379fb49491e36a006,0x1cb0d5927970d493379fb49491e36796,0xd8852c2413213e0d7974993752cb0dee,0x6d0dfcbf1abfe9b52c4cd18f2ab421e0,0xdcf08f759d632c31162c1888d52c111a,0x3d32a2ea194d934224cd88262c4cdc0d,0x3737343888838f4262c9cf1df3a852ce,0x2c6b3319885df338f43dff5f28fd9dbf,0x9111887df3662c44df06f2df3e0db992,0x3dea5922211b1b1b762c44cd1169deae,0xf210a419b47743420b1b1b862c42228,0x9c9ab0e093bc9172c19211b1b962c412,0xd2958f999b797948f790e2918f993bc,0xc0d229c0d284d48fc0d79c0d23f1c797,0x64949a94f1c2c0d288868f2c0d122c0d,0x49498ddf49e2f4949cdf493935d49496,0xc72c79757673b64b000cba95f1c7970d,0x6094b7970d49d72c57979268ffb494b2,0x96952b78f3b99392989fb49572c6e72c,0xc9f72c8f979827b410b2bbdf5958f596,0xd29fdf2929494988f2b290df29290029,0x4d0498f1c49382c106f1c282c294970,0xf299f1c5bf2b1188482c496b16b16b11,0xb149c0d382c129c0d29c2d14d29c0d88,0x59c82c1b82cc0d8898f29782c2b1e2f6,0xd82c493994d649496649490049a9af1c,0xc92929e912970d49498e82c49e2f4949,0x149782c2b291df2b292939296092c0c9,0xe29bf1c2b129c1d12949292c29192c2b,0xc29392c2b14b2b482c2928f3929a22c0,0xa8f2dfa6db22ccf1ce949c1de9298492,0xb8bfa59fdfc22c69bbfe9792ca6de9bb,0x270d70d68892cf1d0b192c13b3b582c1,0xc0d162c42d3973d00622ca9ef1c5970d,0x1149391391a92ce5d2b0b292c13b682c,0xc12b592c6b1a4df949ebf16b1ff1c6b1,0x49491b49002cf1d582c5a29482c54a92,0x22498b92c4b24968f249c0dc0d749b4d,0x782c572c291b6cf0e292b2979c92940b,0x29102c72902d42949e92c29d92c29449,0xa2c29f92c294b92c98f78f291b7cf29,0xb34d2a2ca8f1b8cf34d202c6b102d298,0xd92c4c92cb8fbdff1d3f1de9f1d3a2c0,0xc0d2e5dd3da9e5d402c22284a2cf1d0b,0x13d11502c4144974942c0d2b0be92c42,0x47999399f0d212b1a2c494c82c21c0d1,0x792791224b2791250796aa9809602c9b,0x7a2cfb4b257976a2c39a36924b26a2c5,0xdf279a2c59d3732c8a2c5f0df0d52249,0xd524d1e49a979702c88888aa2c2c0dc,0xd4980b2c494b2e2fc0d4b2c0dc0d497c,0x498a2c22525cba9796a6a792802c49c0,0xc79832cc0d2902cfd1cfb4b222b2c5fb,0xd2c0d49c0d2c0d5c0d223dc4d5493b2,0xb4799b2c498b2c2885b2c54b2c79e2fc,0xb2c52494b2cfb49aa2c795563b6cba99,0xbba2c3957575a02c57d2d45bb2cfb49a,0x3b02c2d2d79eb2c58cb2c52ddf5b2c53,0x359932c39a322d0c2c59d7b8bca2c59d,0x2c0e49a9883b0bab2c2edf3b88b7a2c,0x92bdb2c4b2da2c49da45d1b49a91b49d,0x2c2c57920b527979e02c41e272724cd4,0xc0dea2c23906d6670da9f02c42226249,0x1d1b295294c2c624cd3b1bbb2c28b2c2,0x5c2c49b792929d9799b790e993923b9f,0x9b7929293eb63b0c93e99e5f9bbb6b29,0x992999399993a799b79797c2c2936c2c,0x9b6f5e8f298c2c7995292938f799cb89,0xcac2ce3d19412c662ce3d6c2c8b793a1,0xab2cab192cc32c2a32a596969e9b95c2,0x292b29a9029e910e29ab0881b8c2c399,0x9fc2c2b6491bbc2c2b19949762c2b29,0xfd3982d0a97c2c592d980d2c2b6bb2c6,0x2b0b1be8f299e92c862cd982dd]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 288 [0x736e6582669,0x90903ba73e6,0x909069373ed,0xa2a24266373ea,0x904386373ea,0x736e66373e9,0x90903b04e8d,0x736e6581476,0xa2a275916f2cd,0xa24bf6316f2ca,0x81dc32316f2c9,0xa2a2424f6f30d,0x90903af0f0d,0xa2a2424f6f2f8,0xa2a2424f6f2d6,0x736e4f6f2d6,0x9090526f2cd,0xa2a2424f6f2ca,0x90436f6f2ca,0xa2a2424f6f2c9,0x736e4f6f2c9,0xa2a275916faaa,0x9076b16faaa,0x73a1916faa9,0x4f5081b04e4b,0x932a9504e4b,0x4f4bb658146a,0x1d22316f749,0x73705ac4e4b,0x79565304e4b,0x736e6581485,0x5733b9280ec762,0x4d8376dec762,0x90a21de4762,0x573567c3b04e8c,0x57358632e04e4a,0x9320e1b4762,0xa47ca634762,0x57358fd385ce4d,0x4d9806c34762,0x9ffb5934762,0x57356e30334646,0x4d89aeb5c762,0x9104b784762,0x4d84d3b54646,0x4d84c9c04e58,0xac321334762,0x90a028b4646,0x4d84ce048ecd,0x4d84c9bf0eca,0x4d832faf0ec9,0x4d84cc9816aa,0xa2a4760e07a27,0x84564fc583629,0x1e71d0c3b04e69,0x15a7e005ce69,0x90903b04ee5,0x90903b07a27,0x90903af3626,0x9043858362a,0x736e6583629,0xa2a4760e04e54,0x9092300c774,0x15b7e4bf1f62,0x1b0e7edec762,0x1e71d0e300c767,0x1e71d0c3b04e8c,0x1e71ef32e04e4a,0x90923034e70,0x15a7e0428f62,0x185cdc23034e47,0x15a7e01f1f67,0x15a7e01f1e46,0x15a661034e49,0xa2ad5f0704e47,0x909a1b94767,0x909a1b94646,0xa2a47a80ec767,0x845b510a04e49,0x9094df70f62,0xac4fe2ec762,0x9094adec767,0x9094adec646,0x90903b04ee6,0x9544ca04e4a,0x786faa04e49,0x90903b04eb3,0x8080347d3,0xaa53ce03b04e47,0x9766f0034767,0x9766f0034646,0xa2a242658102c,0xa4c613c580fea,0x84564fc580fe9,0x909234f3f67,0x90a93c64767,0x5120732300c767,0x9092300cbe6,0x90903b0542c,0x92772e053ea,0xa2a4760e053e9,0x75a20e053e9,0x92772df0eca,0xa2a4760df0ec9,0x75a20df0ec9,0xa2a2426585d89,0x736e6585d89,0x823357b62,0xa4c613c581349,0x2973fc581349,0xa2a4760fc2762,0x84564fca7c649,0x845651bac4e49,0x87c0e304e49,0x90903b04f5b,0x90a969f4762,0x909ad1d4767,0x7f580f04e49,0x90903b04f5d,0x11af352034767,0x90f6bf08c27,0xe6c2e9da649,0x90906cdabed,0x904389dabea,0x736e69dabe9,0x73a675b16a9,0x1e71d0c3b04e83,0x90903b04f0d,0x90903b09767,0x90903af5366,0x9090688536d,0x736e6585369,0xa5735f3b04e54,0x93113834774,0x93172e8c762,0x1b6655634762,0x935e1b34762,0x1e71f8d3834767,0x1e71f8d385ce4d,0xa5cf607634762,0x96fda469362,0x863271362,0x96121634767,0x96121634646,0x9612165ce4d,0x90903b04eee,0x6a584fb04e49,0xa5735f6880fed,0x3ad1ca26580fe9,0x51209b13834767,0x93113834be6,0x9311385d3ed,0xa5735f3b053e9,0x3448b3b053e9,0x93113848ecd,0xa5735f3af0ec9,0x3448b3af0ec9,0xa5735f68816a9,0x3448b68816a9,0xa5735f3cc2762,0x9310f404e65,0x3ad1ca26a7c649,0x3ad1ca45ac4e49,0x3443e8581245,0x90903b04f1e,0x80df71762,0x9094db7c767,0x78a2ec04e49,0x9094dba4f1e,0x8cf9b1762,0x808451767,0x80805ced1,0x84dca4e4a,0x9094dba4e49,0x6b3ba4e49,0x886bbc767,0x886be4e4d,0x99793404e49,0x94f9404e49,0x1b0fd6036387,0x1ea8dbb06b82,0xa315e39b06b87,0x103f18e678f249,0xa31596e78f267,0x15a7e5b7eb82,0xe85cc806b82,0x90f6bf06b87,0x9043878f258,0xe6c2e78f249,0x185cdc03b06b87,0x935e1b36382,0x9190c95eb82,0x3ee194c3b06b87,0x90906a8f7ed,0xa2a242678f7ea,0x9043878f7ea,0x736e678f7e9,0xa2a277e1096aa,0x907901096aa,0x73a3e1096a9,0x804c13b62,0x932a9506b82,0x1d248109349,0x90903cc2762,0x73705ac4e49,0x1e71d0c3b04e62,0x1e71d0c3b06287,0x1e71d0c3af1e86,0xb19d48bb04e54,0xa315e39b04e54,0x90f6bf04e54,0x15a641b04e54,0x7521e904e54,0x90903b04e62,0x90903b06287,0x90903af1e86,0x90906881e8d,0x90438581e8a,0x736e6581e89,0x1e71d0c3c71774,0x1e71d0c3b062a2,0x1b0fd6034782,0x1b0fd6035a86,0x909fb6cc774,0x9de12434774,0x90f70334774,0x80db54774,0x133e734774,0x681e24774,0x90903b062a2,0x808034782,0x808035a86,0x80805e28d,0x803c0628a,0x669b06289,0x1e71d0c3b04e67,0x1b14b8224762,0x1b230ec34762,0x98792e34762,0x1e71d730334767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 3868 [0x9f8f54990b5792791790a4793d2c1e79,0xab392cd0db5de22c80db93b92e32d2c4,0x29112c2b129da12e2988ab8c2c37cb2c,0x9899d2c899981b4d2c2b17db2c5df90d,0x1d212c8a239b0d2b0d8ad2c8939eb2c3,0x5dd2c5575743b0babe8f270a2c6df897,0x92b0b6d2c547592c61d5fbf5312c53a4,0x3778b7916f29339b7929293363b0cb39,0x2909f493379fb4933fb4979192494797,0xc5909fb0d5916f7df69d512ce949dae9,0xe0d320f712c9b3a0a7926f48df83d612,0x881e2c335bfb2cabc8fe0d33596969e9,0xc4e2c3319319e0d193193590c2c35969,0xc3ac2c326f792c6bd132ce0d333190c2,0xb8b695e2c69de91e2cf1df1d0b6985e2,0xc59699e2c6959839f7bbc2c131c2c3b0,0xb98a6901d6e2c7b5919f8ae2c69593c2,0xc3b932a9dfb9b933b39f7bcc2c234a2c,0x7bf8f43d8f31db90cfca20f0a29f8de2,0xdc0da904cd0a9e5d4cda9010a92b8e2c,0xb116beb7bec2c21adf40df3dd4d7bff2,0xb8d2c4941e4d41d49d12c6b1e1496b16,0xeb8bfc2c4241470d7216d62a9e12c5be,0xf222e5d28dbba90a9a9e5df12c92d421,0x9022c2270d70d621e5deb8b0d2c1e2ac,0xd0f2c392392224cdeb8b1d2c422226da,0x91beb8b2d2c4238d1a91d8bf12d222c0,0xbf0f2c49326f5fb4b2797795524970e7,0x2c7394c0d11de2c57911179715717919,0xfb021fb8b3d2c41ecf248d221322c11f,0x1112bc92b717312f2c51140c50501151,0x78082f2ca9e2d3b70413f2c513340609,0x626b70c9fb09723762fb3b0334200193,0x980107b2111599a94f2c023924f2c334,0x12b7109c9114b1939cb763915215f2c3,0x929385f2c5969139216f2c39466391c9,0x90e3961399f2c18f2c396390a97f2c15,0x9fa139391af2c391391663910c9397be,0xaabf2c380cfa1590b8f2c69e9b98b3be,0xbf2c39108b40d395942d393963922bfa,0xfb3b0334626b70ab035b3763942d480c,0x380cb90ebb37b9b9a0d6969db2e31932,0xb900daacf2c00d138b693b8be98b0b69,0xa2a8ab9cf2c8a236901db9cb598a6959,0x80c2ab91b2a432ab93bcaaa0a2a2ab92,0xd40dcf2cf3d2140df2d40df3da900a94,0xdd079290c9df2c992cf42b7b1a130040,0xbc92b70fb050ef2c550df2c03cf52904,0x5ff2c29e999352929999929e943b6092,0x3c293993529295993b993737330303,0xb3ef2ce9e94cfbb3b9e959e919331935,0x5dd2e7f00a959303c0002b68103cdb3d,0x6dd820a115559b4403c088ff2c305cf0,0x99103bc9403c93d203c55393d93d593d,0x703c21d41a1d2603c2e136bf991503c3,0x913bea1192b603c16bdf2c18803c1e0d,0x91911e911eaea11db03cc9c97bea1911,0xab03c31d03ce91e9c03c0e920111be91,0xa9ea903ce2d4bea803cab04897ac03c7,0x13c00882ba03c100c5dab03eb0a9d03c,0x7cf501001079213c5006a06a14b79791,0x3c7b3b33b350e3b3b03c89313c53f03c,0x3c8cfef2c194911dc95a89513c898941,0x613c695a413c8691911d19213c0b6901,0xc6b1a0a10a1a10a113c5c9111713c169,0x990d7a37b789799680c6a7011a1a8513,0x1bdb30ee91be9d90e89813cab4b53b32,0xd0a08990d3b3b969e9e9813c096be9e9,0x794b0079e952e06a06a0e9e919537941,0x96a796ae956a6a000e6a0a9e9a9795eb,0x4a395558936f36f35329c03c7a357b77,0x1be9140c3e9e91be95a13c536f913c05,0xce9e9913c0699a59e9e9213c0ee91be9,0x1ee9503b60909792b4b79c96b7998b13,0xe7f03b02b6e13c0079d13ce9e9507979,0x79790bd13c08a13c4e0d03c7b22f2c39,0x1c13c50f9f9792110a79141454b00101,0xc99fb0441e009d994763b01b87f13c79,0x3c991e4000441e0441e0123c99400023,0x7d989799f5f08d4740441e0323cc5d22,0xf18d4911d8bd9898946f43989897b789,0x769b9696946f45969bb3323c69023c06,0xd53a1a39003c71d0390523c80d07997b,0x2929623c89897a331e8973733373a520,0xd989313c358999293399723c599cbeb5,0x3cd0d2b413c80d80d33329332999823c,0x393b38929897b78923c80d80d1939b91,0x23c8989b23c898980d031e8900d8b4b5,0x989923c0389a13c89898a8939898939c,0x2a53a623c5d920d4b5513c5d97ad23c8,0x23c69690bb23c20da23c1361dd90e20d,0xb69b13c6969103c01da930d59a96959e,0xb9cab94b613c69e9e9f23c6969923c03,0x3c11931db9caca2a203cca10a0a1033c,0xa11a3a5cb9b47b4795b9b4f23ccacaa2,0x19d92d1a1acab23c100e1acaca820a1,0xe13c1e080e2d92d000e2dacf0303c00,0xe2d02a9133ce2d00ab0e23c92d5b523c,0xb1a403c91d2f9133c0e1a291d2f13c1a,0x33c15479713c0c96b1a1a0bd23c101a9,0xab1a791033c50792117951114141a792,0x79950033fb0003343bc9c96a092bc9c9,0x4b0e950c9c96a3b1e0eb02bc92c9192,0xc242333c0e3b3bbeb59b392e3b2e3732,0xa1a0a333c19111a21a20a1f99b3a5a80,0xe373421339924134336b763b0cb31921,0x892929390ed910d319390e89298910d2,0x1b2d1e21433c4a89db0b64a894a10d89,0x10d8929da892989f91a62d2433c6f91a,0x8a39898a398a4a533c8900d1b038900d,0x2a333c2a53a52ad9898a8a63d98a898a,0xd72d1a1a1db6b1d9533c2a2a23433cd9,0x69999f42c499f7f1a33d1a533c201a33,0x9633ceb63929993b99394796b705b097,0x293eb639293b99372999373633635392,0x69a9accf3b80cb9bcf19369db3193539,0xd129a90029a9a9ab0833c9a733c3633c,0xa125559b4933ca9733c292965b29a996,0x2539926ab09f98833c556f9f958dd821,0xdb33c4a33c2a1d222a1d1a1d23a1d99,0x3b0a0dd33c4eb0019dcf092a1d2c33ce,0x6a0d4a98e33ceaf0d19a33c25f7f2f0d,0x3b0ab020908f7992243c2143ca0d043c,0xc391b1bd33c32443c3b0a0d59fdb629b,0xa90e33c079795792a0d02a90143c0c33,0x4b1e043f5796a796a543c56a6aa90e6a,0x1d643c50006a2e0f33ce2d4b1e05352c,0x89294a043c59f357b7843c4b1e0743cd,0xfa0d19a0d554a8943c653935355643c5,0x9a0d19a0dc80c0b543c69e99a452c3bc,0x29a9c9a9ab0a98c43c9a0b943c69a591,0x6b7994949a98a43c62ea90143c0149da,0x679f9fb49243c3b6799b094b0c94b809,0xfb6b14b2453b6262a979279f949c43c5,0x294fda9daa979249d43c56f97924843c,0x3333b338999e43c53933a58bd53af9da,0xfd0dd0df43c193d0d943cd0dd0debd0d,0x390da43c90d8900d29da90d298990d69,0x5d9353c4b561d39d98f2f90d90df43c0,0xa61d61d869f2361d20d61dd92a53a61d,0x19bab43cbaba733c9bd060dbb00b69b,0xb9653cb9d43c31d59b98453cbabaf43c,0xb69f2192bca31d2a833cabd20a0a231d,0xb7d11a41d6b1e4f14941d9b1031d31d2,0x3b6090941d41d1bf2f201a33d41d933c,0x80c52f901b253c622002ecf563b09b09,0xf95822853c241d222424853c79753c2d,0xb666a0919193c9c919f9e4f1b353c092,0xbb1e01491e050de950033fb0001e3c9e,0x3a53c11e050de9953cfa000ab3e050d1,0xe3b3197a54a390eeb5953c0e3b3e373,0x4b2a53c1a11140a13a52a1141149b53c,0x1e31796a06a03abdb6b10ab53c19f9f9,0x50d50dbb1e0fa491e050de9500335000,0x3c893bce3d53c491e050de9c53cfa3e0,0x63c5f53c89e53c3b3319390d5eb5c5,0xc5beb00060d60dbb0000d490060dbb6e,0x8a752c0030d596e0163c490060de9e53,0xce2d0030d59f53c8aeb00030d30d5900,0x90a51791fb6b1791796a001791931263,0xe0a492a52a50a57917910a791791e2d4,0x63c1a163c490a0a063c5191d53cdb490,0xa39363c90d3319339590d54a394abe32,0x9a900d49a9a960de90ea902ea9463c54,0x63c49a9a960de9363c5b190ea960de9a,0x490a52792fb4b27923b626aa97919325,0xbf9f90a3bf952a50a5792792792792f9,0xd2e3f9f9563c490a0a463c5192f9f93,0x6793b64b000cb3b5ebbb4b5d910d3191,0x39339898979594959795797959279596,0xe4954dc2d4980663c398f979827b45,0x9a99dd395911863c32d49763c496b110,0x49495959963c49495965959665959005,0xc10dfa4a2bfafa953c89fa29fa293959,0x59259c63c595968a63c36ffafa10b763,0xf5959a63c1863c42d590059a929d3959,0x49a53c16b1b6db2d6b116b16b1d63c56,0xb3763c90d89d63c162d49b63c1f9f949,0xaa98097955792e63c249795192498096,0x36f3990d24b2d1d7957916b120079796,0xd363c90d00d8900d29da36f8b00d2989,0xa8939398a893b38f63c00d00d1310d00,0xf63c8a8a23d98af53c891e8a398173c8,0xb073c2a5435b463c61d553bb53c6e52b,0x3df2da956fa900f2d0a956fa90a90a91,0x6b16b1473cf2df2df63c2140df2d39df,0x3d49073c41563c41d494949d72d6b2e1,0x2e092220009092200090930d59473c3,0x56fc6df7d92d22009b0930d59173c8a0,0x6f92d92d273c1e292d09092a90092da9,0xc1a12d91dd6d82d12d2e212d212d2215,0xb0fb479797995473c12d12d373c42263,0x54122117955411e421190a52418b3b63,0xb3134223e0d33434d999fcf71921790a,0xb1162901b81d295573c23dba1d26eb65,0x1973c1873c29298673c1e1fb2b11add2,0xb2673c21503c44221e1bdd294c9181d,0xc2b73c1e23b1cdd562a9e6d421a73c29,0x86b763b0c97b7499228d73c55573cc73,0x83c29f73c9945292959985f992999ddd,0x452929373b9929993743993993334350,0x3b93ab193596969db331935183c29399,0x2b1e1ab088283c3f73c41b0b873c3e0d,0x83c29294e73c11b2f2979d2b11a9081d,0x74f42d89d83d220a975d591e22b611b2,0x199d5221185d5411e420b0b8083c4222,0xe3d73683cd9fcf34e0d21483c5541221,0xd5e0d350ed910d783c41e6b29d910d5,0xd2116bf3110eb9aa783c41eb9aab9aae,0x1d1a1d2b3221983c2b1883c2921d41a1,0xdba1d22a1d288a83c4e7d2a1d22a1d1a,0x3c4e83c1a1d1d83c1221e12b3a1d2a1d,0xe1a1da6d1e1fb2b111e1c2b1a1d218f8,0x93ca1d11493ca6d393c2b1293c1193c3,0x3c21114422603c1144221112e1c2b115,0x3b13e1c5442211793c34d693c2942419,0xda93c5d83c21993c2893c211e23b11e2,0x994e1c99439929919931e2c93c179f59,0x9997b5e93c29d93c52929599a83c9929,0xbf83c294b5b33cd9703c2999599d9992,0xd90a3c29f93c8499d9a93c5693c6b292,0x9883caa3e0d3e0d3e0d3e0d2a3c51a3c,0x79fb9793cb9aa2b093cb9e0de0db83cb,0xb7e15a3cb94a3cb93a3caa0bd93c43b9,0x3c29411c93c111c33c811c83c296e1c2,0xc42d7e1c83d7e2116a3c40d3a3c69d0a,0x42d4a3c83d1be93c43e2903c83d22983,0x544111221122118e1c544413e4226a3c,0x3c26850c9949918f122115a3c20f2a3c,0x1518f1ea2188a3cdba966f212d83c157,0x91ca3c218aa3c801407b22111191e83c,0xc915b0921109c91159f0d19f0db52c79,0x9898a3cd9391fa3c218da3cdb66f0d12,0x391baa3c3]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := decSt W_tab 288 [0x1e71d730334646,0x1e71d72bf04e67,0x134e25a362,0x1b14b6b5c762,0x90fe0aec762,0x1e71d72bf04e47,0x1b0fdbb54767,0x1b0fdbb54646,0x1b0fd1c04e58,0x1b0e37b04e70,0x186ee137b04e47,0x15b7e4a34767,0x15b7e4a34646,0x1b1e40934762,0x181ae41362,0x1e7019de904e47,0x1b0e4fe24767,0x1b0e4fe24646,0x1b0e4fe4ce4d,0xa2a9443e04e47,0x9096758c767,0x9096758c646,0x1e71d11bf4c762,0x1e71d0c6880fed,0x1e71cbf8580fea,0x1e6ffea6580fe9,0xa2a242658102e,0x1e71d11bf4c767,0x1e727a92934767,0x1b47e6334767,0x1b0fd603482f,0x20369a4034767,0x1b0fd6034be6,0x1b0fd605d3ed,0x1b0fd1c053ea,0x1b0e37b053e9,0x90903b0542e,0x1b0fd6034656,0x1b0fd6048ecd,0x1b0fd1bf0eca,0x1b0e37af0ec9,0x90903af0f0e,0x1b0fd49816aa,0x90904237b62,0x15a7e005ce67,0x90903b04eb2,0x90903b077e7,0xa2a24265833e6,0x90903af33e6,0x736e65833e9,0x1350f99362,0x816441362,0x185ce27035ce47,0x15a7e5b91367,0x185ce27035ce46,0x15a7e5b91246,0x90f98114762,0x80dc5bb62,0xa3174a6904e47,0x90f84224767,0xa3174a6904e46,0x90f84224646,0xe8766904e49,0xa621ab6c34762,0x93aafe34762,0x9191f199362,0x91ddac34767,0xa41961bb04e46,0x91ddac34646,0x90903b04e61,0x1ea8dbb04e49,0x1ea8dbb04e76,0xbb8490c34762,0x1ea8dbb0f5e2,0x3f2d76c34762,0x1685199362,0x1ea8dbb04e47,0x1b40c34767,0x1ea8dbb04e46,0x1b40c34646,0x1ea8dbb04e61,0x669b04e61,0xa315e39e57762,0xa315e39af0fe6,0x103f18e6580fe9,0xa315e39e57767,0x51207970334767,0xa315e39b053e6,0x90f70334be6,0xa315e39b053e9,0xe70f9b053e9,0xa315e39b04e66,0x90903b04e77,0xa315e39b04e56,0x103f18e6580ec9,0xa315e39af0ee6,0x90f6bef0ef8,0x90903af0ef7,0xa315e39af0ed6,0xa315e39af0ec9,0xe70f9af0ec9,0xa315e39cc2762,0x103f18e6a7c649,0x103f1905ac4e49,0x669b04e6f,0x90f6c637b62,0x15a7e5b7ce67,0x90f6bf04eb2,0x90f6bf077e7,0xa31596e5833e6,0x90f6bef33e6,0xa31596e5833e9,0xe6c2e5833e9,0x15a7e5b81ac2,0x90f6bf09ac7,0xa31596eae1a49,0xe6c2eae1a49,0x15a7e5b7ce70,0x15a7e5b85662,0x15a7e5c98762,0x1344398762,0x15a7e5b7ce47,0x133fe8a367,0x15a7e5b7ce46,0x133fe8a246,0x133fe24e58,0x134427ce49,0x80db7ce72,0xade6378b5c762,0xa620c5eb5c762,0x93ab5954762,0x90f7e848762,0xa31730c804e47,0x90f82b5c767,0xa31730c804e46,0x90f82b5c646,0x90f6bf04e61,0xe85cc804e49,0xe85cc804e76,0xbb7638b5c762,0xe85cc80f5e2,0x3f1f1eb5c762,0xce4848762,0xe85cc804e47,0xce8b5c767,0xe85cc804e46,0xce8b5c646,0xe85cc804e61,0xcd1f04e61,0x90f6c257762,0x90f6bef0fe6,0x90438580ff8,0xa31596e580fe9,0xe6c2e580fe9,0x90f6c257767,0x481cddb54767,0x90f6bf053e6,0x80db54be6,0x803c053f8,0x90f6bf053e9,0xcd1f053e9,0x90f6bf04e66,0x90f6bf04e77,0x90f6bf04e56,0x90438580ed8,0xa31596e580ec9,0xe6c2e580ec9,0x90f6bef0ee6,0x90f6bef0ef7,0x90f6bef0ed6,0x803bf0ed8,0x90f6bef0ec9,0xcd1ef0ec9,0x90438582309,0x19e582309,0x90f6c0c2762,0xe6c2ea7c649,0xe6c4dac4e49,0xcd1f04e6f,0x185cdc042edf62,0x185cdc03b08207,0x185cdc03af3e06,0xa2a24b4bb4e70,0x909042edf62,0x90903b04ec8,0x90903b08207,0xa2a2426583e06,0x90903af3e06,0x90438583e0a,0x736e6583e09,0x185cdc03b0d667,0xa2a9912104e47,0x9096b9e4767,0xa2a9912104e46,0x9096b9e4646,0x185cdc03e57762,0x185cdc03af0fe6,0x185cd738580fea,0x185b09e6580fe9,0xa2a2426581012,0x185cdc03e57767,0x15a7e051bf67,0x15dff0334767,0x17c429e034767,0x185cdc03b053e6,0x15a7e0034be6,0x15a7dbc053ea,0x15a641b053e9,0x90903b05412,0x185cdc03b04e66,0x15a641b04e56,0x90903b04e95,0x185cd738580eca,0x185b09e6580ec9,0xa2a2426580ef2,0x185cdc03af0ee6,0x185cdc03af0ed6,0x15a641af0ed6,0x185cdc03af0f15,0x90903af0f15,0x15a7dbbf0eca,0x15a641af0ec9,0x90903af0ef2,0x15a641cc2762,0x909046ce362,0xa5d52ef034762,0x919ad7b9362,0xaf5ca3be24646,0x91934751362,0xa5c9e01e24767,0xa5c9e01e24646,0xa2a3f5e904e8b,0xa5c9de9b04eb4,0x90903b04eb4,0xba1286fb34762,0x37e51de14762,0xa5c9de9b04e47,0x935e1b34767,0x935e1b34646,0x935e1b5ce4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelNA s15_T 7 s15_d_7_3 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 4259 [0xb3c2b1290df591bba3c596989fb9093c,0xea32d111193c1673c1ea0b3cf6d32d60,0xb3ceab9f32d899f1c91166f111b3c1e1,0xd0a966f6b3c1e91293c1773c0df1e15,0x9f0df0d6d52c392b1f0d9b3c187b3c6f,0xdcb3c18ab3c1f0d166f0d1b3c110c95,0xdfa29c1d10d3910d99f392928f13911f,0x3c08ddb3c1391b7b3c8929a9fd908d10,0xfa493caa873c2df4950de94910d10deb,0xfb3c18ddb3c1591b8b3c69e9b9fb918d,0x39593c42d973c162cf0d6f0d840daaaa,0x2d42df80c8eb3c10a95b3c40d6b42dbb,0x8d44ab421880c3c1a03c421c5d421fb4,0x908dd93b03c6b29d93c3c399f1c3c290,0x11d11d0ed908d4c3c437a3d96b29a9fd,0x9b9fb918d2c3c793cb9a73c18d194949,0x3c5c3cea10eb918d4c3c4195a19b9b9e,0xc3c9b19b1411a966f2117bea1893c1b7,0x1993c2c73c2ea8c3c22c9dd1d1ea2186,0x2bc3cd1d89c3c1f5d21266f22ead1d22,0x96c3c35d93b9c3c5d94dc3c21cc3cea2,0xb979a0d190ed98c9f439a2d8a3cac3cd,0xbc9f45922d89fbc3cb97c3c79fb9d73c,0xea8d9f4a9e9c93c1e73cdb9b1110eb90,0x898929d33c59f3d97b73df79947b71ea,0xe94df369a0d19a0dd90e892d3cabd935,0xd3c40ea99b90e692d3cfbb919a0d6969,0xad9e5f39183c6df2392da295df1da143,0x7994d3cd9893c3c7c62c47997b73a543,0xed910d347371ed910d33379985d3ccb,0x990e290ed910d34390ed910dd910d2e3,0x6f80d5bdb3c2e353359956b2934cbeb5,0x10d298908d08d8887d3c193d0d1bc9f4,0xd2b7d3c1390d89d9f10d00d29da10dda,0x1dd9d98ad9b0dd939d98939d9d910d10,0xd93a32ad910d5338fd9d91b8d3c23897,0x3d99d97d9d910de9f430ed920d10d53a,0x9f43d9d910dd92ad931b398989295d9a,0xd18db979b90b54fb494935bbd9d910df,0xc00d3a3caa283c7df4960de9490b6918,0x59b96959b9b9aaaa3b7d3c1198b691d3,0x3c23b6901db98a4a3cb9383c8dfb930d,0xb9483c790a190ab9aab98b79b9b92b8d,0x33b9b90ab9aae9f4190eb9ca1b2a5a3c,0xaf9f419b9b9aa9df0ab919ab596969db,0xa3c40d583cadfa905b0a9eaf80c0ab9a,0x76396599940d40d8bd3c2140df2d40d6,0x9190c39ed3c3939dd3c393943b670c95,0xc6a2906a5048f7929c9c96add3cfd3c3,0x92b7ab09c98db6fb0500e3c5500cb850,0x9539291e3ceb63952929393b99299947,0x52929393b999b3b7b72973936fb03969,0xa59e9ed3ceb04b1999539292e3ceb639,0x9a69b958f5a599a3bb34e3c59193e3c9,0x5559b45e3c83bf81e3c69a0e3c9a9a59,0x5f9290c5e3c5561ef95fb5115221fd3c,0x3c51e06a1e086e3c4b1e0548f4b001ad,0x909168f200090923d500be3c4b00888e,0xde3cd1dce3c50006a093b00909212000,0x4b590deb5578f590d8910a9021000909,0xc9ce3c89898e3c51e8bd98bd98990d8b,0x9e3cb9698b698fe3ca908bd98989ee3c,0x91e698b69bdf0e3c8b6981f3c8b69d1d,0xf392969b96969ee3cc9de3c6969ae3cb,0x6d6f3c05f3c083f3c00168000c9490cd,0xaf1e0ab00066f1491e01e2f491e027d3,0x3c29390afddf392b1290986f11e08880,0x3c64a4a89891af8989298a3c3f3c89cf,0x692af89f4f3ce9496b09ef3c4a8989df,0x9df3c61e6976f6969e9edf5b69ff3c0b,0x6f2116f3c2b2d2414619b16b1004c0e6,0xc9916f0d6e3c104c797958210bef3c68,0x97e3ce2d5b0c9f0df0d7959c72c78204,0x798604cf0d41f8404cdb66f0df0d4b60,0x4c50006a1e06a6a009279104c792795,0xc589294a4aaa3c5404c353b7b7204b08,0x54aa2d904c653957a53958e3c5eb5ce3,0x4ce99e3cd1dba3c59504c191798b795,0x4c69e99a9a5f2cd72c358f59b04c19a,0x69a59695a9a59a0dae3cb96922dde3c8,0x5b098094b79796b7998c04c9a22d904c,0x79f979be3cfb49fb4949ca3c7953b679,0x3b6180010a99b179179179f949c04c56,0x4c797921d04c561114221411704c795,0x93b2cfb0e49f04c79395664b000cba9e,0x803903b50e39579eb7970d49014c50e7,0x9664b000cb3b5eb7939539390c114c39,0x8214c5f04c7959495979579795959795,0x14c80f0d5b0a98414ceaf0df0d79bb39,0xc4b1e053b2c4b0090f58814cf0d41f86,0x53900d14c4b0088a14c51e06a1e08414,0x9a2de14c3950e3950e39539553b8003b,0x94a4a614c5394a89a2d50e3953953953,0x4a39a2d898f14c6394a395a14ceb54a3,0x4c0e596959c6f59593b800a9395124c5,0x922d598224c5922df14c59b14c595971,0xd9a599a698014c59696922d59424c0e5,0x9a5922d690be14c6599a5969c14c6922,0x14c7953b8004b0a9a97979597958524c,0xf949524c5f979f979d14cfb49fb49498,0xfb53ed579824cf979490c4979724c795,0xc492b8124c56790ef93bf9f9db3bf95,0x14c32e3cfad7d5935969563609f9f949,0x9a24c59932989393a5b2dcbd53a829be,0xd3d0dfa3c24c398999b24c52989cf3cd,0xe3c80debd0d3d0dfa3e24cfacbf14cd0,0xdd0d80dbb39d0d024c904cd0dd0ddbe,0x10dd94b510def3cd939d939897af24cd,0xd2a61d433c53a61db2d5034c61dd961d,0x9956eb60961d61d20df24c139d920d61,0xe590b6982fa0f479c9c9599b099b6597,0xc63b63b0134c59590c59c24c659fe3c0,0x6931d0a31d62df9134c82234cfb490f3,0x94e3c19596959e95969324c5933e3c59,0x5919591933e3c334c5969d24c090e596,0xc0e591f3c595965f59e90e59a04c5a59,0xbbb2f3c59a04c596969434c59590ce24,0x31daab9b9d04caa004cb959b959695aa,0xc31d92f0a434c62d334c31d534c31db9,0x634c609c931d2bcaf24c159b9ca2a5e3,0x6e479834c4b214179734c4b214fb4b26,0x11b0b5b924c641118221122211f3f58d,0x934c1496390c9663c39396396590b221,0xf2b29934c32db34c39190c39a34c0e39,0xf34c088c34c1e00b3c029007cd00188,0x39c34c39390e2b139392909c92939629,0x293929629039629144c3929044c29639,0x929344c3929244c2963939d34c39390e,0x9e9644c59e9544c9a59a34ce9444c393,0xc83bf0b044c69a9ae34c599a69aafdf6,0xf9f6f290c6b1f9f34c149f6fa9391744,0x2b0b144c60ef91a68d1a1b34c62d844c,0x32d1e01132d49382c2adc2d32df9290c,0xddb89293929390a44c032d32d944c00,0xb6b1b44c4a680cfafb64a944c394a891,0x91a1a1b0fb2d62df9a80c6b1a44c1491,0xd12900c44c3bf9a80c62d62db44c6f9f,0xc2d490108d44c49000100129003fc9b1,0x1032d49f44c1e01110c9c9111e049e0f,0xf010498154c2e0149054c6b149c2d490,0x8654c5e08454c491e0354c88f493ad13,0xd06b1129490c2db54c32d1e0a54c4988,0x4c99f89d44cd92b482c2989d34cc2d44,0x164cd95b89c2d064cc2d888c54c0af65,0x4b154c89f44ca9fd9763c89944c89c2d,0x89564cd9464c898264cc97a891af8989,0x37d32d06b1964c4932d0864c32d8664c,0xc2af854c6932db9fb932d32d6932da8f,0x4c69174cb98f64c69e64c32d8886b264,0x976f69695b254c69e44cb93b582c69e3,0x7e0474c69374cb9274c695bc54cc95a6,0xb0005b3c40d863c0040d3b682c4ad8cd,0xc92e1674c2e100574c40d6b4b5bd54ca,0x4cc91186f1111aa44c111af34c47d78d,0xf0f46dab0003b2e011574c1a6b4b5be5,0x11006b4b5bf54cab1e0111001c82c100,0x16454c974c4949874c16354c774c496b,0x13b054c5b0c94959f0dd82c398a74c2b,0x9774c498e74cf0d41f8c74c1660ef0d6,0x94900498084c2e06b3c49974c497f2c4,0x84c392939654c0af39e82c392b139293,0xc89a2d1af084c89297b3c963cc74cfa2,0x9e949584c4a484ca2d384c64a394b154,0x9784ce9684c854c2af8b3c59d74ce914,0x4c6922d76f184c69e98f2cf82cfafdf5,0xe93929984c9a884c22d384c69a595b25,0xe499b3c499f2c4966b14909c9c94949,0x9b16b13913bf9492b484c63bf949a54c,0x584c686f6b11f74c49b2d496111610a9,0x49b84c493933f0049a9a84c59f96b12b,0x4c39bb39493970d49498d84c49c84c49,0x1f39bb3939194c390c094c396390a9f8,0xbb84c5949495959294c4949590059a90,0xf8894c6f0d0a98694ceaf0d49bb39886,0x491e01bc84c4957d88db94cf0da94c41,0xa91a4c391e00a4c49888c94c1e08694c,0xc94c0e39d84c39a2d39ffd6392a4c390,0xd39396a4c3989395a4c39394a4ca2d5b,0x987a4c639d94c89a2d394a4b294c89a2,0xd5965959490a939ba4c4a3989a4ca2d8,0xc59ca4c22d7be94c5959994c596959f4,0x99a0be84c6922d0e59ea4c5922d59da4,0xa598fa4c22d693b3a4c659f94c6922d5,0x4c49194c6b11490a91b4949bb391b4c9,0x49493b4c492b4cf9494b7b0a4c0e49a9,0x9db3bf9f9db4911f9cd14b4cf949490c,0xc91e8f9f9490c492b0b4b4a4c63bf9f,0xbe9fa85b4c2929fa291a4cb54c1496fa,0xfa392cfa244cfa80d8bfafb5b69e9fa3,0x4c393971d1e39687b4c80d293a4cc54c,0x29d54c39492c3971d39acd42d390a95b,0x4c10d592c12b2939292b19b4c71d7b4c,0xf9b2d1a16b4c62dab4c20ddb10d6b1e5,0x9b4c20d8b4c29b2d344c20d20db2d00f,0xfa295a4c064c29fa29fa2929c1dc1d29,0xc6b2929db4c29fa10dc1d298bb4c2929,0x910d0c4c29fb4c129eb4c284c2929164,0xad0dfa80d1efa2c4c391c4c892929392,0xfa80dfafa83c4c80de97a4c264cdb3cf,0xd80dfb4cfad0dfa80dfafa6c4cfa5c4c,0xd80d80debfadbfad0d8a4c384c364c80,0x9bb4c394a4a3971d0e4a0e39887c4cd0,0x9464c8971deb3ca63c8971d0c4c39893,0xcc4cfa29398ac4c71d892b3c4c6399b3,0x20d20d10db63c10db2d3910d897a29d9,0xddc4c10dac4c20d4af110d584c564cd9,0xd20dcb4cb2d61dfc4c10d0e20dec4c10,0xaf120dcb20d61db44c20d20d61db2d20,0x92b1296290c93929bc4c61d20d20d3b3,0x9b6bb392980d4c2950d2929ba4c764c2,0x591c4c65959864c590b69444c5ed1490,0x9496ed6490049c914939292d4c59590c,0x1e596493d4c4950d2c4c149964c0e49e,0xc59695967d59593d4c0a9390d4c5901d,0x9e95d4ce9e914d4c01d3c4ce9a64cfb3,0x2d1d4c7d4cca6d4caa6b1b64caa62d14,0xa3afe931d62dcaca77d62df92d4c1a16,0xd64c50d50de9fac8f59544c69e94d4cc,0x84c59e959544c88d4c690cfa29fada4c,0xc59590c5c4c1e59e64c644c59e90e596,0xde950d59684ccd4c69bd4ce9fac8fad4,0xc52d6c4c495d4c784c8f64c52d792c50,0x1d598d4c9a9a5901d9a699a0e598dd4,0x59274c6901dbf2c892c6901d59dd4c59,0xae9b9fadbe9aa8fd4c1b69eb7b4c685a,0x984c374cb9cacaaad8faaed4c5bfb695,0xe4c6b0eca1e4caa62daafd4cca4af1aa,0x1d744ccaca62dad4ccaca62d9d4c31d2,0xb39dbf960e4c2bcacafb8b4c1cacbca3,0x2dd63c42da92cf982f90a98b40d3e4cb,0x4cdb0ef991dfd4cac4c1574c40d1aeb4,0xa91d87dbcd23ef91a91d91d5e4c42d4e,0x2997d9b1aab7bbc4c9b4c1f96f91a9b1,0xc4c49674c1114966e4c0c9c911494939,0x987e4c6b1e14962d10f2e13e4c1497bc,0xc1e1499e4c21f3e14e4c11e4c49b2d14,0x1b117edccd4e15e4c1496bec4c149ae4,0xf91b119b6bfc4cab4c610e1b11f9844c,0xc69f1d5ad44c295440c44c44949c9494,0xccb4763b0c9574123c4c5d9949999e44,0x293b2b763b0c98194998ee4c81d88be4,0xd49951f4c290f4c994290c3ce03c590d,0x94291c3cf03c573b99297be4c346a002,0x3cc5dce4c195102d199953f4c292f4c9,0x5a35969bb35f4cf1dc5d194f4c2c3c01,0xc59002b686f4cf1d0b0f4c4f1db98b69,0xc55444201b0b1f4c4202056d7b200ee4,0x97a90d89217f4c5541113c2152211fe4,0xd97b7eb5b92c799a2d46a70f44c8bd98,0xcabd97a5d90e89ce3c898929d990d38b,0x698bd1db93b3b69499bbba9d90e898f4,0xb90e69de3c6969e9c92c36922d9f4c3b,0x3b969b54c4340b90e698f4c09ba5aa0d,0x4c0a2c71d03920c54c32f4cf92c80dbb,0xc20d407997b7e54c3a5540b52929393f,0x93c3c502d729064c99329502df54c1a2,0x313c02d729eb5eb5af4c089702d75558,0xb29bf4c477a76b2929164c6b296b2929,0x99589295af4cb8929993993d98b6b296,0x8ff4c80d264c46f34c3c413c38df4ceb,0xd8f4c80d80d364cee3c80d5af38af4c3,0x9898939d98989398989886af80d87ad0,0x4b529405c298bd9896af07ad989898ad,0x5c47ad9d9564cd920dd92a513c53a529,0xd989298939eb589505c37b7d9d920d20,0x9c9d98989305c47ad989664c898bd98b,0xf3c491911d5514f4b9b42b29764c4992,0xfb44979949605c4911ddf4c449964c0,0x5c4911def4c44949ba0e498edc9db63b,0x613c46b17af46959b99b08605c1b4970,0x2c5ac64cb9696b1905c19194b64cb90a,0xe952d2a2c52df64c5ad64c11d34f4c2a,0xdb9f4c074c2f3c52d5f4c52d1911d11d,0x934f4c174c11d11d5a8a05c52dff4c49,0x9905c52d3a2c52d1e11d5a19596911d1,0xd590ba05c1b695969698c05c52d005c4,0xb9b969b9696af05ab969696f4c4a2c01,0x374cb9ca2a7f4cca0ad05c5be9b9b9e9,0x69590ebb3693b69b9b9ca205c45ab9b9,0x5c45ab969474c69695a2ccab05c5b0b,0x74c2144979c949713c51295adb969693,0xb63b0fb4006b179924f421492b405c26,0x223d525009f0d7555400492b505c0c9d,0xc7a2c6920509e05c5016a6a500200909,0x126a0023b00909220098a2c23d59ae05,0xa0d015c8abd9f05c520115c098f05c02,0x999ed1989b3b05b0979a2c8115c8b619,0x25f0d215c5415c29315c9999529dba1d,0x7ba2c79927b722715ce4f8515c280202,0x915c5b35515c38989293f3c589815c7b,0xa0d69e94f3cca2c3315c809a0d098888,0x2cda29ab008883b915c0919a0d615c19,0x8225c02ba15c091a9e4f00490da]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := decSt W_tab 288 [0x935dd704e4a,0xa5c9de9b04e8b,0x90903b04e8b,0x39b0a9b04e49,0x90903b04ebc,0xa3c2e25b04e47,0x9190c934767,0xa3c2e25b04e46,0x9190c934646,0x1940e5b04e49,0x9190ca8cb67,0xa3c2e3de4ce46,0x9190ca8ca46,0x9190c95cebc,0x9190c968b42,0x31af203b62,0x9190c95ce47,0x816441367,0x9190c95ce46,0x816441246,0x81642ce4a,0x80805ce74,0x167295ce49,0x37e509f24767,0x3ee1ab30904e46,0x37e509f24646,0x9b138834762,0xa2a3f5e8f0fe6,0xa2a3f61680fed,0xa435ea2580fea,0x9b138834767,0x481b51e24767,0xa2a3f5e9053e6,0x9091be24be6,0x9091be4d3ed,0x90903b05441,0x91f709053ea,0x7521e9053e9,0x7521e904e56,0xa2a3f61680ecd,0xa2a2426580f21,0xa435ea2580eca,0x83c6262580ec9,0xa2a3f5e8f0ee6,0x90903af0f47,0xa2a3f5e8f0ed6,0x7521e8f0ed6,0x9091be38ecd,0x90903af0f21,0x91f708f0eca,0x7521e8f0ec9,0x752216816a9,0x90903b04f17,0x7521eac2762,0x90904770362,0x90903b04f18,0x90903b0b027,0xa2a2426586c26,0x90903af6c26,0x90906886c2d,0x736e6586c29,0x3ee194c3e57762,0x3ee194c3af0fe6,0x3ee194c6880fed,0x3edfc2a6580fe9,0x3ee194c3e57767,0x3ee194c3b053e6,0x37e4f6034be6,0x37e4f605d3ed,0x37e357b053e9,0x3ee194c3b04e66,0x3ee194c3b04e56,0x90903b04e96,0x3ee194c6880ecd,0x3edfc2a6580ec9,0x3ee194c3af0ee6,0x37e4f1bf0ef8,0x3ee194c3af0ed6,0x90903af0f16,0x37e4f6048ecd,0x37e357af0ec9,0x80805ceac,0x90942564e4d,0xa2a2462264e4a,0x90474264e4a,0x73722264e49,0x909ae89c762,0x9095bf4c646,0x79a33604e49,0x481cd8034646,0x9090521e2cd,0xa2a2424f1e2ca,0x90436f1e2ca,0xa2a2424f1e2c9,0x736e4f1e2c9,0xa2a275911eaaa,0x9076b11eaaa,0xa2a275911eaa9,0x73a1911eaa9,0xa2a2495684e47,0xa2a5297504e47,0x593c6403b04e47,0x81dc32311e749,0xa253c55580fea,0xa58fe7a580fea,0x932a9504e47,0x593c5f38580fea,0xa24bf6311e749,0x1d22311e749,0x90903b04e5b,0x90903b05428,0xa2a2426581005,0x736e65e6668,0x81dc32311e645,0x909425653ed,0xa2a24622653ea,0x904742653ea,0x737222653e9,0x90a38a64767,0x909ae89c767,0x9095bf4cbe6,0x967856053ea,0x79a336053e9,0xa014fa34767,0x9b2d2934be6,0x9b2d295d3ed,0xc63fa5b053e9,0x481cd803aee7,0x80803aee7,0x90a3a12c767,0x481cd8034be6,0x481cd805d3ed,0x481cd3c053ea,0x481b39b053e9,0x90903b05418,0x90903b053f6,0x909068e62cd,0xa2a24265e62ca,0x904385e62ca,0xa2a24265e62c9,0x736e65e62c9,0x90903b562f8,0x90903b562d6,0x8080ae2cd,0x90903b562ca,0x803c562ca,0x90903b562c9,0x669b562c9,0x909068e6aaa,0x8069e6aaa,0x909068e6aa9,0x66c8e6aa9,0x90904130767,0x9092cf84767,0x4f5220034767,0x736e65e6749,0x90438b983ea,0x904a76853ea,0x932a95053ea,0x82d084767,0x4f521bc053ea,0x904385e6749,0x19e5e6749,0x90903cc2767,0x90957af4767,0x90903b05405,0x736e677b3e9,0x736e65e66ff,0x73705ac53e9,0x795653053e9,0x736e65e6645,0xbd3d0bb053e9,0x90903b053e9,0x909068832cd,0xa2a24265832ca,0x904385832ca,0x736e65832c9,0xb099ca9b04e56,0x909068820cd,0xa2a24265820ca,0x904385820ca,0x736e65820c9,0xa2a275910a6aa,0x9076b10a6aa,0xa2a275910a6a9,0x73a1910a6a9,0x90904130646,0xa2a5297504e46,0x593c6403b04e46,0x81dc32310a349,0x904a7670eca,0xa58fe7a580eca,0x932a9504e46,0x593c5f38580eca,0xa24bf6310a349,0x1d22310a349,0xa2a2426580f08,0xa2a2445ab0ec9,0x90903cc2646,0xa2a82a5304e46,0xa2a2426580ee5,0x81dc32310a268,0x73705ab0ec9,0x88811d6580ec9,0x81dc32310a245,0xd4e4ad26580ec9,0x9090520c2cd,0xa2a2424f0c2ca,0x90436f0c2ca,0xa2a2424f0c2c9,0x736e4f0c2c9,0x909fe45c646,0x18c7a80034646,0x9090520d70d,0x90436f0d70a,0x736e4f0d709,0xa2a2424f0b10d,0xa2ab5e72f0ed6,0x909853f4646,0xa2a2424f0b147,0xb099ca9af0ed6,0xa2a2445ab0ed6,0x9090520b0cd,0xa2a2424f0b0ca,0x90436f0b0ca,0xa2a2424f0b0c9,0x736e4f0b0c9,0x9090520a6aa,0x80530a6aa,0x9090520a6a9,0x66b20a6a9,0x9092cf84646,0x4f5220034646,0x736e4f0a349,0x904f9fc0eca,0x932a94f0eca,0x82d084646,0x4f521bbf0eca,0x90436f0a349,0x19cf0a349]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelNA s15_T 7 s15_d_7_4 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 3919 [0x2bb15c0928002ea2c39415c092b60909,0xc69fa2cdb69b3b05b091b7ab092425c0,0x3a52422280b0b2bc15c09715c5f3ce63,0x9625c19525c20b2bd15c09241a16f3c2,0x996a0005c3c1e03bc93bc9c96a0e3b0c,0x39290af0b2c7cbeb510703b500725c99,0x891af0e896c3c3b389a2d825c7b75a2d,0xc0e89925c097a4a58990d7a893989eb5,0x59e92af7c3c693b6922d4919490a9a25,0xe691b2c3725c6922dc25c19b25c6922d,0xc095a9a9a69ba5a6959696922d6976f0,0x13a51a11a9411a99b16b1d25c0e69925,0xc1e54b211ba25c09111486f211db491a,0x3b79d1d09589eb5e25c0955898bd9f05,0x9b969692b2ce05c69f25cd1d69b9015c,0x3b2c7956a06a09035c5b90e69e25c096,0xad23d5500135c55006a008c3c0500051,0x49235c06a0d1d0002149796a06aeb496,0x6aa96a1106aa96a1106a7ad54900d1d,0x49a9095d1d6a9b116a088335c5006a6a,0x50af9c3c55b2c55eb590d523d52154b0,0x5c90d89935c55523d5eb523d588635c5,0x89a14c5335c4b51af8989ac3c4b58923,0x909d1d5e35c5d35c89c35c898a35c095,0x9d1d8b696b2ca5dd1d1f35c79d1d049a,0x884ba35cb14c435c2afbc3cb9d1dd1d6,0xc69135c8b69b98545c69445c8b69d1d8,0x69c14c804c535c8b6976f6969b9fb6a2,0xe09945cb9845c69745c693b635c09d1d,0xb735c093b0002220028b2c20005da8d7,0x90040d9b2c490015db8d7e022005b2b3,0x45c49005b2b3b835c3b06a00cc3c40d4,0xdb4b22fb52225d529b1211b45c21221a,0xd515c5a45c4b225b2be35c509186f22,0x9435c615c094a5510d8af64a4a335c59,0xb09999ab9b9aa8af6699a535cb9bab9b,0x45c29d45c7b76573b0c929dc3c81999a,0xa2b129029635ccb2c3b5db9d45c3509e,0xc9935d2d735ceb2c39892e45c09db2cd,0x7599055c29f45c7b7557d2d992929ec3,0xb58155c439a2dcf3c935c5825c55815c,0xbf45c3455c3355ca35cc9f915c353554,0xafa0d58afd0d550cdf3cbb3b925c80d0,0x9fa15c89255c29da89897a8929898889,0xb557a295537b7955c89899af0510d89d,0x9894aeb58989655c0955eb58b4b5395e,0xc6589c35c0e8bd9b15c8ad9055c39893,0x5a25c5d15c5553953954b55d98989755,0x79db619a9479bb4b58855c45ef3ce35c,0x9a55cfb49a0d5249f35cfb49798b7956,0xb9790b691919443c1d3ce15ce949bb0e,0x5c0a0a2b55c4045cb9f15c59a55c59fb,0x55c6969db369345ca0dfb2c369245c12,0x199a19a0db96969355c0969b9690c2cc,0xa0d19a0d59d55c19a0d1922dfb2c545c,0x9888b455c79b55cff3c645c1bc25c6bd,0xa0dfb691c2cab69e55c0b0e695a690b6,0x1e695a0bbb3265c19025caaf69699af0,0x9b96969655c09a0db90e692c2cf55c59,0x9745c0e693c2c8a69065c596969590e6,0x92ab90ab959b9592eb96969755c6a0d6,0x12bb9b97b855c4a0d004c945cb9d25cb,0x496b955c40325c4972d6b2e19b19b16b,0xb0265c99992022097673b0c9365cabdb,0x24979b55c549b45c24962627b2225523,0x565c39465c0e3947670c957639659992,0xb639290e3bab097670c98db699665c39,0x39cb7cb72999393463969953929765ce,0xa59465c1924b199953929865ceb63929,0x69a9ab959b9359369e9a65c5919965c9,0xb2901a90565c29a9ab0c65c9a1b8765c,0x252211665c51e41a9b65c29296a99b15,0x80d3865ca2f593592963621c65c55618,0x391b20d3a5543a5da29ebda9daa9d65c,0xd3d0d38f65cebd0d3d0d3e65c6b29993,0xd0d175cbb398afd0dd0debd0debd0dd0,0xd90d29da90d29375c90d896bd0d275c,0x58b4b58990d0b90d175c03910d8990d0,0xd275c439d920dd920d10dd92a61d53a,0x9db6eb09b6597994909296ababd9d91,0x8575c59475c59e65c65959b95977fe6f,0x5cb9cab90a31d4575c26be9baa9475c0,0xbf65c090e59a65c19b959b9690c59396,0x6fd1e5919591959db3965c52db959b96,0x775ce9a75c8b69ba975c596b075c1e59,0x969ba5bba175c05bfb69bab65cfbde98,0x9b9cab9ca1b2ac65cb90a975cb969b9b,0x11a9001100034fecd6e0b9b9aa275c45,0x7149a902e29ab011002b1b4bd65c81e0,0xbbb398ad75c2b66092b68b75c2900d29,0x52511e59b41bb75c30d8ab0d728a0a9c,0x74b79f75c197b7c90bc75c52a576b4c,0xebb336919334b010085c50666a3b1e07,0xafb51559b45185c695abb3769085c592,0x3b919285cb9331a11a185c57521afb50,0x80d0b690eb9aa375969b969e9b9aab93,0x2c00d0cd3b0b8b6900d8be900d80d00d,0x9598ad5d59bb3d0dbb38385c29300d4d,0x5d2c8ac7db98a690ecb598a585c8d0d6,0x8f2a2a6d2cb92a38785c31b385c3938a,0x1cd2a5fd31d2a185c0e2a0a2a2a985cf,0x71d90d9ba90da290a90b485c538b4c2a,0xc8d40df3db75cf2d71d9ba908990d0a9,0x2c149da292b15b385c3929f3d7d2cf3d,0x1d1ac75c5b0e20d11a72d10d6b110d8d,0x897eb60974b485c52972d2cd72d66d4,0x7999d2c8909746394a8979971d609097,0x4a2b639b85c09394a0961d7b823a52f9,0xa900f7da9d75c92d39790c71dbba9089,0xcd9ad2c89790c890e71df7dd8d2f7dbb,0xbd2c093924a09c85c2971d585c71d523,0xd92d2c2d9cd2c282d39d9e85c239d85c,0x2d76d1a91de75c12dc85cd961d2f982d,0x7b7eb63b0c98194992b685c5392b72f8,0x999b79e85c29785c7b7792929e5f7999,0x4752929d9797b7993b9929998f85c993,0x8195c55579dd2c5457997b756b29885c,0x54d910d985c499510d4b557954b510d5,0xd2972900d2989dada1e2955d93d2c3a5,0xdb0d39595c8939398a3b9938395c2900,0xa3a3a5551b395c8a8ab0d7d98a898ab0,0x990d389997b70b495c52a57cb4c52a52,0x295895c3997b7d90e89795cab4b58972,0xc5890c995c054a3955589890c890c757,0x75af995cd0d795caf4c80d80d2e35a95,0xa89b0d398939d95c89898b95c80d80d3,0x3c3a1e5e95c8989b95c0789a95c89898,0x97b7e95c520dc95c575d920d20d52a62,0xc65cb7575290a5c589294a5d3cf95c39,0xc37d0d1a5cd0dd0debd0d2e3554a81a5,0x5c90d2900d90dda1e294a5cd0dd0d3a5,0x1d52afb3a1e55a5c2990d3a5ca97292a,0x34994b5990e292e3561d84a5c57520d6,0x1934b56b29db4ca24c2900fe39956b29,0x9d99a5c3997b78a5c57a5cd96a5c2933,0xc3338ba5c33d90e89aa5cabd97589892,0x88da5c37d0daa5c155c5af80dbf4cfb4,0x2989255c296a5c2900d10dda2e29885c,0xd98ad9b0d398939d96b2910d1bda5c17,0x54b5557d9d90bea5c278971dd9d97a5c,0x75d910dfa5c4754b520d10d58a5c5fb7,0x37d9893b3194ad9893b334b5892933b3,0x581b5c31955df4c2c4c5333395892935,0xc1e00d1b5c00d8929da80d80d00d29eb,0x8a39895b5c333983b5cdb37d3c00df43,0xc1e8a2b5c6b71d8a3986b5c8a8a39d0d,0xf2a2a59b5c33d93b3b5c5938d3c8a923,0xf2aa23c1e2ad94b20d53aab5c2a5d9e9,0x3cb5c355cbb5c80d332b4b5c0a33af69,0xc5c80d3388db5c1935b5cf65cd24c33,0xc5c1939b5c455cff4c6c4c1e3d0d355c,0x5c00ddb5c00d00d3e80d00d00d80d881,0xd380d175c9afda5c00d3a5c00d00d1c,0xd8c5c80d7fd33d0d8884c5c9b00d8b0,0xb39d0d755cd0dc7dd0d8a8aeb5c9c5cd,0xec5cd0d8cc5cd0dbc5c8a8d0d4b4c5cb,0xafc7dea5c8ab95c8a8a2c5c8ac7d8a8a,0x8c2c33f9f88b5c5cc7d30d8a88a3d0d6,0x5c5fd4affa5c2a2a3c5cd0d81d5c80d,0xc5fd4d5c2a2a2b7b6c5c0a5275c855c2,0x4a5c2ac95c2a2afb5c2a5fd2a2a885d5,0xb7c5c5fd0a2a9b2a38d5c9c4cf24c5fd,0x990d8990d1e8990d8900d29da29894b1,0x8990d8990d8971d899d5c4c5c03990d8,0x5cf3d395cf3d71d8971d8971d898990d,0x5c5c5c3b5c071d4a897a89bd3cf63c0b,0xd5b0e20d90d89cd5c00d29da29898ad,0xd20d20dad5c6c5c1510d955c10d073c1,0xd495c5b4e20dfd5c10ded5c10ddd5c10,0xc4b5c120dfb20dcb20df2f533c5a5c72,0x4a4aeb538a8929398a4a7b70b9d5c7c5,0x894a893b3894a897b78bd94a3b35b5c6,0xd9fb7a898c5c64a89eb5298bd94a394a,0x5c6eb539898929894a3b3d94a7b7d94a,0xdd9d920dd92a53ad94b5d98bd94a899c,0x9390e893939dbac5c23961dd961dd961,0x9894a398bd989bc5cfb09cb893989398,0x894a894ad989896b5c64a8bd90e89398,0xc5c64a8bd9d9898a89893989894a4a39,0x9f7d89f7dd95c8971d595cf7dd98989c,0xd98971d71dd9273c89790cc23c8971dd,0xe890e5cd97a8971d89dc5c7b5c671d8b,0x8bd989ec5c64a1e898ad98939d94a390,0x373cd982d0ed98bd91e5c8ae8f398939,0xcd93e5cd92e5c0ed99bfc5c25d972fd9,0x82d695c82d0e5cd961dd961dd961d4e5,0xf0d5c8b5c282d3ad94ad9d23c72fe95c,0x45405ccc4c3539eb5295557b75bd5c72,0x539eb55898910d5357b753bcd5c39b5c,0x4b5398989295e5c37b75eb5891d5c429,0x5c1e5d989892d5c094aeb5898bd9253c,0xa3b7b4d5c57999dc4c54b520d52a3a6e,0x2a55d910d2a432a10d2a5d92a10d2a53,0x3bed5c5ab5c45ec4c54b520d5557e5c5,0xe5c520d5d5c455d920d4b52a5520d555,0xd353c54b5d986e5c10dd98e5c2a53a4,0x4395d961d52a554b5d910d6d5c48bd91,0x4b520d4b55539eb529537b75d96b7d5c,0x92b129a9051d2929ab0d920d8d5c44b5,0x398abe5c2b66092b689e5c60d2929192,0xa59b41b9e5c30d8ab0d19cb59216f0a9,0x8bfb49790bae5c0a55191d4c55822a10,0xc1194949e949beda90149da294949ab0,0xe5c2b6a55c609ee5c2b649de5c60d1b5,0x5c219605cb95909f8ad07b2b93916f8f,0x4795792f5c798b7958b792bde5c30d2b,0x69a9069bb0a91f5c490a54190b5826b1,0xdde5cf2d9e5c1b69a9069ba0a901d8b,0xce9e913f5c3b5c59e9cd3cf2d9adf2d4,0xdae5c0eca11a5f5caa6b1aa33d1494f5,0x3f5c4b5c0ae9453c33daad33d41d1a72,0x5b5c6595969591959690bbb359659659,0xc09cb8b69693b8b60919a92bb9596919,0x59631d2b82b90a2f96919b99a196bee5,0x69596b5c659695969596959659696959,0x901d92dbe5c69594bbba9a969eb2b6b9,0x3c6992d01d01dbad92d2fe5cbba90a9a,0xc8b67f5ce901d7b5c01db992d6992de2,0xb912d21f5c9f5c595926959b9096b0f5,0x91d12dce5c7f5cb912d2f9af5cb912d2,0x191943f5c8b5cab59f23c12dcad12d1a,0x596969e926f3cf5c40a40e0a4485bf5c,0x910a3b4f5c199b5c4b55c7af5d4c19ab,0x4b9553c2f5c09df5c199b09fb698b791,0xa206c40a0a88ff5c0a4ff5c4ef5c0a0a,0x43b5f5c0aab5c40a6d4c31db9033cca2,0x653c2106c4306c0a0a4033c0a791006c,0x60de900d1e2c8b69690c0b6931d0a792,0x606c690e59bb3598406c00d295b1960d,0xb406c8a30d8a1930d30d598a19f6901d,0x99d4c0e0a2ab93bca2ab90a2a29f3b91,0x95959bb3806ce91959590b506c2a57b1,0x6c595969bb5c095959906c5a59593b6,0xcb5c0959195959e9593b06cb9195959a,0x75c6960de9fb69ab69690b6959b95baa,0x590e695919591959c06c69db5c069197,0xa06cb92a2eb969eb5c09591959695969,0x52de0d3b9c06cfb5c2b919334cb90a0a,0xdcd4c69694e2c3d06c52d190e11dbd4c,0x52d016c88e06c0e690c5c05a19596952,0xd8b6900d1e2c52d52d0b6919b919d55c,0x8116c1c5c494f5c19e55c5e2c60de960,0x1d8a19f8416c6959065c5969316c6959,0x2c5c30d9f5c19a05c6e2c30d5930d690,0xa2a29f88716c19b9190a0ab9193b116c,0x2b216c3c5c790a19ed4c0a31db9e06cc,0xc0cb8b698b698b1e698b696be96b0b69,0xb691b69698b698b698b691b69a16c4c5,0x695a69cf2c39ff2d116cf2d406c1b691,0xddbe9db0b698b16c5c5c385c001d30d,0xc5c10aaaaafaa8e2caa216c0eca8b690,0x6c4ecae16caad16caa33d6bcacab16c6,0x85c1ca0acacbca4bf3cd33dc06c33d50,0x3990c01d8b6919990c01d0ba16c7c5c4,0x98c5c68b6969b90b69b99a5969698bbb,0x69bb3026c9e2c6919ab316c69b9695a6,0x1d1eb969b969699c5c669a0d5969690b,0xc5c29b31db931db912db9b9ca831d0a3,0x969698a6369b96969598a69cb59a16ca,0x990c01d59990c1b698b6959698b69bab,0xd01d92d606cb96969cc5c66969b9b969,0x2c69990c6901d01db9416c69990c6901,0x91b69dc5c585c61b69b96901d01db9ae,0xcbe2c59bb516c9a59699a9a126cb95a6,0xb98ab959b9695969b969ec5c62e69326,0x16cfc5c20ab9dbdb949fb9616c0eb969,0x1db931db931d526cb9426cb912d0eb9b,0x930db92bddbd12ddbd12d706c126cb93,0xc16cdbd0d5c685c26b0ab]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := decSt W_tab 288 [0x90903af0f08,0xa2a247e9f0ec9,0x90957af4646,0x90903af0ee5,0x736e4f0a26e,0x736e4f0a268,0x7373e9f0ec9,0x795652f0ec9,0x736e4f0a245,0xbd3d0baf0ec9,0x90903af0ec9,0x73a19197f49,0x9076b197f49,0x4d1197f49,0x90925dc4e4d,0x73a72bf16a9,0x75d57d816a9,0xbd3d0e8816a9,0x90903b04ef0,0x90903b04eba,0x9043858ce0a,0x300f504e49,0x9043858914a,0x90457ac4e4a,0x1d27cbf1349,0x1f561d81349,0x6c20d6581349,0x9090411c362,0x808039e02,0x736e6581469,0x90903b04e97,0x909042b1362,0x73753fbce49,0x66a11c249,0x73705ac4e88,0x19e58ae89,0x795654c2762,0x73705ac4e65,0x736e65869e9,0x7377075ce49]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelNA s15_T 7 s15_d_7_5 := levelStepA_fast (nl := 1430) (nx := s15_x_6) (decHints s15_P 757 [0x9b91b2ab9716c32a596969e91919b9b9,0xa816c19aa626cb9ca2a0eb9aa885c43b,0xb697b695a691d5c40b69592e69de2c3a,0x5c092e69ee2c69916c69596969db3693,0xaab90a0ab9b9aab9726c2a0eb969692d,0xa1eb9aab90a0a0eb9aa3d5c40a0aaab9,0xca2a0a0e2ab9b9aa985c4b9b9aab91b2,0xaa5bd16c2a2a431e4c2a826cb92a3bca,0xca5d5c46931db9cab92aaa0a6bcab9aa,0xd5c469b9aa4eb9aab92ab90ab9526cca,0xe16c7d5c49b31db931d2ab90a1eb9aa6,0xaca2a626c0aab596969db3b9190ab9b9,0x1d1a41d11a41ddb6b1b9ca8d5c40eb9c,0x40da900a9a16c9d5c2041d1a41d1e1a4,0x73c40dfe2c40d1a1aab91d926c40df3d,0xda26c40d9b1a1a41db16cad5c2140d4,0xfcd9b1a9b1a1a41d1a41d1a9b1ab26c4,0xab0c16c3f5cbd5ca85c21a12b040dced,0xc494f5ccd5c46b149a9010e2b2944f11,0x49d26cdb494933de8d11c26c6b1e1926,0xc4149db49e26c61f5e1bbd16c4972d41,0xcfd5c41b5b40d5b82e1b26c495f5ced5,0xb0599932020959427eb09b674941de16,0xc99fb0470d43b0eb6773b0c9f26c1923,0x59b85c590925922006591e2b643b0026,0x222133c1a91d221a91d91d71f0dd7e20,0x6c591e2b6129b1a126c7f5c0e5cc85c6,0x22b620326cd85c136c092201dd620003,0xc1e5c42212d07b212d0f2c39236cded2,0x82d82d12d65d22f982d1e2926c30d9f5,0x222336c1e24b426c82d82d421a91d91d,0x26c1f5caf5c3e5c421a91d82d436c81f,0x1a1a526c4e5c403b42d3beb4e2336c2b,0x5cf85c2417db63b0fb4422117996cdbb,0x9421e41114422114422116cd994213bf,0x85d9b41797474442211285c536c095c9,0x7b7db63b0fb447b721626c5797152211,0x979991f5236c29cf5c993529299907f,0x6f5cdf5c5e5c06199b3b0fb43b01f2c,0xcef5c195c41221122110a58b5412e43b,0x95c544111221122118b544413e421636,0x6cde215ff5c5412155414422118736c2,0x5d26c49826c2a3a52272db493a53a593,0x853c2a36c64f144336c1179006c58e15,0x55a36c5799b4212f5c106c7e5c412791,0x1e44be26c206c55999e4c17f5821a144,0x21b36c306c8e5c09122112123a527f]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2)) ++ (s15_d_7_3 ++ (s15_d_7_4 ++ s15_d_7_5)))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append (LevelNA_append s15_l_7_0 (LevelNA_append s15_l_7_1 s15_l_7_2)) (LevelNA_append s15_l_7_3 (LevelNA_append s15_l_7_4 s15_l_7_5)))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1240 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 288 [0x909abb0c762,0x140cb0c034762,0xa2a2426582553,0xa2a2426581473,0x90903b05873,0xa315e39b04e53,0x90f6bf04e53,0x185cdc03b04e53,0xa2a3f5e904e53,0x3ee194c3b04e53,0x90903b06167,0x90906881d6d,0xa2a2426581d6a,0x90438581d6a,0xa2a2426581d69,0x736e6581d69,0xa2a4760f0c362,0xa5735f3c0c362,0x90903c0df82,0x1e71d0c3c0c362,0x909048f0f62,0x90903da1362,0xa315e39c0c362,0x90f6c00c362,0x185cdc03c0c362,0xa2a3f5ea0c362,0x3ee194c3c0c362,0x90903c0c246,0x909190bce4d,0xa2a2438dbce4a,0x9044adbce4a,0xa2a2438dbce49,0x736f8dbce49,0x1e71d1191bc762,0x909e77dc762,0x9098af14762,0x909591bc646,0x96451404e4a,0xa2a843f404e49,0x796ff404e49,0xa2a2467d84e5a,0x90903ea8762,0x90977024762,0x90903b04e98,0xb60962034762,0xa2a242658147a,0x9310f404e5a,0xa2a242678f25a,0x90f6bf04e5a,0x37e4f1c04e5a,0x90903b04e8f,0x90903b06947,0xa2a2426582546,0x90903af2546,0x9090688254d,0x9043858254a,0x736e6582549,0x1e723417d34762,0x965ef934762,0x6355934762,0x96c57d34646,0x96c57d5ce4d,0xa99e2cdb04e49,0x76f58db04e49,0xa2a24265814e6,0xa2a243ffa4e4b,0x90903c71762,0xa2a65d0104e4b,0x9093e0e4762,0xa2a24265814b8,0xa964829b04e4b,0x4d84ce03476b,0xa2a4760e04e4b,0xa2a24269da64b,0xa5735f3b04e4b,0xa2a242678f24b,0x1e71d0c3b04e4b,0x1b0e37b04e4b,0xa315e39b04e4b,0x90f6bf04e4b,0x185cdc03b04e4b,0x15a641b04e4b,0xa2a3f5e904e4b,0x7521e904e4b,0x3ee194c3b04e4b,0xa2a242658147b,0x90903b04e5b,0x90903b05867,0xa2a2426581466,0x90903af1466,0x9090688146d,0xa2a242658146a,0x9043858146a,0xa2a2426581469,0x736e6581469,0x573567e300c762,0x57358fd3834762,0x57356e30334762,0x4d84d3b54762,0x90a028b4762,0x4d84ce034646,0x4d84ce05ce4d,0x4d84c9c04e4a,0x4d832fb04e49,0xa2a4760e04e69,0x90903b04e69,0x1e71d0e300c762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 1240) (nx := s15_x_7) (decHints s15_P 4430 [0x2bc96b71e1932930cb343d0343d01919,0x863d3e01919a3d300405cd0803b5e01e,0x96b75e6b74c3d474d444b3d432311919,0x42211191984d3648b442444fb1e41111,0x9299935d3819236633b036639b09191e,0x9319319504d293799352937b777b7759,0x5999299914d3819b3d43370d329374d9,0xd993594d29379935292937777b77b77,0x99e0da4de0d34e0d53e0d3293c3d73de,0x4d298d3d29e0de0d3e0d3e0d3b4d9929,0x928d588d4d29e0d3dfd99e0d3845d582,0x5929bb3915966591959db6659009290c,0x55959838d5929591959e9d3d726d5999,0xd29029c92958d595943d5936d5959efd,0x9597cd0e292bc1d50d150d50d2965950,0x598868d43d2950de959e9e929c1d13d2,0x11dc9888cd5943d2950de944d2950d29,0x29511d02d4411d1949194411d49a9000,0x294b38d43d11d1911d11d7823f99824d,0x9b09eb0a988ffd43d11d88d11d5933f5,0xda0d1945d55799a0d52453b60900f55,0x3b556d5ccda0d55559548d10f5bcd29a,0x599906d5bb39665919591945966593b0,0xd5998d595595943d5929595919597dcd,0x334a333a3d3334e7377737759b8d59a8,0xcd291e37798d588d294b36d293e384d3,0x3d2943d43d29e92929c929029d8d588e,0xda2960dda60d160d60d29a960d029294,0x2960d297292bccd60de960de9dad4d29,0x596b7ab09590919db688876d60de9ecd,0x4dbb3925966590909590a92dd51dd29,0x94b76d59c8d595956d598fd5959e4d59,0x30da9593dd59865d0e59b0d59095965,0x59b0dbb94d0b8fd2bb0db0d230d30d59,0xd5966db0d30d59759ffd8fd30d5930d,0x52956b775995dd5791919487bfcd8fd3,0x8d0a5528d550a54450a7958263d156dd,0x50a86d55f8d5456be8d0a55b8d59cd57,0xa53a59b3a0af90a2503d0a1557dd593d,0xdd93d0a0ad8d50a5756b58d93d1e9b3,0x7c9cb33c9cb30e6b709ddb3319193b1b,0xd51d3193843f39896d51d51d319d3073,0x93649d5b33a90e6b739d39331919889d,0xbdd319339add393951d393d6d767c6d3,0xd58dddf60c43e33e193e30e19cdd3939,0x31919fdd588a9df60c3319193399d589,0x8f6d747875d348e6d33231196b78b9d3,0xd099b09ae788807d3193398c9d54d51d,0x98b40e3b0095b092349d093b03c6,0x939e7e0d722093b00090963f3772093b,0xd094b0494b798e6d3d6d319d385d73f1,0xaf79a3f377870f7983f49798f9d496e9,0x94b193950d70e39bb39c3f798895d49c,0x1f9d76780f39396639009390c9ddd4b1,0x93951d391ad39398d3f393980ad3951d,0x50d51d51d39c1d0e398b2bc1d50d27d3,0xc1d639c6f3908bc951dbb79d50d3990f,0xd392ad2bc1d3939883ed51d51d13960f,0x6d702d02d51d11d02d88b0f3951dcbc1,0xf4902da900c9c951d54d19d0f19bbeb9,0x93ad51d51d6b0ad51d747e0f4902d483,0x1f19d2d7d2da0d5884ad4b02d37d02d3,0x470f79d2d6097d2d70909d2d0a9c9d50,0x67dd2d6edd2d5ed39470c2ed8857d51d,0x9390a94b194b1999dcb73939bb39888,0xed393951d3951dcb76721f3939493f62,0x4f2e1931e193193904f3931f397ed395,0x5f5b1add5f33a3f33363f3335a4e3191,0x1d02e51d88888edd5f1e37194b7b37dd,0xa9d60dbdd60d1eda60dda60d2e51dc95,0xddada751d4b67d1da95ddaa9da0dacb,0xcb772b639625d6b7398887addada8ed6,0x909390a9edd3930d3939bb39a7d39aed,0x95b7ad395ad393987d399fd2b3f66fb0,0x2bb0db0dbed398e6ffb0939639d6f0e3,0x39a9b0dbb53f30d29d30d39b0d39b0d,0xd3924f2bb0dcb7394ad9fd2391edb0d,0xad51d779b43a48aad56b73a89ba5d8bb,0xac3f793a823a1bbfdd59b3a3a0a5398c,0x3a3a8b05d3a9ed3a2b9b47dafd4ed443,0xb1e3a9b3a0a88dafafd3a3a43a844f9b,0x73a7b27dafdf93a20e3a13acdd0ab6d9,0x7ded133134b2b15dafd3a3a6ad9b3a3a,0x3a90ea74707f13481f13320c9113336b,0x6a09096a099b3b032e72b5e71191f313,0x7f3776a098b40e3b000093b0095b0923,0xf136a3864f193032e72b4e7221e3b001,0xd074f3776a0066a3b0001b1d1e0c9181,0x2e5a1e35a3e3194e3b1f1a1f084f79b1,0xc1fbb335a5a33cb38bbb3374f33317f3,0x30d00039b0d064d039b0d003b085e088,0xd1e0c1f8ab0d8bab000a1f00091f8a00,0x2a3a0a13a11a907714140c9fad3718ee,0x13a1eed3a194f3a17b441b1f13a821e1,0xe1d13a3a1e1d13a7b41d13a3a4111fed,0xa3ac91f93a23ae1de1d10b2a3a3a9b3a,0x3769923b01e09ead1a3a3ae1d1dad2a3,0x323b0390bdfb09202266cb7002fb095b,0xbd3fb093b0331bd35b3190c73639335d,0x90c3bd08b428a4f19cb73b00c9190c22,0xf2d4f09c4f0b4f394bd3e1f30fd23b01,0xeb0002296a009ab0800d90c03929f1,0xb40f4f0c9ab0073b2e00909202f6a03b,0x9eaf099b0937f203b1e08812f296a08,0x222093b0022093b00d2d9947f009095b,0x522093b008805fab09092093b0000909,0xb441944415f23b017464432f423b0139,0x20910883fd396478b4098b44fb444108,0xa9faf332f4222b11bd36eb60928b1e4,0x9222952f7991e20b242f1e7eb66ab3b,0x62303342f7663a93315f2096a0094b9b,0x97bd26662f06bd3b5d345f2b6680a966,0x3b002e3734202f12bd321957f32199b0,0x5b093bd00092255f3332267f233663,0x1e8000267f6680022976800392b1003b,0x2096a0090fd209abd26800884fd2902b,0xd3922b1e80a9666220a9766220a93952,0x71e095b0e099b2b6092b6622cbd088b7,0x5f093b002209b0d093b003bab0909209,0x2093b008882f7b7092093b0000909224,0x905f9912f29eb99e1f39337764e76772,0x7d39589294fd3929d93b5d3933b33fd3,0xb095b36fd577f39ebd29a2f382f7b77b,0xde94bd30bd19193356095b33a9731939,0xfbd32b2b8bdb936bd9a33bb2e33b4b1f,0x695abb32cd31cdbb33bf33193d5d6988,0x9bd69bb352f9a3333bf35fb95bd692fd,0xcd6975f69a2f392f1b73d7d9a69693bf,0xa290da0da2b1000c4f9e0ab000e7db93,0xd004b1bebd290070cbd0040d2b62f00d,0xe09d4f1e2b662b662b66766676685f40,0x7ffb09097800220022003904d20e3b00,0x3a23a53a537f212f1fbe24222004b1b7,0xf1a4b1b6fd52272abd227bd221a290c2,0x9207b23131f0d3336b7b2f233232285,0x666a3be72232a5f3374787f23495f236,0x6a6aa9a906ac9a966695f23380c1c193,0x66a35e7b7f20bf3b66a7fa9b5f3775e6,0x89c1c66d7fa9c7f377666aa96661bf36,0xbae90c335a35a39acbba339a3e3196e3,0x82bf339a59c2fba3373333bb5f33599a,0xda0dadaa90c9a9ec1ca9000a90a90a90,0xba7f0ea90a5f00da9a960da9a90dada0,0x1c3728fc1c0ea90c2f00ddada70a9a93,0xb11b1822af90a23a2277242463b0a91d,0x4bf23a2821b2bf3a442b7f28222f90c1,0x820b2a23a21e3af9f93d1cf9422241d2,0x2f2a3a3a72f9f9e1d1b10e82f9f90af9,0x3995d1c70d334d1c29330e820d1c41dd,0x7d1c29339937929292e3599929996d1c,0xbd1c99a4de0d99888d1c81d6d1c39b79,0x8fd1c4e5f770d25bf1e5f79cd1c3773d,0x3c3dbe1c74dae1c3e0d14d3888888888,0x1d75dfe1c3ee1c3de1c33ce1c3faf387,0xc81d1975d773f62f1c091f1c00f1c1b8,0x1c81d88bf1c3af1c388885f1c81d83f1,0xc12979999296a0b1d1998d1c298888ef,0x1d429770d229798502c29402c5bf3302,0xb1d002d2949802c2929702c292949b,0x2c1e0902c1491e0eb1e012900ab0b1d,0x2c13e088b02c2900ab070803b00b1d0a,0x9112c2fb0999d1c99012c0b21f02c3e0,0x96aa9ad1c592229212c99991e20b2229,0x170d312c70d370d2cb79999b4d112c29,0x888512c47770d412c7970dc0d70d870d,0x117e0d74423132211cd1c3912c70d70d,0x1c6b77442211b12c3a12c79774477441,0x9b1de0da90005bf7bfe9fb00302cc9de,0xd7970d28022c0eb1df12c131378d12c9,0x22c1919388622cb1d88322c4cd9bf4c0,0x3c22c433b22c1e37363b0a9319a22c39,0xd3b0a9ee1c1922fbf333e22c22ebf32,0x132c70d9942fe0d6670d032c70deb667,0x2c4332c790e70dc0d70d170d0cf23237,0xfe1c3796b73719193832c70d70d88843,0x3a32c70d33932c4933433373735926b1,0xe0d221175d8b79b32c4933379fb49494,0x93442188c32c42424141143773d49944,0x7483cf32313e0d3312c223b402c1e5f1,0xf5f388cf47cf29bf4185cf10cf3f12c3,0x502cc93f1c59a42c4942c2acf106f3,0x70d29d3d6670db42c70deb6670d00929,0x70dc42c2b1d215cf70d370debf1cb799,0x8f70d70db1d88f42c4bcf7970d1f7f49,0x52c29a02c0602c29c914f1c6bf50d290,0x2cb1d11c1d170d292b1c1d13d29670d3,0x2c2b1752c498552cb1d116cf14970d45,0x915f1c49d52c10df70db1d188fcf2985,0x1552c2143449022c79944124da900c9c,0xb1d16f1c1e1c29442181df494242b1d4,0xd1742902d229b1d102dc4d29c0d229c9,0x2df28bc42cb1db1d19bf449c0d28bfb1,0x1c79662c438f2b1d188262c29162c294,0x79762c3427272566809767090920a97f,0x1c7922249962c59b422fb49862c26b12,0xd45d56412c70d276779249a9798f1c2e,0xb270d286df24cd4970d25df752d2d5d2,0xc268f4988172c5adf79f7f70d2887df4,0xd79944206d620920a99f1c5978f2572,0x919934499442188bdf424b1d41414347,0xcf799999512c9929993e1c7b77999929,0x19d72c4c72c9b79edf29ddf9b7929298,0xadfd7b73a3b6ab09f72c03bc929e72c8,0x2c794b9b322c29a12c3a5993a9929993,0x7b7995badf79162c49797bf42c297bc3,0x4e1c3347e7477682c7988382c298888f,0xcf3abf34a612c05f99b02c29eb99af1c,0x7b775b172c52b1df297bccf297be7f31,0x19319c82c993b82c58898f29782c388f,0xe9bf1c35e1c191934d82c6b332317733,0x7b2cf33632c3bbf1e3e0d335922fc02c,0x2c3f1de0d331938888e82c3dbdb7b18f,0xd9a712c5bd3b4b702c1bf1d38492c339,0xb3b3b28ff1d8bdcff1db12c33352f3f1,0x9c910298888c8ff1d782c36bddf734b8,0x9ef1c7e1c60d2b1b1d11b1db1d1b1d12,0xf1496bfbf1da1da29dad4d29a9812c02,0x92c183b6b4b98f29382c2971168f49ac,0xa9ff1c59e92c42221237ab0922b6eb6d,0x22270d2270d22270d2e4d6670d090920,0xd270d270d092670d22bcb3b482c278f,0xa9e5d002c8e1c30d7d1c0a2c22f92c27,0x2ccbfe5d2b0d2b0de5db0dbb94d0802c,0xd7b3bb8fb0d8bedf7238f2e5d942c2b3,0x1102c7924149b474447741a2c2c92ce5,0x9b4473a7921d8f59b4241149b4445221,0x202c9e1c0a7924a2c43a2c142a2c9b47,0xdbf13a23a13a28d5f9912c22e02c6b11,0x92c18b3bb82c5682c79749b08f1832c2,0x5a2c3923cb3c911131933137331a2c2d,0x37333188a2c133307737a2c3e946a2c1,0xba2c339426aa2c30923a939139319332,0x1bb3933921cb73939232392ca2c33776,0x776ea2c1394da2c1396180109110c91e,0xfa111c1d139391139c1d113921fa2ccb,0x1d39611b2c110b2c101c93e150d1112b,0xb2c099b3b03be71e13b2c39112b2cfac,0xb42b68b400093b0095b8b43aa2c09094,0x9b12c3e3198e3241e3b005b2c3774098,0x373335b2c3b9b9335a3b9380c1bfa2cb,0xdac9107e1338b2cb97b2cb96b2c380c3,0xddada719b102e160d111ca2c81da11e,0x39b0d39b0d09267e21e19b2c40d6b2c0,0xab0dcb72027b2e230d2229a2c8a2b0d2,0xa4221122113a5ae41e29b2c480c7b2c8,0x94422118b2c2a3a57444244414111440,0x3e03d12c00030e9e91bb002bc9c98c91,0xb0eb0c93bc93b73bb2c000e9ab2cbb05,0x33e12c99300039909d33457bfeb66a3,0xeb2c996a0db2c02943d043d0cb2c36a3,0x2c3cb2c12c2c51c2c043d00c2c3fb2c3,0xd20c91c95c2c1e11e1934c2c13c2cf1,0xc2c1197c2ca90ab440c91fb46c2c1e9f,0x1188]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 288 [0x15a7e01f1f62,0x909a1b94762,0xa2a47a80ec762,0x9094adec762,0x9766f0034762,0xa2a4760e04e47,0x9092300c767,0x9092300c646,0x90903b04e8c,0x92772e04e4a,0xa2a4760e04e49,0x75a20e04e49,0x909ad1d4762,0x11af352034762,0x90f6bf08c22,0x90903b08c27,0x90906cda64d,0x904389da64a,0x736e69da649,0x90903b04e83,0x1e71f8d3834762,0x96121634762,0xa5735f3b04e47,0x93113834767,0x93113834646,0x9311385ce4d,0xa5735f3b04e49,0x3448b3b04e49,0x9094db7c762,0x808451762,0x886bbc762,0x1b0fd6036382,0xa315e39b06b82,0x90f6bf06b82,0x185cdc03b06b82,0xa2a3f5e906b82,0x3ee194c3b06b82,0x90903b06b87,0x90906a8f24d,0xa2a242678f24a,0x9043878f24a,0xa2a242678f249,0x736e678f249,0x1e71d0c3b04e54,0x90903b04e54,0x1b0fd6034774,0x808034774,0x1e71d730334762,0x1b0fdbb54762,0x15b7e4a34762,0x1b0e4fe24762,0x9096758c762,0x1e71d0c3b04e47,0x1b0fd6034767,0x1b0fd6034646,0x1b0fd605ce4d,0x1b0fd1c04e4a,0x1b0e37b04e49,0x90903b04e8e,0x90903b04e67,0x15a7e5b91362,0x90f84224762,0x91ddac34762,0x1b40c34762,0xa315e39b04e47,0x90f70334767,0xa315e39b04e46,0x90f70334646,0xa315e39b04e49,0xe70f9b04e49,0x90f6bf04e67,0x90f6bf09ac2,0x133fe8a362,0x90f82b5c762,0xce8b5c762,0x90f6bf04e47,0x80db54767,0x90f6bf04e46,0x80db54646,0x803c04e58,0x90f6bf04e49,0xcd1f04e49,0x185cdc03b04e70,0x90903b04e70,0x185cdc03b0d662,0x9096b9e4762,0x185cdc03b04e47,0x15a7e0034767,0x185cdc03b04e46,0x15a7e0034646,0x15a7dbc04e4a,0x15a641b04e49,0x90903b04e72,0xaf5ca3be24762,0xa5c9e01e24762,0x935e1b34762,0x9190c934762,0x9190ca8cb62,0x816441362,0x37e509f24762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 1240) (nx := s15_x_7) (decHints s15_P 4373 [0x111d000ac2c018022c000db2c096d11d,0x11d8cc2c3e0eb0eb00bc2c4e0eb05c2c,0x970e3b00a0c08ddbb00fc2c11e0ec2c,0x99b095b09226a09095b099b3b002209,0x21e3b002d2ce980d2c098b40e3b00009,0x6a3e0eb02bc98c9eb0e95a2c053e9e92,0x7bf4b0143f54d2c00bb0e93d2c3e06a0,0x6c2c1796a0c9e98b4b016a2c1796a075,0x6a3b0bc2c00153d053d0195d2ceb0c91,0x9d2c7953d08d2ce97d2c56a00666d2c,0xc4cd2c449bf40001054d11dbd2c1ad2c,0xe026f11d816f648b2e4000441e074dd2,0x337a7a33313a93003737003cb3191e41,0xf5392bcc2c7a7a333abf3897373bab2c,0x90d35e2c89734e2c7a333881e2c7a316,0x91d2c89f8f3e7a7c2c390d37a336e2c3,0x897a7a39f3cb390d8909f892b3d2c4a8,0x5ae91e2bc91e2bc90e19889e2c898e2c,0xe9ec2c5ae90e5adb3bbf3bb330c2cdb3,0x939f3c9198b6926f698d2ce99a692d2c,0x803b0eb00ab0070008849f695ae95ae,0x2cbb1e05a08a2c622c0005a09dde9400,0x1f2c5e08fe2c1e05ae95b1e2cab7e08c,0x9a2ccbf001c2c0064d029d30d003b080,0xf30d5b19fab000ad2c1e0e8f30d064d0,0x900014140c9c914f2c193182f2c1e049,0x1bd2c14d2c82fc2c3e10a111dbf3a51a,0xe1d16f2c15f2c11bfe2c11bae2c17b44,0xa5bbb2ce1de1d1b6d0a41d17f2c7b411,0x1f91a21a0ee1d141d0a1e1d141d1a3a1,0x9193f2c1a0f2c1ae1d1ee2c0a6b29fc9,0x2e2bc93e193b22c309738f2c030a0c01,0xaf2c308b409f2c0c9ab00093b2e00909,0xc44c22c435b311919bf2c203b1e01919,0x364098b4098b44fb1e410099e6b74cf2,0x680050de9c1d008b1e4209101919df2c,0xcfb6680002ab668001003b005b092ebf,0x333af2cae373ff2c2680050dbb009ef2,0x1934a8989680cef2c4a3b334a1e3df2c,0x9da7e0ab2e0203cd9103c4a003c3b1e3,0xbeb00060dbb060d0100040dfbf0060de,0x62b6662b1e6303c40d0060dbb00003c5,0x20e3b00e09220030d59b0d0e2b662b6,0x8e242e20030d590909103c8adb800220,0xc2220a20a0abf2c212222aa80c0a9b3a,0x6dcb7322303c1a0a0a22203c7b192ff2,0x63a9a939d33439032c8db67806ac9a9c,0xceb6666aa9666403c3666a33132ceb66,0x3403c2903c566803ca9703c3603c3503,0x92207b2f0d1f0d1e193b03c2a03c0cf,0x19f03c646e03c2f0d4d03c2f0d6c03c2,0x2c7975032c3b666aa9add522f0d2013c,0x9666d03c279e03c113c8b3b666a7b233,0x13c51e6db6db6666aa9a98213c06ac9a,0x3319813c2713c3b66613ca9513ca0d4,0x3c3933b5d39332a0c33236637376633b,0xc3939913c3395393929393331cf73760,0xa3390d3b13c34acb734a39390d333a13,0xa394a90d2a0c4a397a4a4a394af03c34,0x394a39d13c90dc13c31934a39413c4a4,0xbd9a33a0c199b091e9b092e198e13c4a,0x3a0c9a8bbba9acbba3632c33703c9a36,0x23cbac13c319199a59513c9a9a599aba,0x90c9a9000a90a90a908123c9a599a590,0xca2c732ca9a9803ca9a962f0bdd60da,0xb913ceb0a9a9613c0ea90013c60d060d,0x920a9523c19328323c0ea90023c60d2,0x80c1b1820a222832cf9526624246623c,0xc2723c2820b1be13c442813c2f981e2d,0x241dd80ccdd0af9f9422923c241d2823,0x91b10e8220a241d0af9f9903cf9f97bd,0xd019190e8246f41d223c0a3ba13c192f,0x23c2e02e2bc94e193493073a23c03353,0x1919c23c300ab053d068003b00053d0b,0x3c004e193932c303e23c1919d23c13e0,0x988233c0133c01919033c36a005d2cf2,0x9533c3666aa96663e193a32c663a9191,0x13e193e4323119198733c66633ca9191,0x967fddd39591e422111919933c35e411,0x59ab66591959db6659009bb0059cb355,0x3d5959b33c4a33c795914b2211595919,0x53d179d50de9c1d50d50de9c33c59595,0x650d5950de9b23c050d8c9114959d33c,0x43cfa1f33c49e33c11150d159e9e916,0x9d02d49243c1143c5953d150de950de9,0x33c214194411d6a1b4900049fb456b18,0xb00cba96b32559b442111d4959f4241e,0x3c26b142443c2a0ddb6682b66799b09e,0x9a945299d395922249a0d79542fb4954,0x59643c42453d41141944596659096a05,0x33c3e3533c4a1e32bc23cce373442159,0x743c36f1e3193643c559f53bb33c36f9,0x1153d53d18c953dc910e9153da43c588,0xd0e914900d55fa9d60de9da60d60de91,0x43c5b19116b160d160de9633ca960d60,0x920919db635d43c18b43c60de960de97,0x659090920059a9592edd3959422129b0,0x926592592b43c5959843c22592225926,0x9b0d30d30d5922f43c259259e43c30d0,0x233c030d30da9592b32c8a56f53f30d5,0xd5930d59943c8a192256f230d230d59,0x924147919194f2f9b43469f2c43c56f3,0x9542411444733c2792333c1791479557,0xa50a7924140a9b440a253c799b4210a7,0x90a0a225bd23c0a6b112a22a1fdd0a53,0xe0a79a43c51944bc33c10a20a1833cf,0xde0d19fd1c43cf221175d1969f2d43c1,0x188353c4224141431e44cf43cf2211b9,0x1947eb6653c092029c9185dae1c73442,0x3c2c34473d99b2f322ded3110ed3e0d3,0x3b53c994a53c2953c418753c143a03c3,0x1163ce0d063c4f53c2e53c1d53c3c53c,0x4244244411e41114e0d4221144cf4221,0x563c1be1ce0d1e42211463ce0d8263c4,0xc418763c14e0db03c24c2c1473d663c2,0x4f63c2e63c1d63ce0d8b63c4a63c2963,0x19f0d21763c1753c5cf3173cf0d2073c,0x3c1f0d61801091273c120c922e159f0d,0xf6d50d11f0d218573c646473c1f0d437,0xcb50d1e1863c1853c116cf1f0d773c11,0x73c61a73c11973c101c91873c2e150d1,0x2211130f11d1e1e73cf0d11d73c50d8b,0x1144194225c2c114f73c44963c4953c4,0x3c11d8083c4c9c9194422e4fb4873c21,0x14a63c2a53c3e2ea1c9da0d1e4221128,0x64249b1273c21483c2383c21222192ea,0x3b0040fa0d241e2883c1783ca0d8583c,0xc03c0909e03c099b3b0047cf2090970e,0x983c409099b2b68b400093b0095b8b42,0x4433f0d3c83c3319241e3b00b83ca0d8,0x7376b453c337be7f33d9308d33443737,0x333888d83c3392b583c16f293bb73c33,0x2c3593cd97493c73393cd93293c3193c,0x8d183cd908d5b573cd9933c33f03c37c,0x3c31934ad9a83cd9d9683cd909fd97a0,0xf4e19a93cd9993cd9893cd9793c08d69,0x7b5b6b553c37b2cf3b9318d79f1e1979,0xcb926fb95a18d283cb918d5b673cb933,0x9c93c18d693c319199ab9b83cb9b9783,0xd07d60dc9108e1f93cb9e93cb9d93cb,0x60d1013c60d11e63c1e53c11acf1a5f4,0xc40dc93c60d8bd83c1919b1011883c11,0x2942c291ff80c17d30d09268e21e10a3,0x192027b2e230d2e8f30d22f63c2f53c2,0x1e4191e41e20a3cf80cd93c30d8be83c,0x1221144073c4063c42211d9d0a192e41,0x3e42211e93c0a8bf83c1944424441411,0xc4221150f0a1944648b404fb4f2f4477,0xa8b093c194421e4111440a422114a42,0x9b667800c9a91a3c4b1999442211f93c,0xa93beb1e800a93926d99439b42c3bc9,0xa3c993a3ceb6662a3c0a91e6173c5668,0x202a3c06a0000ad38d66f566d90c0884,0x8a3c22e03b06a2e02120006a2e01c42c,0x3b002ed48d00211e0888aa3c089f1e0,0x9273c14966ea3c003b001f7f4966c1d0,0xf16803b008880b3c1e81e0fa3c0005b0,0xa9da2c1bcf7975b42c3b680a9d3f5b9,0xc00c9a91e6373c1a33c7985b3c8b3b68,0xb3c52e69b69b6668a3c200a9a989f7b3,0xc680a9e3fefdcb3c1bb3c3b66f5d0888,0x82c3c6661c3c0a91e68fb3c680a98db3,0x76629009390c98c3c3986c3c66f5d088,0x1d39394fd3929399b3936d139667b7cb,0xa3c39293932bfa39ccf7cb74a3c3b99c,0x3c39ac3c39397a9c3c392c3c539394ba,0x7a7acc3c394acb7394a39c1d399b39bc,0xa3c2e7a573cb33c4a3934a4a39ef2cfb,0x8dc3cc9394a399b8b3c0e4a391b3c4ab,0x966bb009590c93988c9f4a394a397a7a,0x35a3c598bd1ad5913d3cdb6192d3c595,0xc599a59591959199a595950d59e95a59,0x85adc3c599b9b3c59594bca3c59e9673,0x9597d3c5950d596d3c5985a5984d3c59,0xdcf3596a3c9a9a599bd695a5a598d3c1,0xa599bab3c0e9a59a9f69da3c2e5afa2c,0x3c13918e9f9a599a85a5a3b9c3cc9599,0x82108ff958266141466100910c9c91bd,0x9f441cb3c11b111b9f1223e1c33cf90a,0x9ed3cf9418211121dd3c1cd3c18218bc,0xe1d1f9f966f0ef9abd2e1d127d58df9f,0x14b2b4bac3cc91211f9f90a0ef9ff2c2,0x139352c2900c9a9fd3c3950d80e82e1d,0x773cd33c6680a9392966800a9397cd2b,0xc66d90c0882e3c291e3c291e60e3c0a9,0x452c680a990f50de9c1d50d50de985e3,0xa950dab668009b150d50dbb00c9a9fa,0x3c660a0c050de950de98e3cfb6667e3c,0x3c07e3c0be3c18552c00e3c3ed68d89e,0x888fe3c0fa3c008de3c0ce3c873c1e3,0xf3c352c490a9a0f03f5f3c04f3c13f3c,0x96680af50d490a90b2c1752c4966c1d6,0xe3c00a9a9fa3c2af00c9a9973c1f33c4,0xf13fff3c166ef3c49f5d088876f6668d,0x888404c0a9668204c0a9668004c0a9f3,0x39029c929b04c2950d39668904cf5d08,0x7a297a29c1d3944d2b129c1d39629c1d,0xcfa2bfa7a29c1d39fcf29c1d392e3c29,0x4c397a29c04cfa399b9bfe3c7a29b73,0x3c7a7a114cc1d4ac1d7a7a014cc1d88d,0x4cc97a4a9b9b0f3c7a7ac73c043c4a8e,0x8c9e950de9714c50d88414cfb7a7a821,0x92ad50d50de91e9914c50d6e9814c590,0x99a5950de95ae95ae9fa18f593e3c5ae,0x9214cfa599b9b1f3c5ae9d73c50d50de,0x50df14c50de14c5a5a50d888a14c85ae,0x9a9b9b2f3c5a5a2b2cb52c9a4e3c5a5a,0xd66664d3e688024c9a5a5a5bc04cc95a,0xf3c0a9e73c143c0a93b2c0df0a9b0f8c,0x111c1d1118324c64d04b4b5bd04c9b63,0xc1f95e3c114ed78d611101c9c911524c,0xc11ff3c14f3c4e1243c1f99e3c1e1d52,0x1e1d1724c1624c1324c1b114b4b5be04,0x9ae3ce1d1f96e3ce1d1c0f46df9824c1,0x91924c49424cf9e1d14b4b5bf04cc91f,0x449401e42900123fc9b1d429000c9c,0xc918c24c199944008a24c494040be3c,0x4996a6a000102d96f3bfb47eb66a3b00,0x9e24c994041b1d00f73c456a0ac2c014,0x6b1d0f02d49334c4234c0b1d088f24c9,0xce3c003e41e0c9fb446a06a1e0fb449,0x70e3b0f5d03ad33f440011d49434c404,0x95b0924209096a099b3b00042df20909,0x4c409095b2b68b42003b0090989f3b00,0x2949a90005c9934c11d241e3b0088853,0xb1df2902d890e7a502d88d447b749744,0xc7a16f3083ccc2c702d73ba24c9902d2,0xc02d88b34c7aa34c39534c529fe3caa3,0x89702d044cd902d90d02df34c7a7ae34,0x3b3434c183cd959f90d89f8f7a7a144c,0xa89634c8bd9890e7a0f3cba3c0e7a09f,0x644c89544cd9444c897a7a8244cc97a4,0x44c4911d4844c4911da900c9c95a11d8,0xc2c5a11d5a3034c3df5a37d11d194199,0x6f6911d1911d19283cb911d11dba11de,0x8a44c5a244c59734c5ae91f3cca3c5a2,0x1911d8054c11d8e44c11d690e5a11d88,0xda3c0e5a3694bb24cb93b28f8b690e5a,0x7ba34cc95a9a69834c698b690e5a2f3c,0xffd3b088e0454c69354cb9254c695a5a,0x21e030d02222e0234c0238f2064d04ad,0x3e4fb4554c2e40022006b4b7bb34cab0,0x40a422fc2c1144334c42211147d9cdfb,0xe422116b4b7bc34cfb444244f3c21114,0x10f0facdfb44648b4044654c419472,0xbd34cfb2e4045f3c1e04442e04662c40,0x92d2d5754c095df251e8b441e06b4b7,0x25093b0954c5466522b63b1e0854c3b0,0xb1e0a54c3b009221e096dfd2d5754c09,0x1f01fa0d2d54c093b08b54c242622b63,0xf0d093b0a0d23b762c788e54cf0d3b04,0xd093b041f00c941fea3c0092443ca0d,0xc0464ca0d8264c1926113c164c20919f,0x3b00f5d057dbcd964c288664c09564,0x83c14900eb003b00f5d017df4970a64c,0x9ab0ab0093b00f5d00fa3c00009093,0xf4d5f64c10003b00888b64cab068006a,0x909a54c0e0928df2000909854c0e09,0x22001e0988074c50002093b009092220,0xc0474c6a0925b862c0374c6a0911f10f,0x4c08b7b3c574c6a09fa3c009483c2543,0x223b0a95ed5c74c2b74c0a74c0988867,0xe644574c26a02b6644164c23b0a96644,0x66442091088d74c51]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := decSt W_tab 288 [0xa2a3f5e904e47,0x9091be24767,0xa2a3f5e904e46,0x9091be24646,0x9091be4ce4d,0x90903b04ea1,0x91f70904e4a,0x7521e904e49,0x90903b04e99,0x3ee194c3b04e47,0x37e4f6034767,0x3ee194c3b04e46,0x37e4f6034646,0x37e4f605ce4d,0x37e357b04e49,0x90903e57762,0x9095bf4c762,0x481cd8034762,0x90903af0fe6,0x90906880fed,0xa2a2426580fea,0x90438580fea,0xa2a2426580fe9,0x736e6580fe9,0x90903e57767,0x9095bf4c767,0x9b2d2934767,0x481cd8034767,0x90903b053e6,0x808034be6,0x80805d3ed,0x90903b053ea,0x803c053ea,0x90903b053e9,0x669b053e9,0x90903b04e66,0x90903b04e78,0x90903b04e56,0x90906880ecd,0xa2a2426580eca,0x90438580eca,0xa2a2426580ec9,0x736e6580ec9,0x90903af0ee6,0x90903af0ef8,0x90903af0ed6,0x808048ecd,0x90903af0eca,0x803bf0eca,0x90903af0ec9,0x669af0ec9,0x909068816aa,0x8069816aa,0x909068816a9,0x66c8816a9,0x90904130762,0x9092cf84762,0x4f5220034762,0x736e6581349,0x90439056e4a,0x904a7684e4a,0x932a9504e4a,0x82d084762,0x4f521bc04e4a,0x90438581349,0x19e581349,0x90903b04e88,0xa2a2426a7c649,0xa2a2445ac4e49,0x90903cc2762,0x90957af4762,0x90903b04e65,0x736e6581268,0x736e6a7c649,0x736e65812ff,0x73705ac4e49,0x79565304e49,0x736e6581245,0xbd3d0bb04e49,0x90903b04e49]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelNA s15_T 8 s15_d_8_2 := levelStepA_fast (nl := 1240) (nx := s15_x_7) (decHints s15_P 3534 [0xd5d2d52453b609084c57b709703b5a0d,0x29583c264c35172c554a575705f599d2,0x5d2d5384c58184c53950b3c674c5b64c,0xb54c3589a2d584c555d2d484c5755d2d,0x3c4a895b2bc64c897a5683c4b54a896b,0x4c5884c898684c65d74c4a4a89a2d51b,0xa0d9b0909a0d0a9a0d5b84c5a84c4a98,0x9a0d48f322f6eda0d4c84c79a0d60919,0x3cb9a0da0ddba0d6bc54ca0d19a0d3b6,0x88885b6be74c5922d99f5b2bd64ce978,0xd8394ca0d6919a0d294c69a0d22da0d,0x5a69b98b962c9abb3954c5bd696922da,0x74c9a9a6922d22da9f69695b2be64c69,0xcb9794c69694c69594c694b184c6a0df,0x68f4900da00067dccd3e0ab0ab4e0894,0x6b3b4b284c80100883c14900564c0001,0xe09c95b1e099b09709a94c09994c11e0,0x909222093b002572c2093b0077d564,0x2b3e622093b006b3b984c560920e3b1e,0xb00278f2b0d0e3b0087d56d2b6662b66,0x5b384c68000a74c3b00e09222664c0e3,0x62446221a94b94c2422422093b006b3b,0x64c21122964c2221a1223a2221a197d5,0x991e2994c16b3bb84c564b9f21c74c2f,0x939dcd99447eb667806ac9a9c94c4b19,0x4ceb6664a9666456666aa944eb6666aa,0xa93a4c392a4c4661a4ca988e94c99d9,0x7d0e394a0c3998d667b7cb743966fb3b,0xb392939393cb7cb7e94c3b9939cdf39b,0x3990d397a4c39396a4c3984a4c539399,0x643c4a394a90d4a0c4acb739d9394a39,0xa397afb7a4ad94a0c4a394a4a3934ad9,0xba4cd94a39aa4c90d88a4c639d74c0e4,0xea4c59594da4c6209590a939ca4c4a39,0xb9599a0ecbba593f94cbbd7ed59db619,0xb8a4ce74c5985a59e9599a5959195919,0xb4c592b4c59595a0c591b4c590b4c595,0xab9e2f59d7d9aba5a0c19594b4c59593,0xe9a85a9abbbaba5a0c9acbba3590a4c9,0x596b4cb99a595b4cba3b4a4c659f74c0,0x1fa8dc9a97b4ca900a900a90a90a909a,0x960d9b11a9a90a9a91a4c9b11a9cbd03,0x8b4e4a99b11a904b3b3b5a4c80100a9a,0x40a482211442a4c42221104fb8d8b1e4,0x374422114b3b3b6a4c6444e1d4141114,0x4c8c3c294333635b303cb4e33e731e7,0xbb4c5888b4c2919333773a4c5934c29b,0xb5e0c83c303001930031e702b7770777,0x7eb4c500ab000db4c3770040cb4c0803,0x444fb1e411144194191e4231341e744e,0xb4cae3193331e42211fb4c377648b442,0x33782c333a2f33380d3fb4c3339a333d,0xc80d734a4c184ca34c80dc04c9c3c80d,0x297a7a297a7a297a29c92902988880c4,0xd2b129dada5b290da8b4c2960dda297a,0xd913c00ddada98f29dadaebd29dadaec,0x97768883b0c4cdb7295a4c284cd83c00,0xbc4c39ac4c299c4c377394a99fb09ab0,0x3971d39c8d23966fb0909390a99b4c39,0xc39384c3971d398a39a8f4a393977f0e,0xc39dc4c39b0d394afb09396395b2b1c4,0x390b0da939ab4cb0db0d390d4c398ec4,0xb0db0d3971db0db0d3966db0d2b0db0d,0xc8a739b34c71de83c8a19f8ab0d39b8f,0x54d4c9953d4c9b7977489b6c4c71d2c4,0x53a54453a795525150a395d4c5295377,0x4c5c34c5e04cf83c53a55b82c553a53a,0x520d52a3a56d4c5682c5458b2b3c4c6a,0xd8d5f9523aeb4c513abb4c59b3a57d4c,0xda13c2a29f2a3a3a6fd53afb20d53a3a,0xe37e74b2b4af20d3affb75f04cac3c20,0x34c29014cbc3c29593c3334a3335e2c6,0x2c7a36e7bd4c5888d4c291e3777a4c5e,0x34c7a290e7a29193c390d35e2c99334e,0xd4c37790d5144c99dd4c54a99cd4c89f,0x4a39390d36e70e4c5fd4c89eb997a29e,0x9590d294a997a294a3929293c34a9933,0xa994a393e4c292e4c3774a991e4c54a3,0x5e4c33393cd93b13c36e2c36e74e4c54,0xc997a29044c6b29114ccc3c29593c998,0xe4c298e4c3774a997e4cd9d9584c5144,0xce4c3337a333734d4c99be4c5ae4cd99,0x3c80d693c333c13c33339fce3de4c333,0x8ee4c80d1938a4c684c244c80d214cdc,0x4c32e4c3ed4c334f4c33f4c380d33888,0x93739a4c784c344c80d314cec3c80d8e,0x4cda3e4cda8d4c2b6e7a88885f4c80d1,0x97a77aaa4c884c793c743cd13c003c9e,0xb39ef4c4a33982fcb7398883b5bee4cc,0xb0d3989399d4c39005c4a4a39ff4cfb9,0xd4ad9843c4a39103c4a8971dd9394a39,0x895bfe4c6394a39a84c4a8971d4a3971,0x5c4a8405c4a305c4a205c4a6afd9af4c,0x3c9e2c71dae4cb0dfd4cb0dad4cb0d60,0xf4c71d5b0f4c6b0d74a444c71d893c94,0x5cd9a05c57ad9905c53d988f5758abb,0x3cd9ae2c20dbe4c53a553a53a53a4a5b,0x544cd920d5514cc9fd9993cd9a43c5e1,0xa705cd95af20d5b1f4c45ba4cd9b84c5,0x4c3a0e4c3abd4c3a88f05c20d88c05c3,0x7215c614cd9f20df13c203cbe2c20d4e,0x333cb373195b2bdf4c20d5b2f4ce1d3a,0x714c1d3c293e194e30e1943c82c3635b,0x615c588315c2919193373ca4c5744c29,0xe5b30191940e3b0095b099b096b70e09,0xe4c36092093b0000909199b092e19320,0x4b791979f6b73c82c7922093b001919c,0x193d82c6b353514f19db6715c094b049,0xa4cc84c79844c4979914c3d3c4979f4e,0xe9b15c7988815c491919de4c3f2f79d,0x9315c60de95ae90e5ae95ae9e95ac9bb,0xed60d60de91e9815c60da9bb060d60de,0xd60de9023c60d60de900de82c00dfbd8,0x6888c15cee4c5b1be9fa4cd84cc93c60,0x125ce9025c5959191959359199b2b659,0x592915c66590909590a939415c225c59,0x1db9599a595930d59596959597fd5ad,0xd59cb5909596595bc15cfe4c59f84c59,0xd59515c30d725c598525c59425c5930,0x1d24f30d30d59259a15c30d059a92bb,0xdd93c30d30d5949f30d30d598af82c8a,0x9b40a489bd15c01d0f4c8a1959a44c01,0x8d25ce9c25c0ab25c19190a3a25c198b,0xa092c9ed0a440ab15c790a820a10a559,0x44ccab14ce93cb91e0a123c0ade2c0a2,0x2af25c0a0a40a8be15c1f4c0b4c094cb,0x20e0a10e0a615c0a88135cca035c0e0a,0xe0aee2c0e0a2a0cd3bca6ad0e0af90a,0x2bf15cca2f4c7b190ac14c4d3cca223c,0xc690c3e37e1933292c333d5d3335a34b,0xc331919331b4c194cd44c690cd14c5d3,0x94c69935c85abb33d5d698888435c690,0xc59bb3392c31cdbb3590c6e19a35c592,0x3f4c31919025c592b4c596969590c6d3,0x5c5a52d33292c8d35cb9c35c59b35c69,0x38492c32cd352d7e199a245c294c88f3,0x345c3b4c8394c8e44c52df14c8d3c52d,0x435c6e5a8888445c52d4f4c31919c25c,0x4c6b2cc8fc2f75f60d445c60db35c60d,0xa59888945c5f4c0c4cc95a195a5b4c59,0xe45c699a59d45c695a593699a5919599,0x901d59545c30d59c35c595901d59535c,0xc696901d9a591b69b9792c9a593cd696,0x9af45cb9945c696f4c1c4c6599a59794,0x1d30d635c355c9a8155c9a055c8b30d,0xa254c01d7b2c892cc1f01d30d645c30d,0xaf93cb988ba45c01d7f4c2c4c630d199,0xc9ab9955cb9855caa5ab938655cb9190,0x2bfb994fca0a0a8745c0ab90aca0a735,0xcb9354cb9caca124ce9fb98b2cb98d8f,0x455cb9b45cca8f4c3c4c40a6b4cb9894,0xad35c0aca0a835c88d55cca8b55c0a4b,0xe1d0a19065c224cf9fcad2fe7ddadca0,0xa9000a90ab0004b1b8afca9f4c3af,0xb43ca900040db92ca90007ad76d9e0a9,0xaaf40d945cc15caf4c5c4c80a900040d,0x92ca5dfcda90a90a900a90a90a9064d0,0x5cd15cbf4c6c4c80ab00a3cc43c9b2cc,0x8e19b101465c111da111c91018265ca4,0x11d43c1323c811d92c1fc1c40d05de8d,0x1265c40db45ce15c5af7c4c4111994c1,0xd1e1de1d1e1d1e1d765c1665c1565c11,0xf4c4afe1d1c9146f303c0d1c85f15d0d,0x2b800709865c0925d590baaf8aff15cd,0x9092099b2b609095b0922662b800226,0x2268009b09025c59ef4c9c4c66800666,0x99b3b00022662b67bba93b0a90aed1dd,0x9bba9095b2b80a901e62b622662b6090,0x22665b3b00d45c125cff4cac4c662b60,0x66800709965c8b4e92c462b800a7d2dd,0xb1e62b609095b8b40466609099b8b444,0xae242098b446800e45c225c005cbc4c2,0x21a91d82221a91d51f55d22122282228,0x4e6aaf1af45c325c6afcc4c628222822,0x90920e3b00e0930d09220039b0d662b,0x2b5e62200055c8a0909b0dcb78002200,0x3b009220022000909a65c09d6f592b66,0x2000909425c59305cdc4c6800090920e,0xbba93b0a90e6f65d2b3e62b6662b6662,0xc6609bba93b0a902209bba93b0002209,0xda934fbaf22093b00155c525c405cec4,0x4d7b2f43cbba91f2c07b2f92cbba9064,0xc25b0964d0255c625c505cfc4cbba906,0xc0920a2c200bed3dd6662b662b2e6b65,0x6093b03b000090930d09222000909c65,0x220926209092200355c725c605c0d4c6,0x2eed91d8ada6f8e2027b2d65c222b0d2,0xc1d4c422291d22269f22f2c91d221a2c,0xc2f65c2e65c222265c91d455c825c705,0xf2c91dead91d9ad4ddb65c28282f9075,0x4194365c91d9af925c7af2d4ce1d2623,0x111e422113a7b744648b404fb48175c4,0x211655ca25c4d4c7b74421e411144422,0x75c4791e21e1790a44479524149b3e42,0x979552411e49b421755c795424114793,0xd52179b25c5424110a47922114449b47,0x4f2c142a2c791d1c2fad1779475c58aa,0xd3c1190a3b68092079c91440a79523c2,0x8b79c25c0a905c54b94c2554c41524cb,0x3a2c100701000cad5253c4d65c2465c1,0x5c540ab00803b0443e01411e0eb0004,0x75c099b0970e091400ab000855cd25ca,0x44a2c40e3b00ced6dd6093b0095b095,0x5c5d4c62e8b4040098b444623c093b0,0x4244414448675c3e4093b00955ce25cb,0x1e4111221122113a5444144875c443a4,0x86d524149b43a442211b55cf25c6d4c5,0xc23a23a79e1d13a13a799b3a3a23a13a,0x93a574624ccd3c1723c25f2c1f979975,0x244414443a444e65c2565c1c55c2a3a7,0x5c7b19444111221122110a0a1e40a1e4,0xb75c4a75c140a4479875c422110a0ad0,0x23c26f2c14bf2fed13a79c75c5844f52,0x5c5f2f4724cdd3c1f979227f2c79118,0xa75c14114f65c2665c1b15c79035c0ae,0x4e141d27f2c2e141d23a2e1daf514144,0x443a444075c21e1d55c135cf05c5041b,0x12221171f7dd22e4b75c2e41444d75c4,0x1e55c235c015c7d4c8b444111923c221,0x82e241d182e241d154f5244142424221,0x441e2765c1f55c335c115c5648211821,0x4375c422113a5648b404fb4f2f419474,0x65c0a215c544244414111440a422114,0x2211]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ (s15_d_8_1 ++ s15_d_8_2))
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append s15_l_8_0 (LevelNA_append s15_l_8_1 s15_l_8_2))
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 287 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 288 [0x90903b04e53,0x90903c0c362,0x909591bc762,0x90903b04e5a,0x96c57d34762,0x90903b04e4b,0x4d84ce034762,0x9092300c762,0x90903b08c22,0x93113834762,0x90903b06b82,0x1b0fd6034762,0x90f70334762,0x80db54762,0x15a7e0034762,0x9091be24762,0x37e4f6034762,0x90903b04e47,0x808034767,0x90903b04e46,0x808034646,0x80805ce4d,0x90903b04e4a,0x803c04e4a,0x90903b04e49,0x669b04e49]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 287) (nx := s15_x_8) (decHints s15_P 1095 [0x63d743d6b77a3d0edb60e195cd2bc919,0x14d719198884d43d8fb43d3e6b7803d7,0x924d1913d6b3e76b77888894d43d1919,0x51d8d4d51d77dfd77706d7772b78c4d1,0xe70e2b77888848d51d7738d6b778816d,0x713f77703f72ec968d36a3776b7c92b1,0x9823f9b09888cd077c9c944d3776a07,0xc79cd6777d90c763dffd288d0933f05b,0xd0910f63b0d90cbcd60928acd63b0d90,0x7666a37763e7ecd2b8d6a8d08856d7cc,0x7866d77666aa9772b72b7666c8d3776b,0xdc9b1d82dd1988e8d7766fcda976d31e,0xb1d4dd7779cd7b1d7803d6a6f88d8865,0x849d78888888ddb1d819db1d888885dd,0x776b74399d389d34dd5e78888addb1d8,0xed2b9d1fdd31e753f742772b7418a9d1,0x989d5dd6a0708b6f0ec913d6b77e6d40,0x7d08c9d8030f0f6d3ec985d196a2b0ec,0x70e198873f063f0c9c950f19817d6a00,0x83f0e1960f2bc91936dd65b30a0c196b,0x1e1993f363b00a0c70f60919db61e19,0xd76b3f66acd66aa924d1995d2caf6a3f,0xe66aa9669b1e61eddb619196a1999df8,0x70e198e3f1e6d3fa92ed19880f66c3f1,0x9827d192bc919386d300f353dc4d196b,0xf3882ad53d8a0f53d3ed3e19c6f61e1,0x87ddc8d268d145d198888d0f53d1e19c,0x18f4d13ed19191ed1985d6b7488847d4,0x197d19877d6467d246ed207d4c915ed4,0xf666bcd6c9c9fb74d04f431f47ed221f,0xc9dba0f66db66670f6c9c9a9d19d7614,0xd1e6c9c98886ad66824f1e65ad68ed2e,0x3f6a7dc9c9edd96d6aedc9c9fbc3d815,0x84d88aad6c9c988834f68851fc9c9dbf,0xad6a0f6dc92b748ced488dd6a00ec9fb,0xaf0400ec9ab8ed0ec907d41961f5ed42,0x5dfb35d17f491f407f0c9c988871f64d,0x9827f9b3b0f5d2854d609764f88d3b0f,0xf5df5d5ad6098884f05b096ed2b0f60,0x9fb04d1bd20bd6fed09fad08888c1f68,0xdb644ed6666aa9762bd6429d610f66aa,0xd466e1fa98888bc1f1e69b69b64a92e6,0x714d7d4f7776777c4f72b7b4f777664b,0x7a77d380f317d37749d77756d7777a77,0x737f7888802f7af1f37bcb71f7a9b6ad,0xa9b7ad7aebcb6b7bd9d7a05f747f7eaf,0x719faf19888832f7a822f2b77bcb54f7,0x3dcd35a38d2e1952f0e1942f0e2bc96b,0x9ba5d5a97d0e192ed0e1950f0e193c6d,0x67f195a198888845f5a22f37bcbded5a,0x1f5a9b05d5a9bd6d5bfb44d5a1955f19,0xfb94d6ec988884fd5a9bf1fc9197bcb8,0xb02fc9c97bfadfbbb7ba3f9badd5ba8d,0xf66692f69b665f6db676668883b6b6b9,0xe0f66caf807b2bdd66b8d80a9fb73da2,0xbd2bbd06b6b9bf4f660bd80a96664d62,0xcdd8cd64dfba4d0cd68fbd66fd677f6e,0xd6b6b9b12f9b607f64deb3ad73f64d8b,0xb2f485f1fb483cd194782cd48abd7d64,0xbe3f2e9d1e6d48ddde8d278d1fbb4d62,0x9b6b4bd41bd291f4e1d1ab15d131f48d,0x1dfbd3d8897fe1d8886bd5d2cbd16b6b,0xdc90bfab25de1d7b5bf9de1d5bfb46de,0x5b2b82fe1d6b6b9b2f]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 26 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 288 [0x808034762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 26) (nx := s15_x_9) (decHints s15_P 31 [0x4dc9873dc9888884dc9888863dc985cd,0x8888dfdc9888888b]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 11560916648508566271
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (17361641481138401520,11,[0,3,5,4,1]) := mkSliceA (w := 4) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(17361641481138401520,11,[0,3,5,4,1])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,7,9,22,31,37,38,45,52],[8,16,18,20,23,25,29,32,39,41,46])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,128,512,4194304,2147483648,137438953472,274877906944,35184372088832,4503599627370496]
def s16_QM : List Nat := [256,65536,262144,1048576,8388608,33554432,536870912,4294967296,549755813888,2199023255552,70368744177664]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 288 [0x20536f6034762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1afe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 11560916648508566271
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_129225__k12

theorem PEqualNP.Outside.V_meta_129225__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11560916648508566271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11560916648508566271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129225__k12.upper, PEqualNP.Outside.V_meta_129225__k12.lower⟩
