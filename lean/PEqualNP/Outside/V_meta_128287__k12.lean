import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128287__k12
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0x5555555555555555,0xcc00cc00cc00cc00,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xaa00aa00aa00aa00,0xffff0000ffff,0xc0c0c0c0c0c0c0c0,0x3333333333333333,0xa0a0a0a0a0a0a0a0,0x33ff33ff33ff33ff,0xf0f00000f0f00000],[0xffffcc00ffffcc00,0xc000c000c000c000,0xffffaa00ffffaa00,0xf000f000f000f000,0x55ff55ff55ff55ff,0xeeaaeeaaeeaaeeaa,0x8888888888888888,0xffffaaaaffffaaaa,0x3f3f3f3f3f3f3f3f,0x8800880088008800,0xcf0fcf0fcf0fcf0f,0xf0f0c000f0f0c000,0xf0f00000f0f0,0x30f030f030f030f0,0xffff0f0fffff0f0f,0x5f5f5f5f5f5f5f5f],[0xfafafafafafafafa,0xff55ff55ff55ff55,0xfff0fff0fff0fff0,0xf0f0a000f0f0a000,0xa000a000a000a000,0xeaeaeaeaeaeaeaea,0xfaf0aa00faf0aa00,0xdd55dd55dd55dd55,0xffffff00ffffff00,0xfaf0faf0faf0faf0,0xfcf0cc00fcf0cc00,0x8080808080808080,0xffaaffaaffaaffaa,0xff00aa00ff00aa00,0x33ff000033ff,0xfcf0fcf0fcf0fcf0],[0xffffc000ffffc000,0x5050505050505050,0x22aa22aa22aa22aa,0xea00ea00ea00ea00,0xfffff0f0fffff0f0,0xffff5555ffff5555,0x55ff000055ff,0xf0f0a0a0f0f0a0a0,0xccc0ccc0ccc0ccc0,0xaa00aa00aa00aa,0xffffc0c0ffffc0c0,0xffffcf0fffffcf0f,0xccffccffccffccff,0xc0ffc0ffc0ffc0ff,0x5500550055005500,0xd5d5d5d5d5d5d5d5],[0x3f003f003f003f00,0xaa0aaa0aaa0aaa0a,0xaf0faf0faf0faf0f,0xfa00fa00fa00fa00,0xaaffaaffaaffaaff,0xffffa000ffffa000,0xff0fff0fff0fff0f,0xffff8800ffff8800,0xcc0ccc0ccc0ccc0c,0xcc88cc88cc88cc88,0xcccccc00cccccc00,0x50fa50fa50fa50fa,0x3fff3fff3fff3fff,0x50f050f050f050f0,0xeaaaeaaaeaaaeaaa,0xcc44cc44cc44cc44],[0x32fa32fa32fa32fa,0x8a0a8a0a8a0a8a0a,0x33ff000033ff0000,0xcf00cf00cf00cf00,0xafafafafafafafaf,0xaaa0aaa0aaa0aaa0,0xee00ee00ee00ee00,0xf0f05050f0f05050,0xcfcfcfcfcfcfcfcf,0xe0a0e0a0e0a0e0a0,0xeca0eca0eca0eca0,0x50f15ff050f15ff,0xfaf0ea00faf0ea00,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0x4444444444444444],[0x7777777777777777,0x50f55ff050f55ff,0xf5f5f5f5f5f5f5f5,0x55f555f555f555f5,0x1155115511551155,0xf000f000f000f0,0xaf00af00af00af00,0xfff0fff0fff0fff,0xf0f5fff0f0f5fff,0xd555d555d555d555,0xc800c800c800c800,0xffc0ffc0ffc0ffc0,0xf0f3fff0f0f3fff,0x55ff000055ff0000,0xd050d050d050d050,0xffff8888ffff8888],[0x555500005555,0x3fff00003fff,0xffff00ffffff00ff,0xc0f0c0f0c0f0c0f0,0x2a2a2a2a2a2a2a2a,0xaaaaaa00aaaaaa00,0x30f33ff030f33ff,0xf0f08000f0f08000,0xc4c4c4c4c4c4c4c4,0xa0aaa0aaa0aaa0aa,0xc8c8c8c8c8c8c8c8,0xffffeeaaffffeeaa,0xf8f08800f8f08800,0x30f0000030f00000,0x55aa55aa55aa55aa,0xffffaa0affffaa0a],[0x333f333f333f333f,0x8f0f8f0f8f0f8f0f,0x333333ff333333ff,0x15ff15ff15ff15ff,0x80aa80aa80aa80aa,0xf050f050f050f050,0xc0ccc0ccc0ccc0cc,0xa8a0a8a0a8a0a8a0,0xf0f0f000f0f0f000,0xcc00cc00cc00cc,0xccccc0c0ccccc0c0,0xf0fff0fff0fff0ff,0xfcfcfcfcfcfcfcfc,0x30ff30ff30ff30ff,0x33ff30f033ff30f0,0x1515151515151515],[0xff55ff00ff55ff,0x30f0000030f0,0x33bb33bb33bb33bb,0xff005500ff005500,0xcc80cc80cc80cc80,0xcc00fcf0cc00fcf0,0xc8c0c8c0c8c0c8c0,0x5fff5fff5fff5fff,0xf0a0f0a0f0a0f0a0,0xaaaaa0a0aaaaa0a0,0xffffaf0fffffaf0f,0xc0c0c000c0c0c000,0x33f033f033f033f0,0xffffcf00ffffcf00,0x33f333f333f333f3,0x3377337733773377],[0xa0ffa0ffa0ffa0ff,0xf000a000f000a000,0xeac0eac0eac0eac0,0xffffafafffffafaf,0xcccc8888cccc8888,0xaaaa8800aaaa8800,0xa0f0a0f0a0f0a0f0,0xddffcc00ddffcc00,0x10f11ff010f11ff,0xfef0ee00fef0ee00,0x3f0f3f0f3f0f3f0f,0x8f8f8f8f8f8f8f8f,0x20a020a020a020a0,0xbafabafabafabafa,0x5ff05ff05ff05ff,0xffffcc0cffffcc0c],[0x33aa33aa33aa33aa,0x50ff50ff50ff50ff,0xefafefafefafefaf,0x5f555f555f555f55,0x8000800080008000,0xf500f500f500f500,0xf0f5f5f0f0f5f5f,0xaa80aa80aa80aa80,0xff00c000ff00c000,0x555f555f555f555f,0xff00f000ff00f000,0x30f030f030f030f,0x2222222222222222,0x3737373737373737,0xfafa0000fafa,0xfefaeeaafefaeeaa],[0xc400c400c400c400,0x33ff22aa33ff22aa,0xff00af00ff00af00,0xffffea00ffffea00,0xfff0ff00fff0ff00,0x33333f3f33333f3f,0x3b3b3b3b3b3b3b3b,0x88ff88ff88ff88ff,0xa0a0a000a0a0a000,0xc080c080c080c080,0x4400440044004400,0xf555f555f555f555,0x88cc88cc88cc88cc,0xaafaaafaaafaaafa,0xa0a0a0a0a0a0a0a,0xff33ff33ff33ff33],[0xf000f000f000f00,0x5f005f005f005f00,0xfcccfcccfcccfccc,0xd0f0c000d0f0c000,0xc8008800c8008800,0x3fff0f0f3fff0f0f,0x5a5a5a5a5a5a5a5a,0x5f0a5f0a5f0a5f0a,0xdf5fdf5fdf5fdf5f,0x37ff37ff37ff37ff,0xffffee00ffffee00,0xfafaeaaafafaeaaa,0xefaaefaaefaaefaa,0x3f2a3f2a3f2a3f2a,0xff0faf0fff0faf0f,0xc040c040c040c040],[0x44ff44ff44ff44ff,0x77ff000077ff,0xffff4400ffff4400,0xff50ff50ff50ff50,0xffff8a0affff8a0a,0xffffaf00ffffaf00,0x5fff00005fff,0xc444c444c444c444,0x3f333f333f333f33,0x8a008a008a008a00,0xf0f08080f0f08080,0xff00a000ff00a000,0xfa00fa00fa00fa,0xcc00c000cc00c000,0xffffeaeaffffeaea,0xffff8080ffff8080],[0xaaaa8080aaaa8080,0xff00cc00ff00cc00,0xeeeaeeeaeeeaeeea,0xcccc4444cccc4444,0x8c8c8c8c8c8c8c8c,0xa8a8a8a8a8a8a8a8,0xa2a2a2a2a2a2a2a2,0xf3f3f3f3f3f3f3f3,0xc0c0c0c0c0c0c0c,0x13ff13ff13ff13ff,0xec00ec00ec00ec00,0xecececececececec,0x3300330033003300,0xa0a5afa0a0a5afa,0xa0a3afa0a0a3afa,0x50fa000050fa0000],[0x32fa000032fa0000,0xfaf0c800faf0c800,0xf0f0e000f0f0e000,0xfafaaaaafafaaaaa,0x1555155515551555,0x50f0000050f00000,0xc8c08800c8c08800,0x44aa44aa44aa44aa,0xaa00faf0aa00faf0,0xea00ea00ea00ea,0x3f3f3f003f3f3f00,0xf0fafaf0f0fafaf,0xfcf00000fcf0,0x33ff030f33ff030f,0xffff8808ffff8808,0x55f5000055f5],[0x80a080a080a080a0,0xeafaeafaeafaeafa,0xff008800ff008800,0x55ff550055ff5500,0xffffeaaaffffeaaa,0xf0f0e0a0f0f0e0a0,0xfff0faf0fff0faf0,0xfff0aaa0fff0aaa0,0xffffaaffffffaaff,0xd500d500d500d500,0x3f3f00003f3f,0x4040404040404040,0xbfaabfaabfaabfaa,0xffff3f00ffff3f00,0xff44ff44ff44ff44,0xfffffcf0fffffcf0],[0xdc50dc50dc50dc50,0xffff30f0ffff30f0,0x5000500050005000,0xddd5ddd5ddd5ddd5,0xffffccc0ffffccc0,0xfff05550fff05550,0x5505550555055505,0x55dd55dd55dd55dd,0x8808880888088808,0xc0c08080c0c08080,0x55005500550055,0xf8f8f8f8f8f8f8f8,0xaaa0aaa0aaa0aaa,0xeecceecceecceecc,0x3030303030303030,0x880a88aa880a88aa],[0xc000d0f0c000d0f0,0xdcfacc00dcfacc00,0xcd0fddffcd0fddff,0xf15ff000f15ff,0x220033ff220033ff,0xbaf0aa00baf0aa00,0xfff0ea00fff0ea00,0x5fff0f0f5fff0f0f,0x5fa05fa05fa05fa0,0x32f032f032f032f0,0xfcf0a800fcf0a800,0xfcf0ec00fcf0ec00,0xcc00ddffcc00ddff,0xccc0cc00ccc0cc00,0xbb55bb55bb55bb55,0xaa00bbffaa00bbff],[0xef0fef0fef0fef0f,0x3f153f153f153f15,0xff15ff15ff15ff15,0xffff8f0fffff8f0f,0xfa00ea00fa00ea00,0xaaa0aa00aaa0aa00,0xf0ffc0fff0ffc0ff,0xf5f5c400f5f5c400,0xf4f04400f4f04400,0xf0f04000f0f04000,0x4f0f4f0f4f0f4f0f,0x31f531f531f531f5,0xba00ba00ba00ba00,0x3b003b003b003b00,0x30b030b030b030b0,0xffff8a00ffff8a00],[0x30ff000030ff,0x30ff000030ff0000,0x55f5000055f50000,0x33f3000033f3,0x8f008f008f008f00,0x80f080f080f080f0,0x337f337f337f337f,0xffff8000ffff8000,0x135f135f135f135f,0x5f5f5fff5f5f5fff,0xcc4ccc4ccc4ccc4c,0xfafac800fafac800,0xffffc800ffffc800,0xc0c08000c0c08000,0x55f055f055f055f0,0x55ff50f055ff50f0],[0xff00ea00ff00ea00,0xfcf0a8a0fcf0a8a0,0xfcf0eca0fcf0eca0,0xcc00dd55cc00dd55,0xf050f000f050f0,0xff0faa0aff0faa0a,0xf0ffa0aaf0ffa0aa,0xf0f0a0f0f0f0a0f0,0xd5c0d5c0d5c0d5c0,0xffff2a2affff2a2a,0x1f5f1f5f1f5f1f5f,0x11ff11ff11ff11ff,0xeea0eea0eea0eea0,0x575f575f575f575f,0x33ff330033ff3300,0xf4f0f4f0f4f0f4f0],[0xffff22aaffff22aa,0xf0005000f0005000,0xcc40cc40cc40cc40,0xffaaff00ffaaff,0x44cc44cc44cc44cc,0x5055505550555055,0xeeaeeeaeeeaeeeae,0x5f0f5f0f5f0f5f0f,0xffffc0f0ffffc0f0,0xffffa0aaffffa0aa,0xf0ff0000f0ff,0x7f7f7f7f7f7f7f7f,0xcccc8080cccc8080,0xff5fff5fff5fff5f,0xffff5f5fffff5f5f,0xaa00a000aa00a000],[0xcccccc88cccccc88,0xcc008800cc008800,0xc888c888c888c888,0xccccc000ccccc000,0x8880888088808880,0xfff00000fff0,0xaaeeaaeeaaeeaaee,0xff88ff88ff88ff88,0xffffffaaffffffaa,0xfaaafaaafaaafaaa,0xfffff000fffff000,0xff000000ff,0xffffffff00000000]]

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
def s0_d_2 : List (List Nat) := decSt W_tab 398 [0x8bc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 398 [0xc18fe,0x154d5bc,0x27290,0x26ded,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 10272304543006887566
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[0],[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,128]
def s1_QM : List Nat := [1,16,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,4,5]]
def s1_d_3 : List (List Nat) := decSt W_tab 398 [0x26ded,0x3ce15b0,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 4 [0x8810]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 10055284024492657547
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,128]
def s2_QM : List Nat := [4,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9404222468949967490
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,128]
def s3_QM : List Nat := [1,4,8,16,32,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,5,2]]
def s3_d_3 : List (List Nat) := decSt W_tab 398 [0x26df7,0x27290,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 3 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 5 [0x43210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9407600220210889358
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SlicePropA s5_R s5_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SlicePropA s5_R s5_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SlicePropA s5_R s5_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SlicePropA s5_R s5_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(71777214294589695,5,[0,1,2]),(14757395258967641292,4,[0,2,3]),(18374966859414961920,5,[0,1,2]),(1085102592571150095,4,[0,1,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,0,3)]),(1,[(2,2,0)]),(2,[]),(3,[(0,0,1)]),(0,[(1,1,2)]),(4,[]),(3,[(0,0,2)]),(3,[(2,1,0)]),(1,[]),(3,[]),(3,[(2,0,0)]),(1,[(2,0,0)]),(1,[(2,1,0)]),(3,[(2,2,0)]),(0,[]),(0,[(2,1,0)]),(0,[(0,0,2)]),(0,[(2,0,0)]),(0,[(2,2,0)])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[1,2,3,7,9,15],[0,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128,512,32768]
def s5_QM : List Nat := [1,16,32,64,256,1024,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 19 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[8,5,14,2,9,1,7,12,20,11,13,4,22,10,30,19],[21,24,25,26,27,31,32,37,38,39,42,43,50,15,23,28],[29,33,36,41,44,45,48,49,17,3,34,35,40,46,47,18],[0,6,16,51,52,53,54,56,57,60,61,62,65,69,55,58],[59,63,64,66,67,68]]
def s5_d_3 : List (List Nat) := decSt W_tab 398 [0x12cedba0,0x12e6f4a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 398 [0x49df82c,0xb46b7b7e,0x1353b866,0x838a7881,0xb46b8afe,0x211daf4bc,0xb461d510,0xb461d06d,0xb46b7b78,0x11870193964,0x3ce1664,0x3d2f175,0x12dae450,0x1a52d2ce,0x3ce6b30,0x3ce1629,0x44bc585,0x1353b860,0x8388014d,0x8391ac58,0x838a76ee,0x8391a6e7,0x30d9fc9a5,0xb548afe,0x3d0918f,0x12d87d71,0x12d87ca9,0xb4869a9,0xb49e0fb,0x30da23f46,0x7a372a5,0x7a371dd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 6 [0x87950980d79]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 32 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := decSt W_tab 398 [0x15ee1b4c5c,0x13989f517f,0x5ea71c437,0xcc7d6f89ef,0x118a92c839,0x118a8ba83f,0x1199939b1a,0x5ea65cefb,0x5ea71c42e,0x8391a626,0x118a8b9a41,0x5ea65c0fd,0x5ea71d3ae,0x118a92d76a,0x118aa3b341,0x5ea7dd9fd,0x118a92c8ce,0xce8b7c1814,0x13989f5618,0x1398a8fc80,0x337c1eacc81,0xb461d50c,0x3ce1d74,0x3d2eb3d,0x5ea71c428,0x12dade18,0x3ce6b2c,0x8387ffb8,0xcc7d6f89e5,0x8387fb15,0x8391a620,0x118a92ce1d,0xb486a4d,0x118a92ce18,0xb521558,0x3ce1be9,0x152ab3f6fc,0x1199938b8e,0x5ea65bf6f,0x152ab3f25d,0x30d9fc36d,0x118a8b98ae,0xb4adfee,0x3c6e67f,0x118a92c8a7,0x118a92c8d1,0x5ea65b7a9,0x119993848f,0x11999384b9,0x12ced261,0x12ced199]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 32) (nx := s5_x_4) (decHints s5_P 153 [0x18659cb80db890d49391fb398eb10d83,0x90fb438691b0a98888eb41b9b451b099,0x9a398887beb08980de95d9055c90e976,0x2980a0aa0140d60bf90db630d4598f90,0x28591b2a12d94b0a1982a32f99b6959,0xea8b1a765bba463660d360e92b480b3a,0x3bca05515cb580240d5b3a03776b2a13,0x3bda012929]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 51 = s5_d_5.length := by decide +kernel
def s5_d_6 : List (List Nat) := decSt W_tab 398 [0x118a92c7ef,0x118a92c7e6,0x118a92d766,0x13989f5614,0x3ce1d70,0x8387ffb4,0xb4868b8,0x118a92c7e5,0xb486415,0x118a92c7e0,0xb520f20,0x3ce15b1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelNA s5_T 6 s5_d_6 := levelStepA_fast (nl := 51) (nx := s5_x_5) (decHints s5_P 228 [0x1222441031888b284910d84b22280cb1,0xd19a1e91d9134410121691db217a81c9,0xdc93bb001a30a3f98003aa3132db0920,0x44397a83949882a300bacb3d940d00a0,0x59ba193be93e244fa18850d394da4aa1,0xa3db443061d323e0d198884a2250d598,0xd8a81d6371d3db384b1b60d32a7339,0x180013a1d2831d787bb0d1b23ea673b7,0xa91d1d51c1d183b6b1bfa6b113b0a18b,0x1e0800051d293b1bd0d82129ca5cb55a,0x2b1b3b1be0d2b203beb70dab70db9]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 12 = s5_d_6.length := by decide +kernel
def s5_d_7 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelNA s5_T 7 s5_d_7 := levelStepA_fast (nl := 12) (nx := s5_x_6) (decHints s5_P 22 [0x69088889b2db804db085b2024b279]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 8 := lowSearchA s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 9910603678816504201
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,8,128]
def s6_QM : List Nat := [2,4,16,32,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,4,1,2]]
def s6_d_3 : List (List Nat) := decSt W_tab 398 [0x4fcb0c,0x26ded,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 5 [0x83810]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9476562641788044163
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,128]
def s7_QM : List Nat := [4,8,16,32,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,5,2]]
def s7_d_3 : List (List Nat) := decSt W_tab 398 [0x272a1,0x27290,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 5 [0x43210]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 11502087481254191007
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,2,4,8,16,128]
def s8_QM : List Nat := [32,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,1,2]]
def s8_d_2 : List (List Nat) := decSt W_tab 398 [0x12b6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelNA s8_T 2 s8_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := decSt W_tab 398 [0x27298,0x26ded,0xc18f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 1 [0]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 398 [0x2728c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x83810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9434622230298264302
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SlicePropA s9_R s9_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[0,1,3]),(18374966859414961920,5,[0,1,2]),(17361641481138401520,5,[0,1,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[(0,0,2)]),(0,[(0,0,2)]),(3,[]),(0,[(2,1,0)]),(0,[(2,0,0)]),(0,[(2,2,0)]),(2,[]),(2,[(2,0,0)]),(2,[(2,1,0)]),(2,[(2,2,0)]),(3,[(2,0,0)]),(3,[(2,1,0)]),(3,[(2,2,0)]),(2,[(0,0,1)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,2,3,5,6,7,9,15],[0,4,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,32768]
def s9_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 18 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,6,1,10,8,21,18,3,20,7,9,28,29,12,15,19],[4,23,25,26,27,31,33,38,39,40,22,24,30,32,11,13],[37,14,5,34,35,36,16,0,41,42,43,44,45,47,48,50],[51,53,54,55,57,58,59,60,63,64,69,70,71,17,46,49],[52,56,61,62,65,66,67,68]]
def s9_d_3 : List (List Nat) := decSt W_tab 398 [0x3ce16a2,0x12cedbde]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 398 [0x620b2ac,0x3af3ee166,0x12dade35,0xb4b0543,0xb520fea,0xb4afd7d,0x12cef6e9,0xb52227d,0xb67e1d3,0x7a5e467,0x31913addc,0x4b33df1c,0x4b33d75f,0x4b38ace5,0x12dade78,0xb7656d9,0xb5215b8,0xb4ae04e,0xb521045,0xb548afe,0x3d0918f,0x12d87ca9,0x7a371dd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 3 [0xfa86]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 23 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 398 [0x118a92c7f2,0x11d1f88997,0x118a92c839,0x118a8ba83f,0x1199939b1a,0x5ea65cefb,0x118ce7cfa0,0x118a8b9a41,0x5ea65c0fd,0x1539c5904e,0xb520f3d,0x11999f904e,0xb520f38,0x1199938d21,0xb4ae181,0x12cedaed,0x118d60a9e8,0x1199938701,0x5ea71c42a,0x118a92c7ed,0x118a8b9409,0x11999386e4,0x118a92d76a,0x118aa3b341,0x5ea7dd9fd,0x622cac528,0x4b33df18,0x118a92cfa4,0x118a92c7e7,0x118a979d6d,0x11999f9048,0x149faa7064,0x118ab70e04,0x118ab70961,0x149fd85cf0,0xb765544,0x11d1f8898d,0xb7650a1,0xb520f80,0x118a92ce1d,0xb486a4d,0xb521558,0x3ce1be9,0x118a92c895,0x118a92c8d5,0x1199938b8e,0x5ea65bf6f,0x118a8b9963,0x118a8b99d5,0x118a8b99a3,0x118a92c7e5,0xb4adfee,0x3c6e67f,0x12ced199]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 23) (nx := s9_x_4) (decHints s9_P 123 [0x8eb3b019eb121b0eb89572fb7fb82682,0x158aa09082c9293a03b89c949905b948,0x6a8e9149713921328849888839109fa1,0x8a40e947a8ba15a12da590be91559d93,0xb8a1469698a98f930296a0b8a105b198,0x80a311b7a0bf934db591]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 54 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 398 [0x118a92c7ef,0x118a92c7e6,0xb520f26,0x118a92c7e2,0x118a92d766,0x118a92cfa0,0x118ab70e00,0xb765540,0xb4868b8,0x118a92c7e5,0xb486415,0xb520f20,0x3ce15b1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 54) (nx := s9_x_5) (decHints s9_P 217 [0xa9821212000323a2885080bdb0003612,0xb6e9898d9004a289492e089392c92b91,0xd21a2113228238f908a3da1e013928e,0x2823888830d320d33125b491b0610d10,0x81d233739277b312870d1120d1271d21,0x70d6a40d9a1a4e03391d28890d7330d3,0xd9453b1d1208f0d6ae0d9a8c0d009a1b,0xbbb59e1d69d1d4884b1ba0d5950d698b,0xe131d5921d69d0d40f1d692b80d4f945,0xe341d7a4b2be0d3b017a60d190a19eb5,0x41dea4b2bf0d5b03ea10d295bfb29bb4]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 13 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelNA s9_T 7 s9_d_7 := levelStepA_fast (nl := 13) (nx := s9_x_6) (decHints s9_P 22 [0x4a349188b9018cb3fb12a0508fb06]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 8 := lowSearchA s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 9268267980697862303
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,4,[1,2,3]),(14757395258967641292,4,[0,2,3]),(17361641481138401520,5,[0,1,3]),(71777214294589695,5,[0,1,2])]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,1,0)]),(2,[]),(3,[(2,1,0)]),(3,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[0]],[0,1,2,3,4,7,15],[5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,16,128,32768]
def s10_QM : List Nat := [32,64,256,512,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,5,0,1,2,6,4,9,7]]
def s10_d_4 : List (List Nat) := decSt W_tab 398 [0xb486a4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 398 [0x118a92c7ef,0xb486415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 7 [0x6458882]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 2 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 2) (nx := s10_x_5) (decHints s10_P 22 [0x11004b37200110001100025]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 166072770328658510
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceDA := [(1085102592571150095,4,[0,1,3]),(71777214294589695,4,[1,0,2])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[0,2],[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,64,512]
def s11_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_4 : List (List Nat) := decSt W_tab 398 [0xb486415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 6 [0x808880]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 9226327569208082442
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[1,3,15],[0,2,4,5,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32768]
def s12_QM : List Nat := [1,4,16,32,64,128,256,512,1024,2048,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 8191 3 13 8192 67117057 549755813887 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x6e0]) s12_cfg (LevelNA_nil s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9479940393048966031
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,3,7,8,9,15],[4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,128,256,512,32768]
def s13_QM : List Nat := [16,32,64,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9260105081817301122
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,128,32768]
def s14_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 8191 3 13 8192 67117057 549755813887 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 398 [0xb4868b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x6e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9226346192186282234
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (14757395258967641292,8,[0,2,3,4]) := mkSliceA (w := 2) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (225176545447116,5,[0,2,3]) := mkSliceA (w := 2) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (9838263505978427528,5,[2,3,4]) := mkSliceA (w := 3) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (280375465148160,5,[2,0,1]) := mkSliceA (w := 8) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (14355442858917939,4,[0,2,4]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (281470681808895,8,[2,0,1,3]) := mkSliceA (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (14757170082422194176,5,[0,2,3]) := mkSliceA (w := 18) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (56294136361779,4,[2,0,3]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (264913582878960,5,[0,1,3]) := mkSliceA (w := 4) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (11574427654092267680,4,[1,3,4]) := mkSliceA (w := 5) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (18374966859414961920,6,[2,0,1,4]) := mkSliceA (w := 8) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SlicePropA s15_R s15_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SlicePropA s15_R s15_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceDA := [(14757395258967641292,8,[0,2,3,4]),(225176545447116,5,[0,2,3]),(9838263505978427528,5,[2,3,4]),(17294086455919964160,5,[0,1,4]),(12297641735351828480,5,[1,2,3]),(280375465148160,5,[2,0,1]),(14355442858917939,4,[0,2,4]),(281470681808895,8,[2,0,1,3]),(14757170082422194176,5,[0,2,3]),(56294136361779,4,[2,0,3]),(17361641481138401520,7,[0,1,3,4]),(3689348814741910323,6,[0,2,3,4]),(18446462603027742720,6,[0,1,2,3]),(264913582878960,5,[0,1,3]),(11574427654092267680,4,[1,3,4]),(12297829382473034410,6,[1,2,3,4]),(18374966859414961920,6,[2,0,1,4]),(57421771435671756,4,[0,2,4]),(13889313184910721216,4,[0,3,4])]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,3),(1,2,5),(2,6,0)]),(1,[(2,2,0)]),(2,[(1,1,2),(0,0,3)]),(3,[(1,0,2)]),(4,[(2,1,0)]),(3,[(2,1,0)]),(3,[]),(3,[(2,2,0)]),(4,[(0,0,2)]),(4,[(2,2,0)]),(3,[(1,1,2)]),(3,[(2,0,0)]),(2,[]),(5,[]),(0,[(0,0,2),(0,1,3),(1,5,2)]),(6,[]),(7,[(0,1,3),(0,2,3),(2,1,0)]),(7,[(0,1,3),(0,2,3),(2,5,0)]),(4,[]),(1,[]),(0,[(1,2,3),(2,1,0)]),(8,[]),(8,[(2,1,0)]),(4,[(0,0,1)]),(0,[(0,1,2),(0,1,3),(1,5,2)]),(0,[(0,1,3),(1,2,4),(2,0,0)]),(0,[(0,1,3),(1,2,4),(2,2,0)]),(0,[(0,1,3),(1,2,4),(2,1,0)]),(0,[(2,1,0),(1,4,2),(0,0,5)]),(9,[]),(10,[(0,1,2),(1,4,3)]),(11,[]),(12,[]),(11,[(2,1,0)]),(7,[(2,1,0)]),(0,[]),(10,[]),(13,[]),(14,[]),(15,[]),(2,[(2,1,0)]),(2,[(2,2,0)]),(2,[(1,1,2)]),(2,[(0,0,2)]),(2,[(2,0,0)]),(16,[]),(7,[]),(4,[(2,0,0)]),(11,[(2,0,0)]),(5,[(2,1,0)]),(7,[(0,1,0),(0,2,3)]),(8,[(0,0,1)]),(7,[(0,1,0),(2,4,0)]),(13,[(2,0,0)]),(0,[(0,0,1),(2,1,0),(1,5,3)]),(7,[(0,1,0),(2,2,0)]),(0,[(0,0,1),(2,3,0),(0,5,1)]),(10,[(2,1,0)]),(7,[(0,1,0),(2,3,0)]),(7,[(0,1,3),(0,2,3),(2,4,0)]),(7,[(1,1,0),(0,1,3),(0,2,3)]),(17,[]),(10,[(2,1,0),(2,3,0)]),(13,[(0,1,2)]),(7,[(0,2,3),(2,1,0),(2,4,0)]),(5,[(2,2,0)]),(8,[(2,2,0)]),(0,[(2,2,0),(2,3,0)]),(7,[(0,1,3),(2,0,0)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(2,1,0)]),(7,[(0,1,3),(0,2,3)]),(7,[(0,1,3),(2,1,0)]),(7,[(0,1,3),(2,2,0)]),(7,[(0,1,3),(0,2,3),(1,1,5)]),(7,[(0,1,3),(0,2,0)]),(7,[(0,1,3),(0,0,3)]),(7,[(0,1,3),(0,2,3),(2,0,0)]),(0,[(1,2,3),(1,1,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,0,2),(1,4,3),(2,0,0)]),(7,[(0,1,3),(0,2,0),(0,5,3)]),(18,[]),(7,[(0,2,0),(2,1,0)]),(10,[(2,0,0),(2,1,0)]),(7,[(0,2,0),(2,3,0)]),(0,[(0,0,2),(1,2,3),(0,1,5)]),(0,[(0,0,2),(1,2,3),(2,1,0)]),(0,[(0,0,2),(0,1,3),(1,4,5)]),(7,[(0,2,3),(2,1,0)]),(7,[(0,2,3),(2,0,0)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(2,0,0)]),(0,[(0,1,2),(2,1,0)]),(0,[(0,1,2),(2,3,0)]),(0,[(1,2,3),(0,1,4)]),(0,[(0,1,3),(2,0,0)]),(0,[(0,1,3),(2,2,0)]),(0,[(0,1,3),(2,1,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,2,0),(0,4,0)]),(0,[(2,2,0),(0,4,1)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,1,0),(1,4,2)]),(13,[(0,0,2),(0,1,2)]),(0,[(2,1,0),(1,4,3)]),(0,[(2,1,0),(2,3,0)]),(8,[(0,0,2)]),(7,[(2,1,0),(2,2,0)]),(7,[(2,1,0),(2,0,0)]),(7,[(2,1,0),(2,3,0)]),(7,[(2,2,0),(2,0,0)]),(7,[(2,0,0),(2,3,0)]),(7,[(2,2,0),(2,3,0)]),(13,[(2,1,0)]),(0,[(2,1,0)]),(13,[(2,2,0)]),(7,[(0,2,0),(1,1,4),(0,5,3)]),(7,[(0,2,0),(0,4,3),(2,1,0)]),(7,[(0,2,3),(2,4,0),(0,5,0)]),(7,[(0,2,0),(2,4,0),(0,5,3)]),(7,[(0,2,0),(0,4,3),(2,0,0)]),(7,[(0,2,0),(0,4,3),(2,3,0)]),(7,[(0,2,0),(0,4,3)]),(7,[(0,2,0),(2,1,0),(0,5,0)]),(0,[(0,1,3),(2,0,0),(2,1,0)]),(7,[(0,2,0),(2,1,0),(2,4,0)]),(7,[(0,2,0),(2,1,0),(2,3,0)]),(0,[(0,1,3),(2,1,0),(2,2,0)]),(7,[(0,2,0),(2,4,0),(2,3,0)]),(0,[(2,0,0),(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,1,0),(2,3,0)]),(0,[(2,1,0),(2,2,0),(2,3,0)]),(0,[(1,2,3),(2,0,0)]),(0,[(1,2,3),(0,1,4),(2,0,0)]),(0,[(1,2,3),(0,1,4),(2,1,0)]),(0,[(1,2,3),(0,1,4),(2,2,0)]),(0,[(1,2,3),(2,0,0),(2,1,0)]),(0,[(1,2,3),(2,0,0),(2,2,0)]),(0,[(1,2,3),(2,1,0),(2,2,0)]),(0,[(1,2,3),(2,2,0),(0,5,0)]),(7,[(0,2,3),(1,4,0)]),(7,[(0,2,3),(1,1,4)]),(7,[(0,2,3),(2,4,0),(2,0,0)]),(0,[(0,1,3),(2,0,0),(2,2,0)]),(7,[(0,2,3),(2,1,0),(2,0,0)]),(1,[(2,0,0)]),(0,[(2,0,0),(2,2,0),(2,3,0)]),(7,[(0,2,3),(2,0,0),(1,5,4)]),(7,[(0,2,3),(2,0,0),(2,3,0)]),(0,[(2,2,0),(0,4,3),(2,1,0)]),(7,[(0,2,3),(2,4,0)]),(0,[(2,1,0),(1,4,3),(2,2,0)]),(0,[(1,1,2),(2,3,0)]),(7,[(2,1,0),(2,2,0),(2,3,0)]),(7,[(2,1,0),(2,2,0),(2,0,0)]),(7,[(2,1,0),(2,0,0),(2,3,0)]),(7,[(2,2,0),(2,0,0),(2,3,0)]),(8,[(2,0,0)]),(0,[(2,0,0),(2,1,0),(1,5,3)]),(0,[(2,0,0),(2,3,0),(0,5,1)]),(13,[(0,0,2)]),(10,[(0,0,1)]),(0,[(0,0,1),(2,1,0)]),(0,[(0,0,1),(2,2,0)]),(0,[(0,0,1),(2,3,0)]),(7,[(0,1,2),(2,0,0)]),(7,[(0,1,2),(2,3,0)]),(0,[(2,2,0)]),(7,[(0,1,2),(2,1,0)]),(0,[(0,0,1),(2,4,0)]),(7,[(0,1,0),(0,4,3)]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(1,1,3)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,3,0)]),(0,[(0,0,1),(1,2,3)]),(7,[(0,1,0),(2,1,0)]),(0,[(0,0,1),(0,1,3)]),(5,[(0,1,0)]),(7,[(0,1,3),(2,4,0)]),(7,[(1,1,0),(0,1,3)]),(0,[(2,0,0)]),(10,[(2,0,0)]),(0,[(0,0,2)]),(7,[(1,1,0),(0,2,3)]),(7,[(1,1,0),(2,3,0)]),(0,[(0,0,2),(2,3,0)]),(7,[(0,1,3)]),(0,[(1,2,3)]),(0,[(0,0,2),(1,2,3)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(7,[(2,1,0),(0,4,3)]),(7,[(1,1,3),(2,2,0)]),(7,[(1,1,3),(2,0,0)]),(7,[(0,2,0),(2,4,0)]),(7,[(0,2,0),(1,1,4)]),(0,[(1,1,2),(2,0,0)]),(0,[(1,1,3),(2,2,0)]),(0,[(2,0,0),(2,3,0)]),(7,[(0,2,0),(2,0,0),(2,3,0)]),(7,[(0,2,0)]),(7,[(0,2,0),(2,4,0),(2,0,0)]),(7,[(0,2,0),(2,3,0),(1,5,4)]),(5,[(0,2,0)]),(7,[(0,2,3)]),(0,[(1,2,3),(2,2,0)]),(0,[(1,1,2),(2,2,0)]),(7,[(0,0,3),(0,2,4)]),(7,[(0,0,3),(2,1,0)]),(7,[(0,0,3),(2,2,0)]),(0,[(1,1,2),(0,0,4)]),(7,[(2,1,0),(0,4,0)]),(7,[(2,1,0),(0,4,2)]),(7,[(2,1,0),(1,4,3)]),(0,[(1,1,3),(2,0,0)]),(7,[(2,3,0)]),(7,[(2,0,0),(1,4,2),(2,3,0)]),(7,[(2,0,0),(2,3,0),(1,5,2)]),(5,[(2,0,0)]),(7,[(0,1,2)]),(7,[(0,1,0)]),(7,[(0,1,0),(1,1,3)]),(7,[(2,2,0)]),(7,[(1,1,0),(2,2,0)]),(7,[(1,1,3),(0,2,0)]),(7,[(0,0,3)]),(7,[(2,0,0)]),(7,[(0,2,0),(1,4,3)]),(7,[(0,0,3),(2,4,0)]),(7,[(1,0,3),(2,1,0)]),(7,[(1,0,3),(2,2,0)]),(7,[(2,1,0),(1,4,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[1,3,4,5,6,7,12,15,17,19,31],[0,2,8,9,10,11,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,4096,32768,131072,524288,2147483648]
def s15_QM : List Nat := [1,4,256,512,1024,2048,8192,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 236 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,15,12,18,31,45,39,11,13,38,36,29,21,37,8,32],[5,19,82,35,40,7,3,48,33,46,4,9,23,10,185,61],[44,30,116,34,47,57,169,49,41,90,43,89,65,163,103,111],[71,22,85,184,99,53,208,67,84,107,114,113,186,20,110,112],[83,190,97,100,66,152,68,109,62,204,175,182,58,17,120,177],[63,124,59,70,219,236,50,263,193,230,237,16,64,104,245,101],[172,238,240,244,247,252,414,149,251,269,72,96,194,198,239,241],[246,248,262,77,144,167,243,106,202,224,229,242,253,261,305,363],[73,134,168,176,191,249,254,270,271,273,286,294,296,303,304,28],[320,331,334,55,69,377,385,386,75,81,143,223,250,255,256,279],[295,297,301,307,308,312,313,314,319,325,369,378,383,387,452,491],[165,258,260,264,265,266,267,275,282,284,285,287,289,290,291,293],[298,300,310,329,330,332,333,52,359,380,416,433,498,506,507,508],[509,514,523,528,529,530,119,226,272,274,278,280,281,283,288,292],[306,311,315,317,326,341,364,375,376,379,384,74,392,418,437,440],[446,468,521,525,535,88,593,92,95,631,632,691,102,706,708,710],[829,839,131,897,1078,268,276,277,302,309,316,318,323,324,327,336],[337,340,347,361,362,372,373,382,394,412,413,415,417,420,424,431],[432,434,79,449,458,461,463,464,466,474,475,489,492,493,497,520],[522,524,533,545,546,549,98,707,709,715,724,764,826,847,899,900],[927,952,953,961,964,146,1080,1188,1204,189,257,299,339,358,360,368],[370,374,390,391,408,409,410,411,419,425,426,76,428,429,435,436],[438,441,442,443,445,447,448,453,455,456,460,462,467,473,484,488],[490,495,496,500,515,516,518,519,527,531,532,536,543,547,548,583],[595,596,601,603,608,681,696,699,703,713,744,765,773,791,822,828],[840,842,851,852,853,854,855,881,882,885,891,133,901,914,926,931],[937,948,954,960,962,984,985,1027,1030,1031,1033,1034,1066,1109,1136,1139],[1153,1161,155,1164,1178,1179,1200,171,321,322,328,335,343,344,346,356],[357,371,381,393,395,399,400,404,421,430,439,444,450,454,459,465],[472,476,477,479,480,481,483,494,499,510,513,526,534,537,538,540],[550,551,552,554,564,569,570,584,594,597,600,602,609,611,624,633],[637,638,641,645,652,661,664,666,668,673,684,694,695,698,705,717],[718,723,731,732,734,737,738,747]]
def s15_d_2 : List (List Nat) := decSt W_tab 398 [0x149e4,0x443c0,0x2e136fc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelNA s15_T 2 s15_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_2 : 3 = s15_d_2.length := by decide +kernel
def s15_d_3 : List (List Nat) := decSt W_tab 398 [0x570ebe,0x57136d,0x10fbe6,0x43b89e,0x43bd4d,0x10fbe7,0x37040,0x446cc,0x510cf1,0x3c6fb08,0x3d2eb8c,0x3ed81f8,0x4c4a01c,0x6a8093c,0x5c4d591,0x3d2ec64,0x3f752a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelNA s15_T 3 s15_d_3 := levelStepA_fast (nl := 3) (nx := s15_x_2) (decHints s15_P 4 [0x880ed2d]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 17 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := decSt W_tab 398 [0xe17e9182,0x7c58a23f,0x7c58a6e3,0x7c128f09,0x4768379a,0x47683c49,0xb9d01ca,0xb521c86,0x7c454c1f,0x7c4550c3,0x7c128f0d,0x3fe43e2a,0x3fe442d9,0x3d39364,0x3d35f3c,0xf0ad3db,0x3d35e47,0x7c0503c1,0xf0a7e9b,0x3daa9bb,0x3daa74f,0x3daa659,0xb89a705,0xb56e59f,0x15d7b3cd2,0x47cb61d2,0x9dfefb4b,0x15d7b4480,0x874c6f12,0x8788cfb2,0xb9cfcf2,0x4830d354,0x476b73fc,0x15d7b559a,0xb8246ed2,0x929006ce,0x928fee35,0x3ed81fe,0x118a92c834,0x5ea71c47c,0x5ea65bb18,0x118a979dbc,0x5f1e9b4d5,0x3fe4d7d2,0x17622e83cc,0x6354d8329c,0x5f1e9b488,0x640df7904,0x15d7bdff8,0x15d7b4484,0x15d7b3cc7,0x15d89bd58,0x21f55a47f5c,0x3d2eb8c,0x5f1e9c5b3,0x405e862,0x405b9e7,0x693c8952,0x6978e9f2,0x3fe47141,0x4042866c,0x3ffa4332,0x3da77d9,0x3fe442da,0x3ffa7364,0x27ed5881c,0xe3dbcff849,0x928ff42f,0x929e74c0,0x3d2f1ca,0x5f1e9bc54,0x928fee06,0x92926cea,0x3c6e9f4,0x1a52cb62,0x5f1e9c5bd,0xa1981be6,0xa197ed6b,0x5c26a39,0x5582e04,0x3c6f41b,0x27752cef6,0x6af494a,0xe179b5c2,0xe18fe64c,0x490ac7930,0x69b0a54bc,0x118aa3b390,0x69b1b4018,0xc682c04,0x27ed45f42,0xb89a736,0x62a538d01,0xb8a502c,0xb8a5030,0xb89ad0a,0xb89cd98,0x693ca855,0xb873c5d,0xbae91a8,0xbae91ac,0xb4c1882,0x1b3f51213,0xb53f170,0x9215877]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 17) (nx := s15_x_3) (decHints s15_P 43 [0xa3d0b35d80b864d8880bd2d8d2d88d2d,0x4d0b63d894d80b63d000c63d84d882b8,0xd3d3bc3dc3d94d5bb3d0e100c47d2b8]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 105 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := decSt W_tab 398 [0x1349bf4168,0x79a917549,0x1a4b53f8619,0x135c7f8a98,0x135c893100,0x2da487c6b81,0xe3dbcff7b7,0xfb3a1f8693,0x61412ae73,0x17ed5ebfa5,0x613ec0233,0x17b13ef425,0x11f0014fa2,0x640d38383,0x635c511e30,0x6358c0e495,0x12285cb3a4,0x12285f1e6a,0xfb3a1f9abb,0x176229af21,0x2253c3778a3,0x118a92c841,0x13b6b1b4b1,0x1769b27db7,0x1769a67a05,0x17712babab,0x6f0405feb6,0x6f9e1777e6,0xe3dbcff7ae,0x1765f7d33a,0x17c3d624ca,0x1769a54909,0x118a941497,0x1769a679d2,0x11ca6d6289,0x11b3e19235,0x118e6aa953,0x4622b8a703,0x1769d6d122,0x1769d6e548,0x635c4ef95c,0x635c4de63a,0x635c4dabc5,0x635c4dbdf3,0x635c5028a2,0x635c8c830e,0x11c2e9691a,0x1769a67a43,0x1769a695ce,0x1769e2d450,0xb5269cc0b0,0x11a117a29d,0x1769c36e92,0x1769e2e6de,0x1769c393f7,0x118e6b0380,0x176b463582,0x118e6ab17a,0x1766019715,0x118e6ab107,0xb52690bd73,0x118e6a99c7,0x1769e2e72a,0x15e92e527be,0x11ec3f44ef,0x28ecc628b3,0x13ba7fb486,0xb52690d96d,0x118e961873,0xb52e14d2d9,0x1d3dc3de5b,0xb522ebc057,0xbe3e9183f,0x164669ab013,0x17622e83bc,0x1762227a5d,0xc151c752b0,0x7c58a234,0x6f7c371ca3,0x6f7c372147,0x12031d5153,0x12031d5911,0x1202d26bb1,0x6f0b7b7c2e,0xc133b76cf0,0x176229b5fa,0x176229baa9,0x7c454c14,0x63cd095083,0x63cd095527,0x17622e902c,0x17622ea146,0xf0a68d2,0xc0ce46b138,0x17da5fb771,0xc0ce46b0d5,0x17622e9031,0x176235d843,0xf0a6d81,0xc0ce4de815,0xc0ce4de7cd,0x118a93700c,0x118a933be4,0x1769a46f61,0x118a933aef,0x5e0e62b01,0x120309f683,0x1202d734cd,0x635c4dab69,0x185de52d47,0x18d47dc05dd,0x1769a402d1,0x118a8c05cb,0x118a8c035f,0x118a8c0269,0x118a8b9c81,0x185de52e12,0x18d47dd4177,0x5df3b5b91,0x1225ba3c08,0x79a964ad2,0x1a4bcc382a4,0x640d36f5e,0x6358a1949c,0x2da4881410a,0xe3dbcff7ba,0xfb3a1f8696,0x17627e4e84,0x65eef5e72,0x1990d95b684,0xe3dbcff7c5,0x17c3d624e1,0xf5e61a3702,0x6f0fa0a636,0x47cb61ce,0x6f0bdea02e,0x1224b52ce3,0x6f0b7c5ee4,0x118bf3abd7,0x5000becbb88,0x6f9e5d97d4,0x6f9e08ff0c,0x6f9e08f74f,0xf56294aa07,0x6f9e36e87c,0xf5a9f59627,0x1224ef33bc,0x1224ef2f19,0x1224a441b9,0x17fc5a9fca,0xf5a26a68af,0xf5c8057bba,0x5e349e1f1d2,0xf5c80a5142,0x5e349e6c75a,0x1762227b46,0x65f09f4de,0x6f0420a142,0x6f43dbbd3c,0x61b3f904b,0x6f0b9672b4,0x65fb0c370,0x704730e438,0x65f13a7b4,0x6f52efc5f0,0x118f3a39b62,0x7304a8000ea,0x9a4ea82ba,0x4ff88699dd4,0xe3dc16179c,0x5eef95ab374,0x7362216e6fa,0x65eef5e7d,0x65eef6ade,0x65ee35513,0x5f1e9b495,0xd26b8b2864,0x6f04061bf0,0x6f1a85f26e,0x5f1e9c57d,0x6f0455c974,0x6f040d44f3,0x6f1a99313c,0x6f03f9f51a,0x6f07cf4fa2,0x5df3322b1,0x6f043655ba,0x6f65ad9fb4,0x389a2b019d4,0x28ecbc7c2f,0xa7eddc46a,0x661df128e,0x120e18554e,0x120e18ba10,0x703bdee4ac,0x70128908c4,0x6f1a85e154,0x6f0b7b901e,0x118ab23403,0x118addc526,0x118addb5ad,0x118aa3b39d,0x6f0b7b7d89,0x6f0b9613e4,0x6f04121a75,0x6f0b7e05c6,0x118a8bab85,0x11b3e16cff,0x604b3a26d,0x6f83bb1604,0x6f83bb0e47,0xcc7d745f97,0x10cc136620c,0x118addbd60,0x118addb5a3,0x118a979dc9,0x6fad1f6ac0,0x6f0b7b7d7f,0x6f0b89fe10,0x6f040604a1,0x6f0b7b7756,0x6f0b7df63a,0x118a8b9bf9,0x11a1177d67,0x5f1e9b2d5,0x6f0b7bccc0,0x118b1077df,0x118addbbd9,0x118a92ce79,0x120e185b40,0x65eea8f21,0x118a8b990f,0x120e1125d6,0x65ee359b7,0x1199941a96,0x5ea664e77,0x6f0b879e2e,0x6f0403a4bf,0x6f0c5030d8,0x6f130b8fd9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelNA s15_T 5 s15_d_5_0 := levelStepA_fast (nl := 105) (nx := s15_x_4) (decHints s15_P 141 [0xda3d698823d698d9d2dd2d898888200c,0x3d69690b693a0b864d4b23d2b93d2b23,0x704d87c3d787ba3d63d2bb3dc3d6988b,0x2f89e5d28974d85b94d804d3bd5d8d3d,0x98857d8b0b84dcb63d4b0b8d5d0b57d2,0x155de913be9693b69e00c83b69a8d690,0x9355d855da4d833d55df2d1855da4de9,0x23d9b6969f2d3b696999855de9e9f2d6,0xe9eb0ee98b8d3be9c8d893d52db8d33d,0x8d8dd8d098bb]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := decSt W_tab 398 [0x6f048889f9,0x6f07d6850d,0x4830cd1c,0x1d3d89dc15,0x17622e83ef,0x17623a99c3,0xe3dc71e8f6,0x614699169,0x1874739ba6,0x613c2caff,0x5ea6656b3,0x17712b22da,0x614129594,0x17ed381680,0xe3dbcb3afa,0x1762492652,0x640eb8e86,0x637e2204cc,0xe3dbd0072e,0xfb3a37a5be,0x1762b850e4,0x17c3ee43fe,0x61412a6ae,0x17624926dc,0x17ed52acec,0x6668dfabf,0x1769fd7a6b,0x11e70fec6cc,0xe3dbdc2656,0x1762b861fe,0x614347d5e,0x17629b60ca,0x1821ee728c,0x69b29c05f,0x61475c012,0x1762492751,0x1887642664,0x7009f7437,0x640fa0f1e,0x11e47cf9722,0x11e878ab31c,0x61b3f9086,0xe3dbea8e16,0x929006ca,0x613e23689,0x613e242ea,0x613bb96f1,0x176249376c,0x17a2045366,0x61b3fa139,0x17631de626,0x176235ca41,0x17a2179234,0x61b52e007,0x1762227a2a,0x1765f83516,0x5df3382e9,0x17a2a151a2,0x17c3fcc496,0x6930385eb3,0x61b3f9031,0x121954afaa,0x121954a031,0x118aa3b396,0x11c301824a,0x11b3e1daa2,0x1769be993a,0x11b3e1d9a7,0x1769bef7c8,0x176a4382e9,0x38993c0ab34,0x11b47e7f43,0x17b1184b00,0x640df78b2,0x636b581534,0x12e43ff394,0xfb3a4fd610,0x21f559fb140,0x635527fa38,0x21f559fa982,0x642479cc6,0x640daa335,0x5ea65bb29,0xa3a74ffe74,0x6363d42cde,0xe3dbd18d68,0xe3dbcb29e4,0xe3dbcb2227,0xe3ead7ea88,0x5ea71c482,0x46252c4717c,0xfb3a26ba6d,0xfb3a26c6ce,0xfb49277964,0x5ea65bb33,0x12e43ff6b0,0x635c4de636,0x1762227aa9,0x121954a7e4,0x121954a027,0x118a979dc2,0xe3dc915ca8,0x3e12e07b1da,0x1762f01bce,0xe3dbf440e4,0x17622e8478,0x176252d18f,0x64103c1f4,0x63a3c1f9d0,0xe3dbf440ec,0xfb3a4fd92c,0x613ebe95f,0x613ebee03,0x613c7acdd,0x5dcc2b13c0,0x176252cdba,0x17622ea15f,0x17b1185c1a,0x62a53a9ed,0x176235d857,0x17b11f9312,0x62a5ae0e5,0x1762307050,0x1778c249fe,0xb56e028eb0,0x80a15de68b,0x614346c44,0x1821d3dc20,0x61475aef8,0x1887498ff8,0x11e5e34d734,0x6354f2d522,0x6394adf11c,0x61b3f9043,0xe3dbd01082,0xfb3a462656,0x17631dd50c,0x17627e5f9e,0x118d593b5a2,0x18bbd6dcc0,0x63600fb473,0x64ae808b90,0x21f55a47f0a,0x21f55d748dc,0x15d7b4480,0x50549b36ad4,0x640df78bd,0x640df851e,0x640d36f53,0x5f1e9b499,0xa3aed3f7e4,0x6354d84fd0,0x636b58264e,0x5f1e9c575,0x635527fd54,0x3fe47136,0x6354df78d3,0x636b6b651c,0x6354cc290f,0x3fe442bb,0x6354cc28fa,0x6358a18382,0x5df3322a9,0x635508899a,0x63b67fd394,0x15ea1b0b9e4,0x28ecbc7c27,0x5f1eb962a,0xe3dbcff7b5,0xe3dbd00416,0xe3dbc3ee4b,0xe3f24fda94,0x5f1e9b48e,0xe3dbd13fac,0x3e1bcc4bc50,0xe3dbcff7a6,0x928ff5b4,0xe3dbcff7af,0x928fedf7,0x929e6e88,0xe3dbcff802,0x3d2eb92,0x46252c47498,0xfb3a2b8ff5,0xfb3a2b9c56,0xfb3a1f868b,0xfb50ab72d4,0x5f1e9b4a3,0x613c7bd98,0x613bba7cd,0x5d93c1403e,0x614176b1c,0x613cee69b,0x5d93d47f0c,0x613c7acab,0x613cef4bd,0x613bb96c2,0x5d810a9d72,0x1762227a9b,0x5581089,0x5f2183c36,0x28ecd7b100,0x17627e4e8f,0x176250606f,0x1778dc4cb8,0x5f2179a8b,0x1762228b44,0x1766126b1e,0x5df4db8f1,0x17625edad5,0xb51f18c735,0x17c3d635de,0xb53598bb2e,0x28ecd7126f,0x5f1e9c563,0x17de219cd7,0x17627e5333,0x17f4bc0ff0,0x66df75dc3,0x1763f0224e,0x176235ca12,0x5fd395d7d,0x1783fe0f62,0x5fd395d35,0x17625ee736,0x17c3e974ac,0xb535abf9fc,0x290ac2b6b3,0x1778c1fc42,0x5f1fd4a15,0x176235ef77,0x178414083e,0x5fd4f5611,0x1763c235cb,0x5df338c50,0x1763c235da,0x5df333a4a,0x1765f7ec04,0x5df3339d7,0xbd4e66dde]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelNA s15_T 5 s15_d_5_1 := levelStepA_fast (nl := 105) (nx := s15_x_4) (decHints s15_P 177 [0xd5a14d014dfb0bb5be9890d8e8d8fbe9,0xb8f5d89806d716de9806de914d0ee9f5,0xc99fdd2a3a4aeba8d89bf2d69f2de90,0x977d5a810c810cf2debf2d00e692bde0,0x8829d99db7ba8dcb14d09da8d83bd696,0x39d2b59d863d26d85b29d859db3d6988,0x79d897d1697bd146d6946d12b69d696b,0x6d09910c06d8a7da7d5a99d5a36d882b,0xd09b10ce983b56dab100c88bd5b99885,0x10ce7d910c8881b865d0916d990b2b66,0xd09f7d45d0918b7d89e7d0856d89bd8a,0xed8989d8997d88946d7787d0babd88ab,0x893]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := decSt W_tab 398 [0xb51f0cbdcb,0xb522e21862,0xbd4e5f947,0x5df332297,0x17622e9032,0x17625ee782,0x15e8b612e4a,0x63d117297,0x28ecbc7c15,0x1778c22c74,0x17c3e9ead4,0x15eecd87844,0x9dc4867543,0x5f1eb40a8,0x80b51e862,0xe3dbef6844,0xe3dbef63a1,0x622cabdc2,0x121954a65d,0x12195e5168,0x118a92ce72,0xe3dbcb2859,0x1219571bfe,0x118a8b9908,0xe3dbc3f2ef,0x1199938422,0x5ea664395,0x187835985e,0x1765f8890a,0x189a077ad6,0x1870b19eee,0x176235ca03,0x1762ce166e,0x189a1ab9a4,0x1870c4ddbc,0x1765f7d4b2,0x1a9d9ddafc,0x39c4acdcf5c,0x1765f89a24,0x1eac51faed3,0x4054a142094,0x1765f8b492,0x1aa81a3cc23,0x1769a4035e,0x118a8cdd9f,0x635c4dabc9,0x1769a40331,0x118fcb729b,0x180b398816,0x180b62863c,0x1aa45e0f7e,0x10cc1230bec,0x63fdf19ea0,0x635c4dabda,0x176a28ec82,0x176a291344,0x180b397577,0x180b47f608,0x17622e8a39,0x180b396f4e,0x180b3bee32,0x180b399610,0x180b784720,0xb5c8323380,0x1778ae63d1,0x1a3b3006e8,0x180c020cc4,0x180be77658,0x6143507bc,0x1822c590b0,0x21f56114820,0x613c2cb04,0x17712b2aa0,0x118aca6f06,0x635c6847c4,0x6354e44e55,0x11b3e16cf7,0x604b3a265,0x12285ca28a,0x1769e2e3c2,0x17622ee0be,0x15e92e5373e,0x11ec575def,0x17622e83f5,0x5f27aadb7,0x61412cf19,0x176288ce91,0x17ed9181b9,0x1215fa9bab,0x176279b382,0x666ccd119,0x4791aeb1ebc,0x12e43ffe76,0xf622461857,0x9a55756b2,0x479d30c7df4,0x21f56115302,0x613d3b660,0x17629b4e35,0x17623aa000,0x69b0337e1,0x178b7913a8,0x604b4617b,0x1c15173d72,0x12ff7c375e3,0x17627a3cdf,0x11e4f4509c4,0x11e47c11055,0x11b3e16d3a,0x604b3a2a8,0x1762b38c72,0x1762491a61,0x6c0bd9f8f,0x118aca785a,0x11e4f2b0eca,0x11e4f2b0ece,0x11ec3a82046,0x11e4f538a5c,0x11e47cf90ed,0x118ab23a76,0x11ca6d598a,0x61b3f8ef8,0x118ab2345e,0x11c31002c6,0x11c31008fe,0x118aad64c9,0x176a765dc6,0x17de219d15,0xc6a5f815ff,0x176a765dca,0x1769a4029e,0x1769a402c1,0x1769b086be,0x17622c8d4f,0x118a95a741,0x1769e2ed16,0x11ca770433,0x61b4939a1,0x118ab23a21,0x118f02d50f,0x5dfd50a7d,0x118a8bfc43,0x15e92e54092,0x11ec65de87,0x17624df5dd,0x622c3df11,0x11c2e9a10d,0x5da68b5ced,0x11c37f418a,0x11c2f34c1d,0x5da69507fd,0x118aad64bd,0x613c5590f,0x1769a4038b,0x176a7644fd,0x18a9277bd5,0x118ca423c7,0x1769a403c2,0x176a764b35,0x1769be99f8,0x18a927820d,0x1c1c1fe899,0x1769b07416,0x17622c7aa7,0x118a959499,0x177523fe2d,0x119d8d181f,0x5ee5f4d8d,0x118a95567b,0x4631b21939,0x118b1c93bf,0x178b826ac5,0x6c0a0a941,0x604bd4d63,0x118ee5d3df,0x5dfb8094d,0x118a8be99b,0xc0d32de41,0x5df575abf,0x123b67c9ec,0x11f03da0c4,0x118aca6740,0x635c5c31f0,0x6354d83881,0x11a1177d5f,0x5f1e9b2cd,0x118acb4ee6,0x118a92ce7d,0x11f0087580,0x640daa961,0x11999420ce,0x5ea6654af,0x6363ddc3b9,0x1d3d89dc0d,0xc743a27398,0x1228664448,0x118a92ce87,0xfb3a26c099,0x1199938437,0x5ea66643b,0x11c3f0d074,0x11c3f0d078,0x17622e8a89,0x118ba8c5b0,0x1349c416f0,0x79a964ad1,0x1a4adc79f60,0x1a4a643a5f1,0x1a4adb93f68,0x1a4adf7f078,0x764e65210e8,0x1a4bcc37f89,0x11a1177e12,0x1a4a6439fea,0x5f1e9b380,0x176252ea76,0x613ec65c4,0x17b1d9c120,0x118aad83f9,0x11c319d2fc,0x613ec06dd,0x1769e1035e,0x17625d09ef,0x1769a41be2,0x1769d78564,0xb526c12764,0x17b1463471,0x11d9af4e63,0x62a8183d1,0x118aca84ca,0x11f001544c,0x640d3882d,0x635c8a1e7c,0x635506250d,0x635c4dab9a,0x635c50dce4,0x15e92a8dfe4,0x6358c824e1,0x118e879027,0x6354cc41f6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelNA s15_T 5 s15_d_5_2 := levelStepA_fast (nl := 105) (nx := s15_x_4) (decHints s15_P 39 [0xd5a86d099d76dd936d08d08d32f76d89,0x909fddd51de8da9d52d866d0b06dd986,0x18d18d7f5d5ed14d4ed14d19f19d19de,0x6ed88]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := decSt W_tab 398 [0x5df59c595,0x135c7f8db4,0x135c8e0688,0x2da48814109,0x12285cb84e,0x12285f2314,0xfb3a1f9f65,0x176a7b1a8a,0x176a7b414c,0x3e12e2bfb14,0x1769a41bb2,0x17b118db96,0x1769d73ac4,0x11e4f38f3f0,0x11e47b4fa81,0x11a1177da2,0x5f1e9b310,0x635c4e4cca,0x635c4e4cce,0x63d0cb5e46,0x635c76c85c,0x6354f2ceed,0x118ab23a33,0x11ca6d5947,0x61b3f8eb5,0x12285cabde,0x123b67cd08,0x118a8b9ccf,0x635c4daba7,0x1769e565d4,0x635c4dabb5,0x635c8f14a4,0x48221d6ae18,0x76ab697c75c,0x640df79ee,0x47eeb24bf60,0x118aca9a8a,0x118aca9a8e,0xc6a6104330,0x118aca65bb,0x118a97a405,0x11f00d4b08,0x640df7ee9,0x118aca5fa7,0x118aca5f92,0xb89a6d2,0x11f0014332,0x640d37713,0x11a1181a3e,0x5f1ea4e1f,0x11f03da3e0,0xb89cd94,0x77665c5937c,0x635c4e5490,0x635cabeefc,0x635527f58d,0x63d0cb456f,0x635c4db183,0x6354d838b2,0x635c4e5494,0x635cabf534,0x635527fbc5,0x165752f39c,0x63d0cb4ba7,0x63d0d9cc38,0x635c4db16e,0x635c59d52a,0x6354d5dbbb,0x118a954701,0x635c4dd1fc,0x635c8c8940,0x15e92b4d6a0,0x636b61bd29,0x11a121286f,0x5f1f35ddd,0x635c506212,0x6354cc68a3,0x118a8bd3e9,0x635c50416c,0x6354cc47fd,0x118a8bb343,0x15e92a64fd7,0x15e92a8ceca,0x6358ad8e75,0x118e6cf9bb,0x6354cc30dc,0x5df3f2f29,0x118a8b9c54,0x635c4dab6a,0x118ac7f4df,0x11a1177dc2,0x636c4c2818,0x635c509244,0x11ec3f3bbf,0x28ecb7a82d,0x5f1e9fefb,0x5f1e9b330,0x1769d1ef2a,0x11d1f1753a,0x11d1f174c7,0x1769a4031d,0x12285cce0e,0x12285cce12,0xc743a276b4,0x12285c993f,0x12286b19d0,0x118a97a40f,0xfb3a2b9621,0x12285c932b,0x12285c9316,0x12285f11fa,0xfb3a1f8e4b,0x11a1177da7,0x5f1ea5dab,0x11c3f0d390,0x165b14f054,0x11c3f0d394,0xc6a5f3407b,0x118aad649a,0x11c2f315a2,0x613c54983,0x1769a4030f,0x17622ea100,0x1778c1b64c,0x17622c2d1c,0x1779a27f80,0x1778ae777e,0x118da45a78,0x52e3624eb10,0x52e2ea0f1a1,0x1769b28463,0x1ab7232047,0x17de21e13f,0x17622e8a5a,0x118c59360b,0x176a90e1a6,0x1769a403cc,0x17de219ce6,0xc6a5db2315,0x17de2dc0a2,0xc6a5db22cd,0xc6bc67043b,0x118a95b0a8,0x118a955ea2,0x1769b03dac,0x17622c443d,0x118a955e2f,0x119d75610e,0x5ee4794ef,0xb5268e463f,0xb5269a6a0a,0x17750bd285,0x119d74ec77,0x5ee4721e5,0x118a9546ef,0x15e92a676ac,0x118ac7faf3,0x11a121285d,0x1769e302da,0xb5269cef3a,0x15e92e52df0,0x11ec48e6ab,0x28fbbf9ae9,0x5f1f35dcb,0x118bf148a8,0x118bf140eb,0x118f1177d8,0x5dfe3abb9,0x1765427926,0x118e91f284,0x5df642665,0x15e92a64fe6,0x118e913b13,0x5df637081,0x118a8bb3a6,0x118a8bb331,0x118a8cd133,0x11904e02d2,0xbe85444ed,0x118a8b9cd0,0x118e6cf9a9,0x18e16d332a,0x118e6e90e8,0xbe79eff11,0x5df3f2f17,0x539e5445738,0x1769a50fc8,0x15e92a6501a,0x15e92e7b954,0x118ac7f542,0x53fccd99368,0x1778af6b94,0x2a6831da7b,0x539e552b0f8,0x539e5830848,0x176b52b4f8,0x15e92a936f4,0x15e92a8e61c,0x11ec3f3c22,0xb7f81a4a98,0x80b51e861,0x198fe8b654e,0x118ab234b3,0x118cb779e7,0x17622cde27,0x118a95f819,0x118aad650f,0x11c42869a9,0x5d9019c5bd,0x17622d496d,0x1769b0dab2,0x17622ce143,0x17622cfa23,0x1769a403ce,0x17622d4afb,0x118a9664ed,0x79e55e7a9,0x1769a403cf,0x1769b0f392,0x118a961415,0x12b37238c3,0x17622c3c77,0xb51f166d7f,0x119d701701,0xb526d933f9,0xb531f140ad,0x1769b0265a,0x233e769de1,0x1769a494b1,0x17622d0ccb,0x17630f5dc7,0x5ee424c6f,0x1d4c91cedb,0xb52e5d2d65,0x39b1b3305b4,0x1769b0ebcc,0x12c27a2ba3,0x2080a154c09,0x40443b49c68,0x1769b1063a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelNA s15_T 5 s15_d_5_3 := levelStepA_fast (nl := 105) (nx := s15_x_4) (decHints s15_P 64 [0xd69b9d69d5a0ef2d3977d76d76d0bcbd,0x5a36d8e9de9d3996d83987bd896d69c9,0x9d897d896d87dc9d46db9d5aa6d39d9d,0x8ed77d9d839f39e7d839fd7da6d832fe,0xcb86d76d08dd2d76d18d8ed398ed]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := decSt W_tab 398 [0x1299244fbb,0x16475942249,0x17622d1f73,0x78b8bf811,0x6bcdeac9b,0x17622d7fd7,0x7d2f1b9b9,0x2ebd6bbcf95,0xbe01b05b3,0x2ebd75898ee,0x176a935736,0x127ee7520f,0x1763d0bb07,0x7a228cfbd,0x62f4405f3e4,0x2ebd6bb7116,0x118a932c68,0x7ab021ef69c,0x176bb92570,0x39b1a6e3564,0x39b1a6da65c,0x12c27081d9,0x118fa1f1dc,0x118f9ff0d3,0x62f440ffd90,0x2ebd6c5af7c,0x119a2e35d0,0x119a82656a,0x119a8062d3,0x12991aa5f4,0x118fc907d7,0x1764b58337,0x5e0b83e75,0x1b3eb6703,0x5ec13f581,0x5e14e19ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelNA s15_T 5 s15_d_5_4 := levelStepA_fast (nl := 105) (nx := s15_x_4) (decHints s15_P 8 [0xb251cbb088251c251c]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := ((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ (s15_d_5_3 ++ s15_d_5_4)))
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := (LevelNA_append (LevelNA_append s15_l_5_0 s15_l_5_1) (LevelNA_append s15_l_5_2 (LevelNA_append s15_l_5_3 s15_l_5_4)))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 996 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 398 [0x1b4599901272,0x972b8d71771,0x24664c5fb854,0x245a9d31ec35,0x1b4570983f57,0x2471f0479169,0x1b5cc3ade48b,0x9326a7a8c59,0x1b457032f655,0x28ec110227be4,0x118ba8c290,0x28e0615cb66e0,0x1a4adc2c3a0,0x1a4a63eca31,0x135c7f8a94,0x1b45998ff676,0x1b9d120a5534,0x972b8d6fb75,0x24664c34368c,0x245a9d066a6d,0x1b45706cbd8f,0x24663cf97bda,0x119a1f12eb712,0x24664bfaf4f4,0x119a2002f8ee4,0x2471f01c0fa1,0x1b5cc38262c3,0x9326a4f0a91,0x1b457032da59,0x3f95aecfa34bc,0x3f95ae5763b4d,0x3f95aecee1ee8,0x3f95ae56a2579,0x2469ac4a7b90,0x245dfd1caf71,0x246a4299f850,0x3f95af4660bd9,0x1b45e4b78f97,0xaca3e8fb6fba,0x972c05adc13,0x247d9f2346d2,0x93e19564035,0x1c23619828cf,0x118aad9653,0x1769fd8b4a,0x17627991db,0x1b4599a0dd28,0x972d324dfd3,0x2466667adf48,0x245ab74d1329,0x1b458ab3664b,0x249ad53519c5,0x1b85a89b6ce7,0x95b4f6814b5,0x1b458a80beb7,0x118aad7d73,0x1769d6df0a,0x176252e59b,0x9b347b1e532f,0x118aca5f8b,0x9a7980c0231a,0x635c50368a,0x6354cc3d1b,0x12285c930f,0x1b459994c754,0x1b9d198e49fa,0x972c05af03b,0x246653b0efb0,0x245aa4832391,0x1b4577e976b3,0x24663d2ea847,0x119a1f1338c97,0x2466537f2fb0,0x24669ea6066a,0x119a207b383aa,0x247d9f429b75,0x1b6872a8ee97,0x245aa4507c1c,0x93e19759665,0x1b4577b6cf1f,0x1b9d120ac396,0x972b8d769d7,0x1b9d123cf830,0x972b9099e71,0x91700748e9d5,0x972b8d809f9,0x119a1f12eb759,0x119a2002ffd46,0x2471f0c7abfd,0x1b5cc42dff1f,0x9326afaa6ed,0x1b45703348bb,0x119a2006231e0,0x24723ed57369,0x1b5d123bc68b,0x932b9086e59,0x24663cf9deef,0x119965101be1b,0x1b5cc37b2289,0x24664bfc3cfe,0x2471f17cf369,0x1b5cc4e3468b,0x24664c94ff9a,0x119ada44a0af5,0x2471f1c0a0d9,0x2d75e4af4531,0x245a9cce726d,0x9326bf39bc9,0x9326a47ca57,0x9a7980c01540,0x119a2002f7c60,0x1b5cc365999d,0x27def5f3bd4ed,0x27bdbbca8f882,0x27bdbbc9ce2ae,0x1b45e4b78f8e,0x27bdbbc980d38,0x27bdbbc90df81,0x27bdbcb98d25c,0x27bd01c6b063d,0x2679df9d43a0,0x2679df963933,0x355cc4ad35f01,0x24664bfa40e2,0x24664c9749be,0x119a2002f7c59,0x1b5cc3658ebb,0x1b45e4b78fa5,0x27bdbbc984388,0x27bdbcb98f61e,0x1b457032ec3d,0x198fe8b5bf6,0x198fe8b5430,0x118addba40,0x198fe94f780,0x198f710fe11,0x24663d0a9d24,0x1b458a80d469,0x24663cfe8750,0x1b4577b6e4d1,0x1b45998fd1b8,0x1b4599900790,0x1b459988c74b,0x24663cf97ba6,0x24663cfa6492,0x24664bfb1728,0x1b4570339e2b,0x24663d46da1d,0x24664c4eccf8,0x245a9d2100d9,0x1b45708753fb,0x24664108e1b2,0x1b45654168b5,0x24664c9749d5,0x1b5cc39cf92f,0x9326a69a0fd,0x1b457032eb73,0x24663cf24f0b,0x1b478d50ef1f,0x355d7fa010771,0xaeb77c9e6432,0x176385bc32,0x2679df9d431d,0x2679df960f39,0x1769a4e0d8,0x2679e71797ad,0x35ef2f6ab3c4a,0x35ef2f6ab2381,0x35ef2ef41c06d,0x35ef2f6ab2377,0x35ef2f6b9a408,0x35ef2ef35aa99,0x2469b00c7848,0x35ef2fe3190f9,0x2466b53de800,0x2466b531e4c3,0x1769ada82f,0x25158fa95279,0x24663cf9b1c8,0xaca3d9fa9cce,0x245aa450ddde,0xaca4740c15fe,0x254a2b7b404a,0xac98415188da,0xaca3da0b87e2,0xaca3d9ff720e,0xaca3d9fa9c98,0xaca3d9f36ee1,0xaca3e8fb61bc,0xac9839cd959d,0x245acda643a2,0x245be0035d7a,0x245adcba4c56,0x256d3904a4aa,0x9a6de81e2f1a,0x972c05adc0a,0x245aa45067cc,0x245aa4506df9,0x245aa463c40a,0x245a9199d47b,0x247d9f2338d4,0x93e19563237,0x1c23619828c6,0x1769a401ca,0x255ba335b709,0x198ca619659e7,0x198ca61abfd41,0x25617356f59e,0x24663d494670,0x245b18d54881,0x9a7980d82e22,0x1b5ce8dc48f9,0x24663d49578a,0x245b18e633dd,0x1b45ec4c86ff,0x1bd1f140dca22,0x24663dc7074e,0x24663dac70ee,0x1bd1f141c4aba,0x24663d18e76c,0x24663d18f9fa,0x24663cf24e01,0x1b45a10c9cf7,0x24663cf269c9,0x245ab71a7981,0x1b458a80cca3,0x24663d0f428d,0x245ab7375245,0x1b458a9da567,0x24663cf24df5,0x245a91a3909f,0x1b456509e3c1,0x95b4f5253d1,0x11b3e17639,0x9a798197253c,0x24663dc960f8,0x245bdffe87f1,0x1b46b364db13,0x24663d229a30,0x245adcb57d01]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 417 [0xa2a90dd2d89b498d2d6b1b3399b3394,0x4d1b39393a93d13a423d112a93d0a2a4,0x2a2b798798ba3b2a8864d74d39a3d396,0x32a190835d33e90a02b7959095993d2a,0xb0a83b0a1919b3d7b9b39b33391935d3,0x92b3d001933a63dc916b3d1c912a63d3,0x39b333919330b1b2a5900d63d0c930b1,0x84d1c912ac3d3b0a83b0a191984d7b9b,0xb3a20c894d9b39b3332e3943ac3dc916,0xd5d113a12a04d2a0b42a0a0a2a0b94dd,0xd3d3e5d398d3d9b3e4d1e393a04d3a14,0x1e30a233ac922a196b84d020d45d190,0x3ac95b92ad92bc3d08a2a1902a047d19,0x57d3e90955005902a298b90333a0900d,0xe9e94b114b1e914ae911a67d59033b98,0xe990d2a792ee922f1b3e9e934b1e913b,0xa11a1b31a9b0b099cb4be913a79e9118,0x367d98d21a09599990dba3b2adb791bb,0xe92fa719fb419221915b01191021198d,0xd8a4da4d355d2a55d4b0b29301c8301c,0x19b8de969698c8d2e0b8d123098a4df2,0x434104caddd2ae8dddd719e8d819197,0xd9ebd949595980bd4a8814d04444b6b1,0x14095480bd4a06d29f5d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 398 [0x9a7a3164a88e,0x9a7980cc184e,0x1b45c6a7a9ce,0x9a7980c742d8,0x9a798fc807fc,0x9a6de09a3bdd,0x1c3abff3c106,0x24663ef9ea54,0x24663d4e18dc,0x24663cf97c05,0x24663cf98e33,0x24664bfa40b2,0x24669ead2616,0x119a2003b7f6e,0x1b5cd6125961,0xc34857917ea6e,0x24663dc959e5,0x24663d22a5b9,0x9a7980c015c9,0x24663dc9594a,0x24663dc97212,0x9a7981972858,0x24663dc6f634,0x1b459a5fb6c0,0x24663dc960fc,0x24663dc9593f,0x24663cfe5239,0x24678f312998,0x245be0035d79,0x1b46b369b09b,0x28e0615d03c6e,0x24663d22a51e,0x9a7980c0152e,0x24663d22ab4a,0x2466edbffff8,0x9a7980f06190,0x245add7ba4ec,0x1b4599b8eff8,0x24663d229a42,0x24663d22a513,0x24663cfe63ed,0x24668be81ea8,0x245adcba5289,0x1b45b020a5ab,0x24663dac5fd4,0x1bd1f1401b44e,0x9a7980e6aeba,0x9a7a31697e16,0x2466ed9bb6c8,0x2466ed9bc956,0x2466ed8fb38b,0x1c580c6afdff,0x1b45c6ac7f56,0x9a7980cc1860,0x9a7980cc2aee,0x9a7980c01523,0x9a79974c016c,0x9a6de81e354d,0x1b4577b6c133,0x1c3abff8968e,0x1b459994a6c8,0x1b459994b956,0x1b459988a38b,0x1e179a5834760,0x1e179a5774423,0x24663ef9ed70,0x2466537e5632,0x24663cfe7f8a,0x24663cf269bf,0x2466537e5608,0x245aa45089e9,0x1b4577b6dd0b,0x24663d4e1bf8,0x251b58443f7e,0x24663d0f4283,0x2466539b2ecc,0x245aa46d62ad,0x1b4577d3b5cf,0x24663cfe518d,0x24663cfe63bb,0x2466537e3a22,0x24663cf24fef,0x24663d0f50a5,0x246640d14d48,0x24663cf24dd2,0x1769a679d2,0x1b456509d47d,0x246640d14d32,0x245a91a38113,0x1b456509d435,0x24669eb1fb9e,0x1769e2d43e,0xb5269cc09e,0x1b6872932db3,0x93e195fd581,0x1b4577b6c121,0x11a11786a1,0x1bb47065dae1,0x1b459988bf85,0x972b8d704c9,0x1b4599a59849,0x972b8f3dd8d,0x972adadf247,0x1e179a577601d,0x1e179acfb5989,0x1e179a1d24707,0x24663cf97cb2,0x24663cf3707b,0x24663da2ad10,0x24663cf24e37,0x1b5cc36586f5,0x2471f02ad185,0x1b457033f857,0x24663cf9def8,0x246640341d50,0x246830c1c710,0x246783e65e00,0x24663d3ac449,0x245a9d14eb05,0x1b45707b3e27,0x246640fccbde,0x245a91ceffbf,0x1b45653552e1,0xb52697eb28,0x2471f02a9039,0x1b5cc390e35b,0x245b6f3bd8b9,0x9326a5d8b29,0x1b457032e3ad,0x119993a92d,0x24663daed572,0x246830c1d99e,0x24666dd5cc96,0x245abea80077,0x1b45920e5399,0x24721d0390f1,0x1b5cf069e413,0x245a9e4cb7c9,0x245b6f58b17d,0x93297368be1,0xb52690bd71,0x2460964fca1d,0x1b4b69b61d3f,0x24663cf24dc3,0x9211082c50d,0x1b456509d12b,0x118e6a96ab,0xb52e14b6dd,0x2d75c2dd62b9,0x1b457033ac29,0x1b5cc3656333,0x9326b9557ed,0xa7993345ce1,0x9326a320973,0x1d3d985c93,0x176320380a,0x251580ad534a,0x251580ad46d5,0x251580a13d6b,0x24663cf97ba4,0xaca452308d2c,0xad531da99a28,0x6f7c371c98,0x12031d5148,0xaca452308d27,0xaca4523094e5,0x9b28c4764068,0x251580a87913,0x251580a87db7,0x12bc0aa41197b,0x2515816eabd0,0x63cd095078,0x251580ad5345,0x17da5fa1b3,0x251580ad533f,0x17da5fa657,0xc0ce469fbb,0x24663cf98814,0x24663cf9992e,0x1769a4013e,0x1c00540ee250,0x2466b52f84df,0x1c00540ee1ed,0x1c00541aeb51,0x93430c57b29,0x1769a49f8c,0x118b8951fb,0x176346ea81,0x17622391ed,0x118a8cabdf,0x7a5d03609,0x1c00b9847388,0x269a5c343afab,0x24663cf97ba9,0x120309fe3c,0x64508edd98,0x16a27ab1f8,0x9a79f8fd2eb7,0x185de52ecc,0x185de5270f,0x18d47e8077b,0x2466b52f6d8f,0x24663cfe5131,0x24663cf24f93,0x1769a3fc99,0x1c0054079895,0x1c005407984d,0x118a979e1f,0x1ccccda90961,0x269a5c435643b,0x7f7e841d5d0,0x185de5ca44,0x185de527da,0x18d48d9bc0b,0x176229b4cf,0x1762227f65,0x18d47dc02c1,0x5ea66bb4d,0x176229b50d,0x1762227fa3,0x12bc09f09a25d,0x5ea65b9ed,0x28e06afd339ec,0x1a4a6439fba,0x1b47205e7bea,0x28e0624cc25e4,0x1b45e4b78f9a,0xaca3d9fac1ce,0xaca3e8fb7464,0x1b457032da73,0x6354cc28f6,0x972c05adc16,0x245aa463d6b2,0x247d9f234b7c,0x93e195644df,0x1e19ce497222,0x1c23619828d2,0x24663d4e18d8,0x198f715d39a,0x1b45e4b78f8a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 719 [0xb15e43593330b463b4cb15adb3993944,0xd396914d01e43969100a69f8df901bdc,0xd809d039396915a0a698882bdf95a8ed,0xd90b06949d896bd20fdd39d78819d7ed,0x7bd409d89859d459d44b1bd4477d42bd,0xa87d1b36d893b69d84b2b19d889c8d18,0x9d014d2b29d32f0d8d89d00a694bf8d0,0x9f5dd9899de2d046d6926d690b00e699,0xc49f5d30932b97d6939d00e690ed690,0xd0b56d0b2926d2a882919856d2a85933,0xb66d2a31939d2a59d0d2a1a06d865df9,0xdb6db7dca56d290eca630c3a3aca6b60,0xc7dca66d38bca7bca99830cc7d14db7,0x9a7dd9830cd95942db7d3a65d293a1b0,0x102212c7d3a8bd301edd93a0916d1edd,0xd3a9d1a52d9bda2d1a9d692690b01210,0x9d7d3693be98f7d69e7d3be90e3be9d7,0x19f3a81b80bf7d08de93882ed3e9e7de,0xd69695a85ed694ed690b69690b0e6922,0x6d77c9d8775ed777829f7bbf7dc30ccb,0x9d28989abd8a6d89e9d8918d89c30c89,0x93b96d2698d96969c30cc30c7ed8989c,0x77729f709f7251cc96ed8edc95b08d8d,0x977fb47697296d88bb9d8ed9ed7742f6,0x7a13a7c90677c9d9d939694396969396,0xed9dbd02d00d3400d99cadbd89c90489,0xa4ed0b696919f1a359386dd9dbd3a300,0xdb1697b4b1e10b698651c69690b69699,0xfb18d59f5a3983969eb0939396939691,0x951c2891121896977951c87692872cb1,0xcaedd9d969f6929b8d93b6982d69f189,0xb97b4e9dc51c9bcb1abd9d99b943d951,0x9e51c8989aed289a6d899bd89a8dd51c,0x969694982d8b7ede51cf51c139fc51c3,0x691db169db1115900dabd9d9f51c692d,0x1c189061c2891121896977061c876972,0xa7c90677c9d9d9161c692d9696982d16,0x2d00d3200d00dca261c89c902897a13,0x3a7c95677c9c97d9261c3a300ed9261c,0x90bd9090b40d840d89c9528989c9c989,0x179f116911499b3361c41d9c1d3a790d,0x11ebe9e989fe1d79f3361c3b6989f169,0x9f6926988bedc6d62f690ad691152f69,0xebd116911e9490b862f3b69090adb2d8,0xebd3e93b69d61c1691]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 398 [0x27bdbcb98cc24,0x2466d70b2b40,0x1c34f75dc3f1,0xaca3d9fad2e8,0xaca3e8fb857e,0x1b457032eb8d,0x972c05adc21,0x245aa463e7cc,0x247d9f235c96,0x93e195655f9,0x1c23619828dd,0xad87b1fc7e7a,0x1c356be2681a,0xaca9b96ef9da,0xaca9b90cb890,0xacaa4b9958b8,0xacaa4bc74228,0x2466d755e738,0x6f0bdea02a,0x6f0b7c5ee0,0xad87b1f7b0b0,0x6f9e08ff08,0x6f9e36e878,0xaca474570858,0x1224ef33b8,0xaca474026f90,0xaca474026aed,0x1c34e85cdb1f,0x17fc5a935e,0x2466d71beca2,0x1c3511ab82ff,0x24663e5a6b96,0x1b4794d4e257,0x9b5d58c44f32,0x254a15bcc258,0x254a151fa69c,0x9b5d58c924ba,0x254a14fb5d65,0x254a14fb69c6,0x254a14ef53fb,0x17d7f432010f7,0x254a5c5c55e6,0x17dee3bcf2ab7,0xaca9b1b0ee86,0x245b115611f2,0xaca9b1965825,0xaca9b18a4ebb,0xaca9c8163b04,0x6f042094d6,0x1b45e4c87ae6,0xaca3da0b944a,0xaca40349448c,0x1b458a80aa9b,0x9e790ace53a,0xac9839d9a536,0xacaf9fad2114,0x9327cdef983,0xad5eccdc340a,0x1b45e4bc6512,0xaca3d9ff7e76,0xaca3f07f54f4,0x1b4577b6bb03,0x6f04c76368,0x6f042a47ac,0xadaabf85e2da,0x4ff71e9baea,0xac98ae573312,0x65eef5e72,0x6f0405fe75,0x6f04060ad6,0x6f03f9f50b,0xac98415188d4,0x6f1a85e154,0x5f1e9b463,0x9e7c905de7a,0xac9872329e76,0xad073a00a294,0x98a17327b03,0x1c2361e31b20,0x212e7f27b6f8,0x6fd51b12c914a,0x1b45e4b78f95,0x1b45e4b79bf6,0x1b45e4b05bb1,0x1b457032c1c5,0x1c11e9d43594,0x9e790a0dbd5,0xaca3d9fa9cc6,0xaca3d9faba08,0xaca3e8fb6c9e,0x1b457032d2ad,0xaca3da06b891,0xaca3e90eab6c,0xac9839e0df4d,0xaca3ddc8c026,0x1b4565002635,0xaca3d9fb0188,0xae311e0fb8c2,0xaca3e9986ad8,0xaca524a247e4,0xae312d1077c4,0x57fe39a9f3284,0xacaf8cf68481,0x1b5cc35bb6af,0xac9839cd8fc2,0x9326a285e7d,0xaca9b90be9ca,0x24663d4478a2,0xaca9b90bd101,0xaca9b926675c,0xaca9b1a26ded,0x24663d4470dc,0xaca9b90bd0f7,0xaca9b91a5188,0x24663cf97bc1,0x2466c07f0888,0x245b11513c69,0xaca9c0923e79,0x6f0405fe6a,0xaca3e8fb5b84,0x1b45e4b79f0e,0xaca3d9faac0a,0xaca3e9137abc,0x6f0b7b901a,0xaca3da4599c2,0x118addc522,0x6f0b7b86ca,0x6f0b7b7751,0x6f0b960dac,0x6f0412143d,0x118aa3b36b,0xad5eccd76640,0x1b45e4b79748,0xaca3d9faa444,0xaca3e90764e8,0x6f83bb1600,0xaca3da4591fc,0x118addbd5c,0x6fad10f1e8,0x6f0b7b7f04,0x6f0b7b7747,0x6f0b89f7d8,0x6f0405fe69,0x118a979d97,0xaca3da1ee2a4,0x1b45a897c437,0x6f0b7bccbc,0xad5ed451b188,0xad5ed451ace5,0x13df6a3956aaf,0x1c4c47036590,0xaca3d9fa9ce1,0xaca45d8029a8,0xac98ae525d89,0x1b45e4b79049,0x1b45e4b9ac8a,0x1b45e6330e60,0x118addba44,0x118addb5a1,0x1b45e4b78fe9,0x118a92c841,0x120e185508,0x65eea88e9,0xaca4831408d8,0x6f0b7b7d7d,0xaca3d9faa2b8,0x6f0b852888,0xaca3d9faa2b9,0x6f04012f19,0xaca3d9f36d4e,0x6f0b7df31e,0x6f03f9f9af,0x1b457032be77,0x6f0c502aa0,0x38993af5ad0,0x6f1301e4c9,0x11999383f7,0x1b457032c005,0x6f048883c1,0x5ea65b965,0x255b9bc00f95,0x255b9bb4062b,0x24663cf97bd7,0x176405d6c6,0x255b9bcc2569,0x255b9bb40635,0x61469915e,0x1762d074d1,0x1874738a8c,0x245cc8f9bc8d,0x1999cb2ce8582,0x198beeac62df5,0x245a9ccc6ebb,0x245a9ccc7fd5,0x176229ae67,0x198bec1692fa4,0x255baabc0a1e,0x1769a40171,0xda1390b14ee6,0x245b5c7dd052,0xda139096b885,0xda13908aaf1b,0xda13a7169b64,0x24663e776500,0x1b47c1f3eed3,0x17627978fc,0x1b4599df9918,0x2466c8030e68,0x972b8fd8266,0x245a9cf31a82,0x24722c01dbdc,0x932a634d53f,0x17624919e6,0x6354e4481e,0x972c072fb3e,0x245aa468935a,0x247dc4a3bbac,0x93e3ed6b50f,0x1c2361983846,0x24663d881b38,0x24664c12bea4,0x17629b5772,0x24663e776fe2,0x1b47c204da2f,0x245b18f4a1ce,0x1762798a16,0x1b4599dfa3fa,0x24663d0a73b4,0x2466c813f9c4,0x1b45ec4c80c7,0x11e47c10a1e,0x217f8a9b3f186,0x972d34b6b6e,0x245ab741038a,0x249b1122264c,0x95b8b551faf,0x24663d18f3c2,0x1b45a10c96bf,0x17629b60c6,0x245bb3061b46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 976 [0xce909d61cf61c0b0000bebd59d61ce1d,0x82f1128d0928d872f380d72f11691e61,0xd1192f1e91eede9149ded1e9199fe91,0xd80de90cde9fbde9e982fe91a4df2d8,0xcda9fe9111ade9182f111cde9e98d6d8,0x4924d30b1b2b0b99fe9e988fed0ee930,0xd10101828d1130b3b0bded7985d148d1,0x858d11369592eedf6d59cb99ff6d01e6,0x50a2d1178581c1169fbd3cd299fbd221,0x3b1ad69f6d6969ab8938db2f2b26bd6d,0x1b9f14cd1e9182fe91109106920928d8,0x9fded990fd1bb9f99f4cde9e907d80fd,0x4b8be9e90980d32a2a33e00cd7d80d3c,0x9f69149e81c1169d81c4949e9494b111,0x1c16911fbd4b18191c3be969e9f6911d,0x591c80dd81c69690cd80d69f9f169139,0x85b7b4cd791ce7de9695bd9fe972f80d,0x698e3d12fd1c2f11f7d109116b091888,0x3f116982b2fd1d2f69ebd6d3be92ad3b,0xe9e9696a1ce9181b4fd11e2fabd38d10,0xb0b2be3d12b0be81c87a1ce9e91fd0fd,0xb0af693fd1c9f69691cdbb6923f3b693,0xce98bcba9f30fde9bb1ad34cde933f32,0xffed24dc2f2ed43f1aba1ce909309691,0x91fde1d53ff2f3ed2cd1abbd48d85dd2,0x1c7909991b8e3d592fdba43f11ae9e90,0x4929109313f596fde981afe9e9153fc8,0x691ebd11691e94b10e92b79b4d10b995,0xe94a9fd1e913ad1e9e911498fd698fd1,0x4973f14b14a8883f490b3ade9e98863f,0xe91b3fe90b2af49e9e949e9a3f11b83f,0xe99980d88a3f0b499fd493afe917cd49,0x3f8be98c3f80d80d8be9e40ce9a4d0b3,0x94b11e9e988bfd1ee9afdebd69e3f09d,0xfbb692bc3f693ad694b168d169e3fe94,0x9cfd12bf3f4b12b8cd114b114f6988f3,0x916b09096afe91b5af4968d51d8fd0ee,0x949bb9fd69490b9924fe9104f49e9110,0xebc3f34f8be91dfde9494983ad88cfd6,0xfd79cb63f37909e3fdbd3f7985d4924d,0xcb6cd2a792a79882befd79ca4949888e,0x1ee90b1b7af79e979e9e9381b1bffd79,0x88af1b3efd050c050c68de90b1b00f79,0xc2a1b8afe1d35af2a7b7af2af3050cca,0x9cd84b13a0b54f09300f7cd9af04f050,0x9495d1c7a190d3b8afe1d4990d90d93f,0xd1ce990d90de9b3ffb2a22fc1d2b54f0,0xee98e990d2a791ee990de990d10f49e,0x90d2a79e1d6af90d6d1c0b0b20f09e1d,0x3afc1d3ac1de919af49e9e9124f49baf,0xe1c1daffb0121010caf8bafc1d3a7909,0x2a003a64f186eaf115100920d3eaf032,0x62bdaf6e1c3aeaf1b2e1c12a4b1964f6,0x22fa171671164f7e1c16e1c3a7e1cc98,0xa74f396930f21174f2112213598195b0,0x7d0178d1010110132a19363084f330f0,0x94f0074ffaf994a50f16b140f16b2e11,0xb2b84f17d699950f030f1960f4a78d28,0x4ad01114a592db4a191a921911912b90,0x5f1c39b4f0a1b0bff9004ad39880bf11,0x40f04ad8f1cdb4a7f1c16b140f16b2e1,0x1d9393ad705f1c4a1bb4f1960f9b2bb,0x87ad1185ad111]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := decSt W_tab 398 [0x1762dca37a,0x1bd24ebb330c6,0x11e47cf8ab6,0x613e2367e,0x17624919f1,0x245acda6439a,0x1762492652,0x1762227a59,0x17a204424c,0x61b3f901f,0x245ad54268b2,0x98a318063df,0x1c2361a9141e,0x121954afa6,0x1b4599a0bc91,0x1b4599a0c8f2,0x1b4599889d5d,0x176396a78e,0x1747b86d74939,0x1747b86bf2a05,0x24663d0a6702,0x1769be9302,0x24663d0a8444,0x246666483486,0x1b458a80bb89,0x24663d88261a,0x24663d05977d,0x2466665b7354,0x245ab72da735,0x1b458a93fa57,0x246640c7b1ae,0x1b45650038b1,0x246666e532c2,0x1769bef7c4,0x1b85a87c00f3,0x95b4f48a8c1,0x1b458a80aa81,0x176252ccbc,0x1b4599b8ecd8,0x24668be342e8,0x6354d8324a,0x9b3473a404c2,0x1b45c6a7a9ca,0x9a798fc801c4,0x1c2361983080,0x1c3abff3c102,0x972f8bfe670,0x24d54c396368,0x995c66c5ccb,0x9b80664db392,0x9b8d3f5b4ba,0x9a6de0a64b76,0x9a854679c754,0x9327cdef97b,0x640daa32a,0x6354d35ccd,0x9a6de09a35a4,0x6363d41bc4,0x1623fb5db1a4a,0xe3dbcb29e0,0x186946841cdca,0xfb3a26ba62,0x972b8e2ec05,0x972b8e2f866,0x972b8d6e29b,0x917019e01a74,0x245a9cd89530,0x247202ac110e,0x9327cdf0a71,0x245b20593710,0x245a9cdfbe33,0x247202bf4fdc,0x9327cf2493f,0x245a9ccc6e5a,0x2471eff56e42,0x9326a2867a5,0x245aef7f59f2,0x11996510db34a,0x24f2821fcbe4,0x119adb6e13b94,0x2d92cbbcdc63,0x9327cdef969,0x25212fff5c2c,0x1b4599b8eff4,0x24663cfe5db5,0x24668be81870,0x1b45b0209f73,0x9b3473a8da4a,0x1b45c6ac7f52,0x9a7980cc24b6,0x9a79974bfb34,0x1b4577b6bafb,0x245ad53652de,0x98a1eb67447,0x25212fdb12f5,0x25212fdb1f56,0x25212fcf098b,0x1c23619cfe4a,0x121954a7e0,0x1c3abff8968a,0x1b459994a6bd,0x1b459994b31e,0x1b4599889d53,0x1747b86cb3365,0x1747b86bf29fb,0x24663cfe512e,0x24663cfe6e70,0x2466537e44ee,0x1b4577b6cbf1,0x24663d4e1bf4,0x251b58443946,0x24663d059773,0x2466539183bc,0x245aa463b79d,0x1b4577ca0abf,0x24663cf2479a,0x246640c7a222,0x1b4565002925,0x1b68728982a3,0x1b4577b6bae9,0x973ed05deea,0x245bd0fb7706,0x26511101b114,0xb118b34aa77,0x245adcd4d64e,0x245bdc4160c2,0x972f8c4b432,0x245adcba3fed,0x245adcae3683,0x24d553b14704,0x256d22a90afc,0x6354fc7b8c,0x245add82e534,0x613ebe954,0x176252ccc7,0x176252d16b,0x17622e9045,0x245adcba4c50,0x17b1184b00,0x62a5398d3,0x17629b4fac,0x1762dc9260,0x11e47b4f44a,0x9a7f587d94c6,0x6354f2c8b6,0x972c0817bd6,0x245aa47713f2,0x247ddb2fa7fc,0x93e5562a15f,0x245aa4506834,0x9b806652891a,0x256d2284c1c5,0x256d2284ce26,0x256d2278b85b,0x1b3fe4eba1e37,0x245af3462c32,0x9a7f5862fe65,0x9a7f5856f4fb,0x9a7f6ee2e144,0x9a6e3713f392,0x640df78b2,0x6354d83255,0x6354d83eb6,0x6354cc28eb,0x9a6de81e2f14,0x636b581534,0x5f1e9b45b,0xe3dbcff7aa,0x928ff5b0,0xfb3a2b8fea,0x972c05adc11,0x613c7a01d,0x972c05adc02,0x613c7ac7e,0x972c05adc0b,0x613bb96b3,0x5d93c12f24,0x17645cda56,0x1e1799dff4de5,0x1e1799df3447b,0x245aa45067fa,0x245aa463ceec,0x247d9f2343b6,0x93e19563d19,0x245aa4507900,0x17622ea134,0x245aa4507914,0x5f1e9c5b4,0x245aa45078cc,0x17622ea100,0x1762228b35,0x245aa45078ce,0x1778ae777e,0x5f1e9c551,0x245b205e04d2,0x245a9199c80b,0x247d9f232c64,0x17de219e5c,0x245b205e113e,0x17627e4e84,0x26971594a356,0x245aa463b7a3,0x176235ca03,0x245aa463b79c,0x1778c1b64c,0x5f1fd041f,0x245aa45067df,0x17622e9013,0x245aa45067ca,0x247d9f233a62,0x93e195633c5,0x245a9199d62d,0x176235d825,0x245a9199d618,0x1762227a2a,0x5df3322cd,0x245a9199d602,0x1765f7d4b2,0x5df332285,0x245aa4ed770a,0x245aef842f7a,0x17625edaca,0xb51f18c72a,0x93e195628e3,0x247e93510734,0x247ed6f4cc24,0x24f289a3c554,0x17c3d624c4,0x119a7df4a5584,0xb53598aa14,0x28ecbc7c03,0x5f1e9b449,0x245ad550e94a,0x98a480c502f,0x1623fee34138a,0xe3dbef6840,0x972f13be545,0x972f13bf1a6,0x972f134b161,0x245ad5318e70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelNA s15_T 6 s15_d_6_3 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 1308 [0x8d4f1c4f19ad5a3e188ff1c111bf0111,0x17d884b9ad00017d1bf0f4f17dab5ad,0xd6ad03bf070890f1aad070f17111a901,0x80f89111dad111882baad04bc4f6be6,0x2b90f02b002c0fd7ad04bf00882b05f1,0x1b2bbcd0d92bff6d8ad35f17d17d2b1b,0xee9f4fe98f1ce9e4fe9e917d5978d21b,0x9fbacd19fb70f77bfebe9b12ce985bf0,0xd12cb977bf72b199fb016b101011889a,0xf4990f829aad81de12c45f11e12c0111,0x81d7cd7bad2af022c83f01d9f1cbcd45,0xfb906f1c0a0fc81c02d3993febcadd0d,0x5959d9a0dccd55f5955f0b0f1022c0c0,0x114b165f0a3cd396965f2113cd21135f,0xad0f39a9bf3980d1698bf1691d0f1691,0xd922c380d11abf80d99eb09998bf51d0,0x40fc22c2e358db22c52f30b3bbf80d86,0x13a3d22c113a1110918e22c650c3d22c,0x2a0ad2a750c5af22c50f2a37a83a032c,0xd35de00cdcdbeddcd2a750c2a032c30e,0x98cbfdcd8232cdcd132ce9faf9984fdc,0x32c380d94f632c5ae4de00ccedabf999,0xcbf19332c4b232c3732c998dbfe00c87,0x33360f531632a19bbf99032ca93a23b,0xc3980de40c390a25393cd32a2a1902a0,0x978d20397b51d0a696909c32c5a9ab32,0x90980d52d8cdd32c33dc3f5a2d17d696,0xfdeb09042ce98e32c0980d8be9e9afde,0x3f89695c32c49830d7199998e32c099a,0x2c4b82d10d399c1c114f10930d85af0f,0x999f9f65fe81cb2d6969258242c3cd14,0x69fbf691175f6913cd288442c0269690,0x2c711f42c1e42c3cd88b42c03cd8942c,0xc28885f12c42c8911642c188052c12b4,0xc00b0692b1b052c2d42c690b075d2652,0x9693cd3cd0b1b1becd2fbfe9f2cf0e42,0x169b5f1123cf111b9252a5f691b0cf26,0xd0f111691114b169d52c211c52c21122,0xc3cf8c5f1f52c19ad5a3e169e52c1691,0xbff52c69fcd2885cfd0f0c52c262cb50,0xc16969e50c6917d090b8d52cd50cb5f4,0x692762c6969ab89dad8b00a2d780d662,0x1c88a62c0dd52f16969962c09862c100,0x662c9ad80d9ad4ed0b69d62c75f52f58,0x72c1372c1e62c15ed1112b109188886b,0x3b372c1ebf52c0e695a8672c693b6984,0x5a83b2dd116cf18d109188a72c111698,0xdf9f51d0ad8082c5a272cc5f0b69f72c,0xf0e69bb69693b6983b2b3b472c1fbf0a,0x9942ce9e61c142cbed2b9cf69572c14c,0xb8d442cbed8888482cebd242ce4f80de,0xce9591cafd8982ce9f4f262c80d80de9,0xedafdafd242cafdced88f82ce9888b82,0x482c5b08888392cd0f5cf292c5aa42cc,0x2d8ecf070f392c7a2db42ca2da2dbb07,0xbccf33dbcf34d033db92c07b82c0fcfa,0xd82ca1d09e92c99d92c33d2becf0acd6,0xe82c52d682c0a2c52df92ca1ddcfc42c,0x4d782ce0f0b0001df52d1b992c88952d,0x1149b4d2b1bfcf0692cb4de42cf82cb,0x9e3db4d02fd3b71822a2c10b01691010,0x2d17a2d7fa71577111771709c909a2d6,0xa2c14a2c09a2d1b9d14b091a2d3a2c1a,0x11887a2c21ecf372caad4a2c876a2c75,0x78da2c782b7a2c11992cc9d18911aa2c,0xa2c01472cecd5a2ca9078fa2c7fcf90f,0x91bcd96d0cf4b09fa2b2ca2d3fd4b1b8,0x22269773dd576972889692523b1bd5f0,0xc1cb9bb92c01dd69fb562c2ad5342c69,0xd8e5fc985f2ddc0d4b2c2b2233d885b2,0xad069cb2c285df7a2c120df4fd89893d,0x8a2c027cf5cdb1d5b2c078db2c0d92cb,0xfd5f82cad8d93df3b696933d33d3b5df,0xc862c1e102642c5a72c642c73db92bf5,0xc2ca9c72c14dd8280c2c1175de92cb72,0x91111cff0d6df0b7b698cf95f60db4d0,0x82b5dd52d88f0f114b2cf92c1115dd18,0x7dd110b18fbcbaa2c00a2c89c8d03f18,0xf1df8916fcc2c89111f9b2c10952d39f,0x9cf8dfdbba2c015fd6bf0f60d7df8915,0x6958dfdb2df0917ed4b6ddf0dfc2c52d,0xd1d2c6a1cf61c69f72c4bf0d2c53da0f,0xe69499df0daddbda2c02d2c04bf0d8,0x99dfd921f3b0b0cc2c69ea2c0b00b00b,0xd2c7a1c2e08082c5d2c53d06fd00ccdd,0xc2cf6fdf4d1e0960c0dbabcbfa2c086,0x5f11d8d2cd90eb4d5bdbcb0b2c0acf96,0x2c035f0e6949ad2c699bdbcb1b2c5b0a,0x4fe984fe9e4f0ee9d9d9703bfc2c692b,0xdfa9acdadf370f7dd2ce9e98adfe9e9f,0xaad89b]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := decSt W_tab 398 [0x24c99cff928e,0x98a17328bf1,0x245ad53d8cf9,0x245a9cdfbe8c,0x24c99d12d15c,0x98a1745cabf,0x24c991cce616,0x98a0bffdf79,0x9326a28f203,0x24c99d9c90ca,0xb5c4b9903163,0x98a17327ae9,0x24663d77379e,0x24663cf97cb7,0x1c23619828cd,0x1c236198352e,0x1c236190f4e9,0x1c237098e7c4,0x1b457032c1be,0x1623fb5cf10e5,0x1c236199be80,0x1c23619828be,0x121954a4c8,0x121954a025,0x12195e4b30,0x1c236198291a,0x118a92c83a,0xe3dbcb2221,0x1b45998fd16e,0x972b8d6f3e5,0x1b45998feeb0,0x1b459988ae6b,0x1b9d120a4d6e,0x972b8d6f3af,0x1b45999bed39,0x1b9d121d8c3c,0x972b8ea327d,0x1b9d06d7a0f6,0x972ada44737,0x24663cf97cb8,0x2473023320d4,0x1762d2df95,0x1762227a8f,0x1878358744,0x245c8cd9f10d,0x245c8cd2bd29,0x245a9ccc6f50,0x245a9ccc806a,0x1747b86bf3b13,0x1747b95c72dee,0x1747b8a948176,0x1b4570335d22,0x1b4570332c1a,0x24663cf981de,0x24663cf2b141,0x24664bfaa41c,0x245a9cccd7fd,0x1b4570332b1f,0x2471f0104f4e,0x1b4570614966,0x1b5cc376eb80,0x24663d202ddd,0x24664c2820b8,0x245a9cfa5499,0x1b457060a7bb,0x246640e23572,0x1b45651abc75,0x25f3810e97ad,0x119a1f12eb70d,0x246787a137de,0x25f3900f67be,0x119a2002f871e,0x2471f00ff9cd,0x1b5cc3764cef,0x245a9ccc7fbc,0x9326a42f4bd,0x1b457032d293,0x24663daecf3a,0x1769a47592,0x24663e11e89e,0x287bfb7c64fe,0x24665ecdd9b6,0x245aafa00d97,0x1b45830660b9,0x24663cf9e06c,0x25f3810ea40e,0x24664c974ff0,0x246787b476ac,0x25f39022a68c,0x119a20042c5ec,0x24720dfb9e11,0x1b5ce161f133,0x245a9cdfbeae,0x245b6f4f066d,0x245a9cdfbe8a,0x932882e9901,0x24663d8f56dd,0x25f3810763c9,0x119a1f1278329,0x246734f5739e,0x25f384dcbb46,0x119a1f4fcdaa6,0x24608747d73d,0x1b4b5aae2a5f,0x1762227a1b,0x245a9199d344,0x921017ad22d,0x1b456500261b,0x57fe38b9ed888,0x1b4570cfd0bb,0x1762ce0a02,0x1b5cc35bb695,0x57fe39b3c41d8,0x1b5db7898b1b,0x189a0769bc,0x1d4780df33c3,0x2472faaf2764,0x1870b18dd4,0x284fc9c2da203,0x2d75b3d56fd9,0x9326a285e63,0x1b4570344dd8,0x1769a5333e,0x118c6ef0b7,0x255ba3358ea9,0x1769a3fd26,0x198ca618f0eb9,0x9b6ee7034fc7,0x255ba3358e9f,0x24663cfe5191,0x24663cf24ff3,0x1769a3fcf9,0x1b5dd1d77423,0x118aadce3a,0x118aad5ee4,0x176a54746c,0x1762d07afd,0x1769a75cb8,0x1762236349,0x118a8c7d3b,0x129cdca163,0x1b479c58e071,0x198ca656b876f,0x87adc0d1c7a4a,0x1bd99cad8254a,0x9d400abec238a,0x24663d74d946,0xda1439a1bd12,0x180b398812,0xda13980c4a2e,0xda13980c3195,0xda1398354854,0xda1390b14ee5,0x24663d18e7bd,0x1c8cdb8f66,0x87adc05b2fe6d,0x24663d74c07d,0x245b5c89e625,0x6f0b7b86c6,0x174f0660aa581,0x2466e6094c32,0x2466e623d314,0xda13980c3799,0xda1390a2d485,0xda13980c3189,0xda13980ebfd6,0xda13908ac667,0x24663cf25f3f,0xda13b9e087e1,0xda13980c8e92,0xda13911ba895,0x245ab71a5627,0x2561825ee878,0x24663cf97c1a,0x9af437a2894a,0x466590413d1aa,0x2466ee122df4,0x246b6b6d51c8,0x256223e5e288,0x9a7981428f8c,0xda0db9329c3c,0x63fde325c8,0x9af437a27077,0x9af437b0f108,0x9af4302cf799,0x24663f8d5e24,0x466590413b8d7,0x4665904223968,0x46658fc9e3ff9,0x256173cd6cdc,0x246b6f2f4e80,0x24663d74c830,0x24663d74c073,0x24663cfe5197,0x24670bab9c70,0x245b5c7dd051,0x6f0b7b7f00,0x174f0660aa577,0x2466e609446c,0x2466e617bd40,0xda1439a1a43f,0xda1439b024d0,0xda139096b901,0x2ab354b94da8,0x180b3976fc,0x180b396f3f,0x25617356f598,0x180b47efd0,0x17622e8401,0xda13980c378f,0xda13981ab820,0xda139096beb1,0x24663cfe51a2,0xda13980c3166,0x24663cf25004,0xda13980eb04a,0xda13908ab6db,0x24663cf24fb3,0xda13980c5828,0xda13984b0938,0xdab15504f598,0x5d1a7fc253c68,0xda13a7169849,0x2466537e3121,0x245aa450668f,0x24664049e5dc,0x24745465f669,0x24663e74fa3c,0x246899f96b18,0x256173766634,0x2561bab7e1b8,0xda13980c31c9,0x2ab88abab915,0x1b46302a4048,0x17475af2f786f,0x245b5c790101,0x24663cf24cdd,0x24670b9f97b6,0x245b5c71cb97,0x245a9ccd7b3b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelNA s15_T 6 s15_d_6_4 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 607 [0x59359ccd59a0f00da9cad3bad192890f,0xb82c132c882c1a0b8482c1a1a2dfd35f,0xf490edcd888cdf09adf3ccfab232c5bf,0x1bfd2c09f82ce9cbf0ee9882bcdf09bd,0x2c09dd2c192c9b532cb12c79092ce91b,0xbf1a6e2ce91bddf8be9e90e0980b1b0e,0x2c52d8ddfd92c8cdf09fcf5999ecfba7,0xa11c60c3a7e2c13a5a2d1171512a1a4e,0x2a26f2a7e2c52a2a000ca26fca1552dc,0x5999e12cba7d12c11a7e2c598b3aca17,0x971dd5f370d8a2c8f1d84a2c45ffb109,0x91b2c2a31d0b2c59789e2c59ea2c5914,0xdf64df4a196977fb47872692b2c793ac,0xde2c10f2ace2c6022c3f1d54ffdf8af4,0x9eb8970d9af06f61d20feb2c2aee2c19,0xb8911dad1171daaffe2cfb89fb89b0f4,0xa53fc0fe9370c52d21d2152d2bfdf15a,0x959e921fd9595b01ce2c10100155f091,0x983b2b9e2c280f2ced1c90d1afaa1e0d,0xd6f2c85b2bae2c54f2c7fd0002a3f2c5,0x94b4a44bebd9ab719fb419729d2c2b31,0x8f2c8f2c89a97f2c2a91a94b97f2cd9d,0xd8989af2c589189b98940d49f2cb988,0x89893920d320d9920d7194b20d371934,0xaa9890a3a7c95677c9c92a78a0670e19,0xdca40d89c95489c9c91bf2c898a048,0xf2c2a301b2ad9d940dbf2c00d3400d99,0x136f131f117d111001414111d99cad9b,0xa904b119a92491919120036f131f17d,0x2a19e936fef2c4a1931f14b1e914ae91,0x2c494b111ff2ceb0939394092b14141a,0x11090a003c0b41103c4b1003c16949ff,0x94b110049303c39203c74b095aa1994,0x231f28be9215e9691996b8be916949e9,0x2b403c210b111703c6988403c2696b69,0xf268d003caa08a03cb4d36f49903c0b1,0xca2dc03c1603c2a2d111b95b4d2b1b46,0x4b303c8989803c413b8103c4b978403,0x2936f631fe9354b100d03c0b03c0a03c,0x89a98b799]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := decSt W_tab 398 [0x259bee37d899,0x245b5d0055a9,0x6f0b852250,0x6f040128e1,0x2466e612edf0,0x24663cf98221,0x256173522649,0x2466e60bb886,0x296b8a218424,0x2466e6ddf008,0x296b8a2b2a90,0x25f42a2803f8,0x119a29a482358,0x24664bfa37d1,0x25618252dbf9,0x24663cf97cbd,0xda139f9c49e9,0xda1394673f1d,0xda1398d4cedc,0xda14db398b39,0xda1398163fe0,0xda1398ba3870,0x2c803abe7d00,0xdab15c7ce289,0x246915fafed0,0x5d1a8039d2959,0xda147201e719,0x9f85565d92bb9,0x2471eff08fcf,0xda13919e2ded,0xda1390929d81,0xda1391cc1a79,0x2c860ad169a1,0x245fd2d51549,0xa450a275c0f,0x245b18e62135,0x1b4599df9c2c,0x2466c807d780,0x245b18da0b61,0x1b459a016fc8,0x2466fc9ed408,0x17629beb24,0x614346928,0x176229ae6c,0x1821cf0698,0x97334dfaa29,0x2532c59bab79,0x11e4f341830,0x11e47b01ec1,0x1b45998fea06,0x24663ded9f58,0x24663ded9f5c,0x251b583f702e,0x24664c20e06c,0x245a9cf3144d,0x1b457059676f,0x1b5cff682be3,0x932a634d3b1,0x1b4570596149,0x24663cfa9652,0x217f8b11d5488,0x217f8a9995b19,0x2468f0671fa0,0x217f8b8954179,0x245adcc655b5,0x24663d18e752,0x1769a4152e,0x9a7f5ff30d9c,0x9a7f586f142d,0x118aca6f02,0x635c4dbaaa,0x635c68418c,0x6354e4481d,0x118aa3b363,0x12285ca286,0x1b459994b63a,0x24663d881e4c,0x24663d4e23b2,0x24663d881e50,0x24663d4e23b6,0x251b58443c62,0x246653965944,0x245aa4688d25,0x1b4577cee047,0x1769e2e3be,0x1b68980a0bb3,0x17622ee0ba,0x93e3ed6b381,0x1b4577ceda21,0x1b459a1e70fc,0x1b45998fd771,0x972b8ef0805,0x972b8d6f9e7,0x245b7a88e089,0x1b464def33ab,0x24663cf98205,0x24663d88cf8c,0x24663d882616,0x24663f97061c,0x246729b6b2e0,0x245b7a88e6c1,0x1b464def39e3,0x245ab7248811,0x246783e66d72,0x24663cf981d1,0x245a9cd630a7,0x1b45703c83c9,0x2472157f9781,0x1b5ce8e5eaa3,0x24663cf9d8a6,0x245a9d5d6dfd,0x9328fb29271,0x1b45704ae6e9,0x245a9ccd149f,0x1b45703367c1,0x1b45703316e9,0x9326a4c9fcd,0x1b457032d8cb,0x2db001aa86b9,0x24663cf97bdd,0x1b4570c3bae7,0x245a9ccd2d7f,0x9334b8c4351,0x9328fa8e773,0x883f139d0a4bc,0x883f1324cab4d,0x17629b4810,0x245b18ce36d9,0x176279bf14,0x118aad9668,0x1769a43e24,0x1769fdabf0,0x176279b281,0x118ae2cc73,0x217f8b1118000,0x217f8a98d8691,0x1b4599a0fdce,0x972d3250079,0x246666ada15c,0x245ab77fd53d,0x1b458ae6285f,0x249ad567dbd9,0x1b85a8ce2efb,0x95b4f9ad6c9,0x1b458a80df5d,0x245b1946e8ae,0x1b4599dfad46,0x24663d495782,0x24663d18e7dc,0x2466c8226dec,0x245b18f4a1cd,0x1b45ec5af4ef,0x245b18e621b0,0x4791ad097d6,0x1b459a017aaa,0x24663d6b24e6,0x2466fcafbf64,0x1b4620e84667,0x17fcacd0ea,0x47913c7e372,0x61434740a,0x17629b5776,0x17629b47fd,0x17623a99c8,0x1821dff1f4,0x69b1b3fc7,0x97334f09585,0x24663d4944ed,0x245b18e6276d,0x245b18ce194f,0x1b45ec346c71,0x245ab71b27a1,0x2532dfe99481,0x1c1db34fe7a3,0x245b195efb7d,0x245b18e62236,0x9f35a1c8f71,0x245bb2f79aad,0x1bd24f328a99c,0x1bd24eba4b02d,0x11e4f2a7caa,0x11e4f45038c,0x11e47c10a1d,0x118aa3b3a6,0x217f8b10eecce,0x217f8b137eaf4,0x217f8a9b3f185,0x1b4599a0d562,0x24663dedaa3a,0x24663d882f66,0x24663dedaa3e,0x24663d882f6a,0x251b58505b8a,0x2466666ec974,0x245ab740fd55,0x1b458aa75077,0x1b85e4887653,0x1762b38c6e,0x95b8b551e21,0x1b458aa74a51,0x245bb3586226,0x1b459a42c6aa,0x24663dac70e6,0x24663d18e851,0x24676233e764,0x245bb3061b45,0x1b46866c6e67,0x1bd24f30e2c0e,0x1bd24f3372a34,0x1bd24ebb330c5,0x9d5079172945a,0x118aca7856,0x1bd1f141c4ab2,0x11e4f2a85fe,0x11e4f538424,0x11e47cf8ab5,0x118ab2343e,0x1b4599af3d1a,0x118aad772a,0x118aad5e91,0x24663dedb38e,0x24663d18e77e,0x251b585ec342,0x1ea8ed20e8c6a,0x24663cf24191,0x24667cd40984,0x245acda63d65,0x1b45a10c9087,0x24663dedb392,0x24663d18edb6,0x24663d18edc3,0x17de21af76,0x1ea8ed20e8c6e,0x1769a402cd,0x1769cd198c,0x176249201d,0x118ab23a0f,0x1769a3fc66,0x1769a3fc89,0x1769a6dbae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelNA s15_T 6 s15_d_6_5 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 788 [0x4be913a79e917b8e990d2a790ee9003a,0x3ce90e9e03c79ef2c5bb3a603c2a46f,0xe9d03c00e908e03ce91e9c03ce9b03cf,0x9bf3cf0015b5f030f0a3cf074fcb12e0,0xc19013c369113c112013c111222ab5f0,0x3a413c186313c1e119670c313ca93213,0xb063d00b3d02a413ca91962a113c0e19,0xa13a45a1e13b2a5a0a2a40a0a2a0a2ae,0x778d00100a0001a091bba3b2a37433a5,0x3939513c393940f4a3900ead77fb47f9,0x9b9951d4a8613cfb4513c4af94abb5a8,0x6f45a1115a813c5a0a613c40a0a50f1b,0xf8398813c4b4a44b4a6b4949913c5a15,0x744a4a4fa13c1985a39839a13c1e3994,0xfaead81d56f774b613c197b13cab77ab,0xe13c59e13c040ab13cd13c00b9060f0a,0x23ca0d023c014c13c0100b90f13c59d9,0x8c9f987ab71975903b85959d9594bd90,0x5023c9959f13ca9b9f0d39c97c13c219,0x921119211914a19121191192214bd9eb,0xfb419f92f92123c7b397b390e7b4b4a1,0x523c18323c3b0b43b0a192db4a223c19,0x3c0b423c4a3944a4b4a1b8223c14123c,0x85ad04adcb114a0b423c00d323cc9212,0xdd4b1e106b5f1ccb106bb4f0a0bff90,0x3d4a196ad729823c5ad04b1723c10b49,0x3c191a91919118598ad8b99723c7ad05,0x19c23c5ad19db4ab23c114aa23c2e192,0x198e23c2db4a196ad219670cd23ca919,0x2d23c1e1033ca91e23c2a91a920ea94a,0x9192b23c7ad1919333c2198133c1f23c,0xb0b033c9b2923c8ad4a4a670c1b133ca,0xeb8323c0223c1033c897e23c40123c00,0xffb4513c4af94afb0001623cd9523c08,0x3c5a0a66f40a0a7f1c1b7b4990d4a866,0x44b4a6b4949933c5a1733c45a1115a83,0x66fb13c4aab74a9f1c4513c8833c4b4a,0xd76f04141f01b33ce13c5981d733c2b,0xd002c0aff1cf9085ad01bfcb115976fa,0xc5a839398dd399ad8cb18ad2bfcb107a,0xa1b9a88143cfb48dd8f33cc4ff95ae33,0x1243c45a1115a443c5a0a143c4d4f1b9,0x8443c39343c4502c39643c3939543c5a,0x989393977ead943c078dd786facd700b,0xdd00e33c3bf898939943c03980f89a93,0x6f777f33ccadd971bad005f8996f78d9,0xf951ff9e43cf98c43c77b43c07043c78,0x53c07143c77a6f788053c47943cb43c,0x3cd6feadc6f7153c0776b41f7aadb6f7,0x9e43c8891dad14d62db980b253c397c4,0xf0aa90a89970c1a951f0a9a9b962d898,0xe6f89053c0415]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := decSt W_tab 398 [0x176222e23f,0x118a8bfc31,0x1769e2ed12,0x11ca6d5923,0x61b3f8e91,0x118ab233e9,0x24663d0b81ae,0x1b458a81b8f3,0x26cbb1582c99,0x3d5005b78a7f7,0x3d5005b6099d9,0x246666498a8e,0x245ab71bbe6f,0x175bcdfac19b1,0x2468f05d841a,0x2468f0780afc,0x217f8b10eda39,0x217f8b1297094,0x217f8a9a57725,0x217f8a98d6907,0x217f8d2e32a81,0x217f8aa1e4b35,0x245ab71a56d1,0x24663d1dc325,0x1b45a8a8b59f,0x17624defa5,0x1b45a890a781,0x11c301822e,0x1b4599889725,0x972d324c565,0x1b459a1e7bde,0x11c3018866,0x1b4599a0c2cd,0x118aad6495,0x613d3bc1d,0x972d324e2ef,0x118aad5e85,0x613bbadff,0x24663cf2ef7d,0x1769a4ebba,0x1747b8e40b279,0x1769a3fd53,0x245b7a99cbe5,0x1b464e001f07,0x24663cf285c5,0x245ab71a957d,0x24663d0a732a,0x24663f0ad10a,0x24663dc22872,0x176a765472,0x1ea8ed20e73a1,0x1ea8ed22909fc,0x1ea8ecaa5108d,0x24663d0a6d61,0x24663cfc0a53,0x24663cf24185,0x246640be069e,0x245a91903a7f,0x1b4564f68da1,0x249ad50c02c1,0x1b85a87255e3,0x24663d834102,0x245ab7bc4261,0x245b72fdad05,0x95b4f3efdb1,0x245ab725ac59,0x24663d882642,0x24663d88264f,0x24663f9710fe,0x24663d881cd5,0x246729c79e3c,0x245b7a99d21d,0x1b464e00253f,0x24663cfc30d5,0x245ab724408d,0x24664056037a,0x24663cfc450b,0x245ab72454c3,0x1769a55572,0x251b5fb9abf9,0x134e1770caf37,0x24663dc22876,0x176a765476,0x24686553fd82,0x1ea8ed20e79d9,0x1ea8ed2291034,0x1ea8ecaa516c5,0x24663cf2415d,0x245ab71a5115,0x24663d0a6d2d,0x24666651e5ce,0x245ab72419af,0x1b458a8a6cd1,0x24663cfc0a6e,0x24663cfc0a1f,0x1769a402c1,0x1769b035e6,0x24663cfc09e7,0x17622c3c77,0x118a955669,0x178b81fdf1,0x11b3eb17e3,0x24663d83508e,0x1769a45996,0x1b458a8a53f1,0x245ab7483da1,0x245b7315d8ad,0x1762b379cd,0x4149a6b434825,0x604bd4d51,0x118aa3b989,0x245ab71afda7,0x1b458a8150c9,0x1b458a80fff1,0x249ad539ef4d,0x1b85a8a0426f,0x95b4f6cea3d,0x1b458a80c1d3,0xcd8087af27121,0x245a91beb613,0x1b4565250935,0x24663f9e41d1,0xa25bf3d531ea1,0x1b456524b85d,0x24663f9e41f9,0xa25bf3d531ec9,0x1769a6c906,0x176222cf97,0x118a8be989,0x17661c0b4d,0x118e85253f,0x1b456524614d,0x5df575aad,0x118a8bab6b,0x4622aa2659,0x24663d0a6739,0x1b46467c2597,0x24663d834181,0x118b1c8d87,0x95c4afa76c9,0x245ab71b1687,0xa7f904220f1,0x245b72fe7277,0x6c096fe31,0x604b3a253,0x1c3ac01cdca8,0x24668be80c00,0x245adcba3fe1,0x245bdc3c8b39,0x972f8bfdea9,0x24d54c2d4a79,0x9a7980c74340,0x123b67c9e8,0x9a7a315b0220,0x1c57f5e63f77,0x1b45c6a7b18c,0x1be32d290e78,0x9b8d3f5b4b9,0x9a79811be030,0x9b2e9c0d2670,0x9a79811be034,0x9b2e9c0d2674,0x9a798fd41160,0x9a6de0a64541,0x1b45703ed127,0x9a7980fc743c,0x9a79e27aed70,0x221080da414c8,0x9a854679c439,0x1b5cd612501f,0x9a6de0a63f3a,0x9327cdef7ed,0x2466a26f22c8,0x245af34156a9,0x9a7f675ee4b9,0x118aca673c,0x635c4db2e4,0x635c5c2bb8,0x6354d83249,0x118a979d8f,0x118acad0f4,0x635d0087c8,0x63557c8e59,0x9a7980eb88e4,0x1b45a897c42f,0x9a7980c7430e,0x9b347b1e57c8,0x13df6a3956aa7,0x9a79e63cea28,0x9a6e370f1e09,0x118acb4ee2,0x118aca6424,0x118a92c845,0x11f0086f48,0x640daa329,0x9a7980c748f8,0x635c575c68,0x9a7980c748f9,0x6354d362f9,0x1b457032be6f,0x15e92affae0,0x6363d418a9,0x11999383ef,0x1b457032bffd,0x6354d35cf2,0x5ea65b95d,0x1c3abff3c8c4,0x1c3acf008968,0x186946841cdc9,0x1fa1d8917814,0x1c3abff3c0fe,0x12285c97a8,0x1228663e10,0x118a92c84f,0xfb3a26ba61,0x1b4599e46e98,0x1b4599e46e9c,0x1b459994ad40,0x134d6002bc80c,0x1b45998fd767,0x1b9d12164bf0,0x972b8e2f231,0x1b45998fd153,0x1b45998fd13e,0x1b9d120a441a,0x24663cf97be7,0x24663d4e8d6a,0x24663d4e1bec,0x24663df9b52c,0x2466cf86fb68,0x245b20592f49,0x1b45f3bf826b,0x251b583f5757,0x24663cf981c3,0x245a9cd87e12,0x24663d4e8d6e,0x24663d4e1bf0,0x24663df9b530,0x2466cf8701a0,0x245b20593581]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelNA s15_T 6 s15_d_6_6 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 806 [0x962d39953c39853c89153c0489189189,0xa6fa53c0a4bf0a83b253c39425f970c3,0x91bb6f390ccdb53cd9a70cd9b53c040a,0x935ff5d92dd91bc6f39076f0ed9b70cd,0x53d4a1974970c51f5919d9d91bd6f0d,0x3c99d53ca91c53c0a9a94eadc53c200a,0xcd70ce53c0b299dd0e19d70c992919d5,0x63cd70c34d34d063c7f53c01de53cf53,0xe70c20d263cd70c163c191986f7d70c0,0x9263c7463c01df70ca919163c363c20d,0x9a9970c363c0a9a999a1d7080c463c01,0xb47ab77189280c463c0a98989180c898,0xe53c970c89a9563c49a94b9563cab77f,0x9663c4ad70c96fcb49d70c2978d4a198,0xfb4778163c7063c763c29663c49763c5,0xd70cd43c219d70c19863cc43c8863c77,0x9d63c8c98af9c63c19a63c4a88a63c49,0xf6fa919f9e63c01d88e63c475bc53c2f,0xc80bf6f17f9463cc9add153cf63cf98,0xbf6f07197c977807f4b4af9073c00d48,0x741f241f1b07fcb4a19b6f00dd0dd0d2,0xc01e7080c773cc6f673c673c7751f077,0xd0dd6f4a0b373cd9ab7873c8873c7f63,0x42ea999f0d2b60d39973cd0d473c4919,0x99827f89f63c048918941a73c89e63c0,0x3c02dabf6f01a9898988b073cd94d53c,0xb1f0d37f853c1b27f399b07f6b39a9a7,0x473c49a902d0bdc73c9990d8b373cd9c,0x8b33ca906b17fd9590f0d0ed9e73c02d,0xc0d9d9970c673c0d93976fabd9b33ca9,0x3b973cdb016d0ed91b873c800ed91533,0xb340c3d084d015aa65fcb4b09abf39d9,0xd39397930df73cf9f95a83939f73c399,0xa95d3369334bbff95a094910d8f73c30,0x9b6b0999fbeb2a51d0a083c79cb994b,0xa83939bdd0eeb0939d0f693901000a29,0x3c48bf1b9a9a698283cfb4bddf969695,0x94947f5a161f45a114b090971f5a0a28,0x36b496b499b333871f3969439696b0b9,0x1097b2a5a0a2a40a2a0a2aab5a5a6b1b,0x15a81b397930df93439f93a5a13a45a1,0xc683c3335a5a3939683c39c22c4a395a,0xe22c2a391b393988783c780c79bdd513,0xaf22c94d792aab38a83c39783c1b3939,0xc795a83ad5d0e5aa83c880c883c0b9a5,0xe2aa80c883c613c395d5ab83c980c983,0xb80c3a61f95d2ac83ca80cdb32a283c0,0x3cfb2a393ac83cb80c093983c3a56f3a,0x4d1e4b2a5a90d2a792a9a2a2a90d2a81,0x2a2a90d2aa83cd83cc80cc83c090a5a0,0x5a1b5a83a0947f49d83c90d2a790a71f,0xcc1d3a7909913c3ac1d1e3a5ad80c3a3,0x3c910c832cd3d09994b09632c8b99d83,0xdbf45d2a9a88f83c4b8330d30da13ce8,0x39ebf391b395a57fb10cf83c9910d10d,0x93c7b5a1b5ae5d0909857f39093c9939,0x83cbae83c77593c7493c0393c5aa10c1,0x950493c456975d7b6b398b29193c20df,0x77593c72693a20]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := decSt W_tab 398 [0x1b45f3bf88a3,0x1b94d86034,0x246653886498,0x245aa45a9879,0x251b58f4a680,0x251b583f5d8f,0x251b674c25f0,0x134d5d6dac023,0x24663cf981ae,0x24664c03ed3a,0x1b45703c743d,0x24663d2eace0,0x119a1f12ebec4,0x24669ead2c48,0x119a2003b85a0,0x247202b5a7e9,0x1b5cd61bfb0b,0x9327ce8a2d9,0x1b45703ed115,0x24664bfa7a22,0x1b4570330125,0x1b457032e0f2,0x24664bfa597c,0x1b457032e07f,0x119a1f12eb707,0x119a2002f7dca,0x1b5cc367cc57,0x1b457032c93f,0x24663cf97baa,0x22107fecc7ddc,0x1b45c2e5ad13,0x1b5cd612500d,0x247203a012d8,0x24664bfaaa54,0x22108604af710,0x1bdd55861beb,0x2d92cbb80869,0x9327cdef7db,0x1b4571987604,0x28e0bf4eb1be8,0x28e0bed672279,0x28ec110227f00,0x118ba8c5ac,0x1a4adb92054,0x28e0615d03c68,0x1a4adc79928,0x1a4a6439fb9,0x118a979e42,0x24663dc6ee86,0x1b4599b8e83e,0x24668bdc1b7c,0x245adcae4f5d,0x24663d231b46,0x176253492c,0x25213750aaea,0x118aad7d76,0x1769a421fd,0x24663d22b7b4,0x1769d6e3b4,0x176252ea45,0x118abc0437,0x9a7f5fdb0744,0x9a7f58570dd5,0x9b347b1e5332,0x118aca5f8e,0x635c4dd06e,0x9a7980c027c4,0x635c503b34,0x6354cc41c5,0x118a8bad0b,0x135c7f8db0,0x12285c9312,0x1b459994cbfe,0x1b9d198e4ea4,0x972c05af4e5,0x251b58442cea,0x251b58445226,0x246653b82ffc,0x245aa48a63dd,0x1b4577f0b6ff,0x24663cfe5162,0x24663d2ea84a,0x119a1f1338c9a,0x2466537eee64,0x24669ea60b14,0x119a207b38854,0x247d9f49dbc1,0x1b6872b02ee3,0x245aa45080c6,0x93e197cd6b1,0x1b4577b6d3c9,0x245add7bb5fa,0x1b4599b90106,0x24663d22ab42,0x24663d18e7b1,0x24668c02a26c,0x245adcd4d64d,0x1b45b03b296f,0x24663d229aaa,0x2466ee645bfc,0x9a798194bd94,0x1b45c6d0c88c,0x9a79cfb5d360,0x9a6e20880741,0x245bd1c40fe4,0x1b459a5d4bfc,0x24663dc6f638,0x24663dc6ee7b,0x24663cfe524b,0x24678b6f2ce0,0x245bdc4160c1,0x1b46afa7b3e3,0x972f9861930,0x245add7b9d27,0x245adcba4144,0x24d6805c49e8,0x24663d229a78,0x2466405fa6c0,0x1c3ac01cdfc4,0x1b4599b8eff0,0x1b4599b8e833,0x1b459994a70d,0x1b9d51f80df0,0x972f8c4b431,0x24663d2298a3,0x24668be81238,0x245adcba4619,0x24663d22928f,0x24663d22927a,0x24663cf24fa7,0x24668bdc0a62,0x245adcae3e43,0x1b45b0149165,0x2466537ec14e,0x245aa450f52f,0x24663d22b93c,0x24668be88d0a,0x24668c186350,0x2468d9e008d8,0x119a2401d47a0,0x24d553b143e9,0x1bc02717970b,0x245adcba4012,0x995cde43ed9,0x1b459a42b590,0x2467621950f8,0x245bb2eb84d9,0x1bd24f31c93c8,0x1bd24eb989a59,0x11e4f2a74e4,0x11e4f38edb8,0x11e47b4f449,0x118a979dd2,0x9a7f5fd8900e,0x9a7f60018e34,0x9a7f587d94c5,0x466a4f6bd807a,0x9a7980e6aeb2,0x635c4dc3fe,0x635c76c224,0x6354f2c8b5,0x118ab233fb,0x12285cabda,0x1b459994bf8e,0x24663deda274,0x24663d4e2d06,0x24663deda278,0x24663d4e2d0a,0x251b584445b6,0x246653a4d9dc,0x245aa4770dbd,0x1b4577dd60df,0x1b68ae95f803,0x93e55629fd1,0x1b4577dd5ab9,0x9a7980cc18c8,0x24663cfe524e,0x24663cff213a,0x24663cf30b6f,0x1b4577b77ebb,0x123b67cd04,0x9a7a315b053c,0x1c57f5eb14ff,0x2466ed8d3c57,0x1c57f5eb1b13,0x1c57f5df133d,0x118a979e6d,0x2466537f265c,0x245aa4515a3d,0x1e1c5981e7587,0x24663d311ac0,0x2466a273f850,0x245af3462c31,0x174c780ea5b07,0x9a7f5fd87d6f,0x9a7f5fe6fe00,0x9a7f58630491,0x9a7f5fd8775b,0x9a7f5fd87746,0x9a7f5fdaf62a,0x9a7f5856fcbb,0x9a7f5fd89e08,0x9a7f60174f18,0x9b1d1cd13b78,0x2210dddb70168,0x9a7f6ee2de29,0x2466537e30df,0x245aa450664d,0x9a79974cedbc,0x9a6de81f219d,0x46653253a23bc,0x9a79835b2584,0x466a4f6bd67a7,0x466a4f6cbe838,0x466a4ef47eec9,0x9a7980eb8c00,0x1b45a89c99b7,0x9a7980cc1896,0x9b347b1e5ae4,0x9b347b1e5327,0x13df6a39a402f,0x9a7980fee220,0x9a79e641bfb0,0x9a6e3713f391,0x2044cf80716c,0x47eeb24bf5c,0x1b45c6ac7f4e,0x118aca6740,0x118aca5f83,0x118a979dcd,0x11f00d44d0,0x640df78b1,0xa383589302727,0x9a7d0a5c88ac,0x9a7d0a6b0180,0x9a79811be34c,0x635c4de62e,0x63d0cb4d28,0x9a7980c008b3,0x9a79974bf4fc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelNA s15_T 6 s15_d_6_7 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 791 [0x61dcbba2a697693c776977fb47697269,0x9ab00d861dc83c8a2a2a19733b13c873,0x3cd13c490b76d791b792a596b39796b3,0x9db90d0b76d2a292a859e13c4b091a08,0x39793c0eeb0979f698b998b11d31d59d,0x9c93c698a93cfb4793c69f9698893c39,0x914b18881f0aa93c40a89f83b893cab4,0xa3c3969439690b991b81f1b93c4993c0,0xe39695a3c2114a3c2111477f8c6d40b0,0x6a3c69f92f9287a3c396a3c39394a3c1,0xb45a3c0a83b7a3c0a69ba3c69887ffb4,0x69390b2baa3c148a3c1177f2183b87f0,0x91b3c393952f693e398fa3c693946939,0x96b3c69897ffb41b3cf969f96982b3c3,0xb3c1bb3c1183b97f0b40ad83b2b3c0a6,0xf0ba7f6939469396939391b2b5b3c143,0xed3939fb3c39eb3c39db3c39eb093962,0xdb1f7a3ceb3c1bdb3cc7f398b7f0e39c,0xb93c297fa93c0e69269c7f8a3cfb3c20,0x69bb69c93c0a6b3c0aba3cdb030d5b3c,0xbdb81f8a9bdb67f91fd93c9bcb67f069,0x2d0b3c00d09bb3c0b1a3c2b9fa3c10d9,0x3944e50ccb10d50c0af908b50ccb1698,0xb006983c3c70110951dfbf0a0dd6975f,0x9b92465f5a3c15173d5c3c3cd4a3c390,0x2c7a3cd42c6a3c0a1dc42cfbafda42c3,0xd3c3c1bd73d642c718c0d48a3c0e0fe4,0xaa3c1752c87f0f0d1cf8960d885f894d,0xab53d08c3c07c3c00a53dc1f0f8d6c3c,0xb3c0977f11da5f8ea3c0f4d2cfda3c0,0x9f9690b00015b5f0d52c0a3cf0c52c39,0xc40a0ae52c1b9a9a6989c3cfb4bdd696,0xc5a1ac3c45a091114b15abc3c5a0a9c3,0x5adc3c18bc3c3969439696b0b9949cc3,0xf1b9a1b9a880d3cfb48dd8ec3cf52cf9,0x3c5a11d3c45a1115a3d3c5a0a0d3c4c5,0xcf83983d3c392d3c44cf39643c39394d,0xdc3c4462c5d3cbdd5a398395d3c0e395,0x5b9c3ca6ffc3c697692ec3c7069562c5,0x70c09b53ca70c10dead30d5bac3cc13c,0xa839396d3c39662c0b04d982d09023cb,0xc62d7d3c6943de43c6b4930d6d3cf95,0x7774d7f10ad9d97d3c69cbd9696949e8,0x8b99862c9930d2b100a90a00049e7f69,0xb1103c3940dd27d11b9a00e7f4b0910d,0xb49bd3c30df94939ad3c30d1439f9093,0x5acd3c39dd3c69cd3c39d62ccb1110da,0xb690e3c5a5a3939fd3c39eb0939ed3c,0xd3c8dd30d8dd2e3c691e3cf62c691b3c,0xcf651c493988e3c0e3988883e3c397b6,0xc49f396b498b99398ae3c393e3c39396,0xc499a8ee3c9a698ce3c394e3c0e39172,0x3c9b0e5a0b3b5e3c395a10d9a272c2b3,0x9d7f5a0b3b6e3c395a5a1b5a5a3b3c0f,0x69491f3c691ddc32c69fddfb409672cf,0xf3c695a5a0910b696982f3c4690e3c3b,0x7cf97f5a2f3c2dd4f3c5f3c4691b5a4]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := decSt W_tab 398 [0x9a6de81e28dd,0x9a79811be350,0x635c4de632,0x9a7af1005de4,0x9b2ea38774d4,0x63d0cb4d2c,0x635c4db15f,0x9a7980cc1e80,0x635c5c31f0,0x9a7980cc1e81,0x6354d83881,0x118a97a3c7,0x635c4dab4b,0x635c4dab36,0x9a7980c016aa,0x635c502a1a,0x6354cc30ab,0x118a8b9bf1,0x9a7980fc7758,0x635c4dd1f8,0x15e92a65790,0x1b4577b6b7df,0x9a7998148c50,0x9a79e27fc2f8,0x635c8c8308,0x22159d060b038,0x15e92b4d068,0x636b581219,0x9a79974bf83f,0x11a1177d5f,0x1b4577b6b96d,0x6354d8327a,0x9a6de81e2dad,0x5f1e9b2cd,0x118a979df2,0x24663d1dc31b,0x1b45a89c9fcb,0x1769d1e8f2,0x1b45a89097f5,0x24663cfe519a,0x24663cfed37e,0x24663cf2bdb3,0x2521375091ff,0x24663cfe517d,0x24663cf24fdf,0x1769a3fce5,0x1fa1d8917b30,0x1c3abff89686,0x12285c9ac4,0x12285c9307,0x12286b1398,0x118a979dd7,0xfb3a2b8fe9,0x1b4599e471b4,0x1b459994a6da,0x1b459994a6e7,0x134d6003095ce,0x1b459988971b,0x1b9d198e2f8c,0x972c05ad5cd,0x1b459994adab,0x1b4599e471b8,0x1b459994ad12,0x1b459994ad1f,0xc6a5f34200,0x1b459994acef,0x118aad648b,0x11c2f57268,0x613c7a649,0x1b459994a6db,0x1b459994a6c6,0x1b9d198e3d8a,0x972c05ae3cb,0x1b459988a53d,0x1b459988a528,0x118aad5e62,0x11c2e96a92,0x613bb9e73,0x24663cf3276b,0x1769a56b36,0x1e179a574ccef,0x24663cfe516f,0x24663cf24fd1,0x1769a3fcd7,0x24663cf2ef73,0x1747b8e40b26f,0x24663cf250b1,0x251b5893f7dc,0x24663df9b848,0x24663d4e1433,0x2466cf8bd0f0,0x245b205e04d1,0x1b45f3c457f3,0x24663fa7f490,0x24663cf285bb,0x2466537e7204,0x245aa450a5e5,0x24663cfe638e,0x24663ebfe34e,0x2466537e863a,0x24663cfe5d56,0x17622e8fe6,0x251b58381d43,0x251b6ec4098c,0x245aa45061ae,0x251b58442cdf,0x17de21969f,0x24663dc220ac,0x1ea8ed20e7397,0x1ea8ed21cf428,0x1ea8eca98fab9,0x24663cfe574b,0x24663cfbfa85,0x24663cf24162,0x1b4564f67e5d,0x246640bdf712,0x245a91902af3,0x1b4564f67e15,0x24663cfe5100,0x24663d2ea836,0x24665446cb28,0x24669ea5ebfc,0x119a207b3693c,0x247d9f198471,0x1b68727fd793,0x17622e8385,0x17622e89e2,0x245aa4f252c9,0x93e194c7f61,0x176d1b1310,0x52e36166c04,0x246653890af2,0x245aa45b3ed3,0x24663d4e1c1c,0x24663d4e1c29,0x251b5893f7e0,0x24663df9b84c,0x24663d4e1a6b,0x2466cf8bd728,0x245b205e0b09,0x1b45f3c45e2b,0x24663fa7f494,0x1ab72321cc,0x17de219e88,0x24663cfc30cb,0x246653881d14,0x245aa45a50f5,0x1769a52540,0x2467ad3294ff,0x1d81e8faf043,0x24663cfc4501,0x24665388314a,0x245aa45a652b,0x251b5fb9abef,0x251b58443317,0x17de219cd7,0x17de301d68,0xc6a5dd7f93,0x24663dc220b0,0x24686553f5bc,0x1ea8ed20e79cf,0x1ea8ed21cfa60,0x1ea8eca9900f1,0x24663cf24153,0x2466537e2d9c,0x245aa450617d,0x24663cfe5736,0x24665387e6aa,0x245aa45a1a8b,0x1b4577c06dad,0x24663cfbfab7,0x24663cfbfa70,0x1769a4029e,0x118a954725,0x24663cfbfa5a,0x1769b0265a,0x24663cfbfa5b,0x17622c2ceb,0x118a9546dd,0x24663d2eaffc,0x1769a4232c,0xb5268e47c4,0x1b4577c062cb,0x246653c6b094,0x24669eb201d0,0x1769e2da70,0x119a7d04e7240,0xb5269cc6d0,0x1778b80e59,0x11a121284b,0x245aa47e4e09,0x5f1f35db9,0x118a97a3b5,0x2466537e7392,0x245aa450a773,0x1b4577b6fa95,0x1b4577b6da62,0x2466537e52ec,0x245aa45086cd,0x1b4577b6d9ef,0x24663d2ea83f,0x119a1f1338c8f,0x24669ea5f9fa,0x119a207b3773a,0x247d9f2f4555,0x1b6872959877,0x245aa4506fac,0x93e19624045,0x1b4577b6c2af,0xd179cb3262b37,0x24663cf266c7,0x246640d3efee,0x245a91a623cf,0x1b45650c76f1,0x24663e91f6cb,0x1b45650c56be,0xa4a13efb9d217,0x118a8c0598,0x246640d3cf48,0x245a91a60329,0x1b45650c564b,0x24663cf26741,0x24663e91f6da,0x118a8bb392,0xa4a13efb9d226,0x24663d2ea84e,0x1769a6929c,0x176222992d,0x118a8bb31f,0x1b45650ca8ae,0x118e6d6e2e,0x5df3fa20f,0x24663dbad8a7,0x119a7d03feb77,0xb5268e4007,0x1b45650c3417,0x246778993baa,0x119a7d0426a6a,0xb52690befa,0x176603dfa5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelNA s15_T 6 s15_d_6_8 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 1115 [0xc691e3c0e697f3c2e695b3c3f3c6f3c1,0xbf3c092e3cfc3c6969af3cf96981b5f3,0x93e3cbf3c30df995df9df3cf9696f3c8,0x692b8f3c8204c5e3c0d3c69888ef3c46,0xc1d3c9f3c95db80c372c95d84bef3c0a,0xbb692d3c0e6930d690b3bff3c3b696e3,0x39b72c1a72c77d9999d80c2bd83b004c,0xc72c3bd9962d992bd8818f5f3c697e3c,0xe3c38fd04c488bbdf3c9a9e3c398e3c1,0xfbef3c0b48cf10dbb51d0a18fe04c0aa,0x1b28f81bebff3c094be3c0911b804c88,0xbd414cee3c490a0beb004c4949cf4939,0xa4104cfe3cbd3c9a5afb094940af72c4,0xc6b9b5a9ad04c6949399a0e69514c5a9,0x51d082c814c2e9a714c0a3d3c514c614,0xf49acf91f9a9a914c5a6b204c9a9a10d,0xb404c090aa1f5a5a8b5a5a614c5a9bf7,0xc490a282ca7f914c10dc4dce3c10d9b9,0x14c6f3c1b0e5abb3ca20c09498b9b504,0xccb3c49c1db14cc14c0940d09b14c5a1,0x6949643c0e69e80c496bab08f6b094d3,0x11d14c011e14c894eadd14c24b1b314c,0xd394ad3c99b943d024c125f14c99f14c,0x92c3940d8989024c5891d32c40d2b440,0xbdd5d3c8224c492cb7f09124cafd27d2,0xc093939dcf998b993988888424c0930d,0xb524c0910d692cb1f9a9ab24c394b424,0x24c39624c0939792c396b0b99395a0b3,0xcd24c5a2b724c1b5a5ac7f994b09098c,0xc7a2dd92c00df8933d9dd00bb124cb92,0x7fa134c0777324c786f777cb224c7f24,0x43d134c20d190c234c43d424c20d30d7,0xf7d1f334c077524c769778334c43d397,0x24ce92cbb07fa434c077724c4b20d7ec,0xca1d89b24c09a1d48fa910d39924c998,0x62d234c889890a2c09d9962d62d39f92,0x9c4d334c039891dfa9180cc4dc4d1e89,0xfb476971b8940d434c0398940d40d898,0xb892a2c5bd62d2b462d4d7f4534c6977,0x1f3c46975d9944390c1162d8989534ce,0x9093df3f3cb902f3c5b2c894b2ce24c5,0x56b6978d692075d526954df007188956,0xd2c9894f3c821734cfdf69734cfdfcdd,0x95f3c299596f40d89893dd5898918940,0x5f40de1f15df899b2c40de5f6bd8989c,0xb2c0726ddb2c0729d934c0cb2c49d00f,0xa34c1cdd5a2d11711b95106fd97a34ce,0x972fa8bfa7e1f5876f3c772c9cdd1a2d,0x34c698c34cfb4b34c69f9226977fb476,0xd034c27f3c76969269d34c7693cc34ce,0x7f34c576972269699f3c26a2c78f3c3d,0xf9777144c778f34c6977044c87697697,0x3cfa22cdd244c696943d88244c77fb47,0xbe1f744c892134c044c644c2c9544cbf,0xc82c43c6969fa944c7744c02cf3c777e,0xf3cf930d71734c0fdf8977d43cfa8844,0xbf93dd00d43d69ff3c7bc9ef3cd1f8ad,0x88c44c47234cd14c0b344cb44c2a44ce,0x4cf98f44c4f943d644c390cf9a44c43d,0x9744cf44c8aadd254c053c334cc44c15,0x54c17f9434c1bd44c7a2cc98354c0a7f,0x3969f9844c00d490ce44c654c004c0b3,0xe43c077754c87a6f7769104ca6f8454c,0x54c30d6977154cbb6976976969854c77,0x7c54c1e7a54c8204c78a54cb6f854c9,0x2c954c7254c069f7f77b54cd54c7c44c,0x4cd54cd1fd1f9b354c077404c778a78a,0xc6f00dfad5ff54cfafa8b454cd969794,0x94b1b654cbb69d6f69690b7b58f3b697,0x938f10d39924c6df99804c518f0c2ca,0x3d0ad04c82d49d04cf3d3962d49b04c1,0xdc4d71ff04c690c60de04c82da9e04cf,0x59d89199164c490b40d47f114c09c911,0xd89cb1401f896ddf0d28f89f0f60d5dd,0x4ca44c62df3d17dd69d62d62d9962d62,0xc2c7bdc04c314c364c40d264cc4d4826,0x4cf3d62de14c8c2c79d990e62d464c47,0x16f564ca98918940a764c4f3d8564cb4,0x9d44c048936d664c1891864c89c44c04,0x8864ce44cd94f14cac2c87d9988964c8,0x44c0ac4d411f790c0a0a9b264cc4d41b,0x4d1e64c054c0940d4364c40d40de64cf,0x89154c49c4d39cc2c46df64c49c1d89c,0x274ca9990c89897b864c3968f39d1d89,0xf354c010ae64c0e8968f89254c8897df,0x78]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := decSt W_tab 398 [0x118e6cf997,0x176222820c,0x5df3f2f05,0x118a8b9bdf,0x17622f2078,0x24663cfe5132,0x22107fecc80f8,0x1b45c2ea829b,0x24663d2ea882,0x24663e9e3370,0x2210ddda8a7a8,0x15e92a676a8,0x118ac7f4bb,0x11a1177d4d,0x247ed7e8df08,0x1779a27948,0x1b69aa5b1c2b,0x2466537ea3c4,0x22108604fcc98,0x1bdd5d0a155b,0x24669ea66224,0x2468da106028,0x2210ddde758b8,0x15e92e527b8,0x24669ea6114c,0x11ec3f3b9b,0x5d245b90f8018,0x221ab9aa14518,0x28ecb7a809,0x5f1e9b2bb,0x118bf148a4,0x27be19ba95a6a,0x198fe8b654a,0x27bdbbcbc5344,0x1b45a897c4e7,0x24663d191dbc,0x1b45a10cc0b9,0x1bd1f142124e4,0x1b45a897c472,0x1bd1f1421391a,0x1b45a8b73066,0x24663d18eea7,0x24663d1dc359,0x1b45a8b73637,0x1b45a890f859,0x2521377e7e89,0x1b9d4a6f3f22,0x1b9d4a6f455a,0x1b4599b418e1,0x24663f1e272a,0x245ad5317d56,0x2467840aa408,0x1769a561e2,0x246937c33c75,0x1fe755da774b,0x251b58639f09,0x134d60f33b963,0x2466406bb97c,0x2467840aa40c,0x24663cfbf79e,0x24668461b8e6,0x245ad533ecc7,0x1b45a89a3fe9,0x1b45703cfe9b,0x1bb4706f7c8b,0x98a173c2459,0x1b45a897ca55,0x1b456507f3cf,0x1bb4653a71bf,0x98a0c07198d,0x1b45a89094eb,0x24663cf35929,0x245a9ccd7fe5,0x1b457033d307,0x24663dbd49a1,0x245a9d97705d,0x1b4570fdc37f,0x245a92518517,0x1b4565b7d839,0x24663faf31c4,0x245a9d515829,0x1b4570b7ab4b,0x245e1baa4501,0x1b48ef109823,0xa655375872e30,0x1ea8ed20ec90c,0x24663cf241c5,0x245b6033bd6d,0x1b46339a108f,0x24663faf829c,0x1ea8ed20ec910,0x1769a40301,0x1762a763f9,0x118b107deb,0x1762233317,0x118a8c4d09,0x2b0a54fb5294,0x2b0a54fb5298,0x25212fd8b93f,0x13df6a397e661,0x972b8d76849,0x972b8d720c5,0x972b8d734fb,0x1b459a451892,0x1b9ef6d1c8e6,0x1b9d06cdf5e6,0x972ad9a9c27,0x9170071fd2d1,0x972b978cda9,0x9738b46249d,0x972b8e11359,0x972b8e0cbd5,0x972b8e0e00b,0x1b4599904a6a,0x118aadd78e,0x11c4286814,0x134e177165a49,0x11c2f31286,0x1b4599924d07,0x613c54667,0x5d8c46dda9,0x972b904c8e9,0x6144a2ba1,0x5d8111d2dd,0x973a956153f,0x972b8d811bf,0x245a92f5e127,0x245a9e178af1,0x1769a40346,0x17636d96c1,0x1762239e5d,0x2468f7e1743d,0x1e1799dfcf42f,0x246641cca9b6,0x245a929edd97,0x24664caaa610,0x245a9d7cd9f1,0x1769a40303,0x176a56df30,0x1762d2e5c1,0x1769a72fa2,0x1762233633,0x24663e388ead,0x1747b8e4cd31e,0x1747b86c8d9af,0x2471f0c54139,0x2471f0561201,0x245a9ce9693d,0x24663cf2420b,0x245c50b2eb6d,0x2471f0757df5,0x24663cf998e8,0x24664c0d8a4c,0x245a9cdfbe2d,0x24663cf241d7,0x246765cf3e14,0x245bb6a171f5,0x246783e65de8,0x245bd4b891c9,0x2468655d9908,0x1ea8ed994e119,0x119a1f4f32f96,0x2460783fe45d,0x1b4b4ba6377f,0x24663cfbf770,0x245aa0a9000c,0x920f272df4d,0x245a9ccc9079,0x24663cf9dede,0x24663d9dd76e,0x24664cee5380,0x247327d0a7f9,0x246774d730f4,0x265cad6f3591,0x1d4780d588b3,0x24664c94e52c,0x24674b81550c,0x119ada420f3f1,0x24664bfa4b7e,0x2472ebb0dc79,0x25b918ee0bd1,0x2d75a4cd7cf9,0x24663cf97bbc,0x245a9e5b3861,0x245c3de8fbd5,0xa79932106c1,0x245a9cccfa31,0x245a9dee73ed,0x245c854ebd7d,0x2471ffcd3419,0x24663cf98271,0x245a9cd76797,0x1769a639fc,0x2471ff5e04e1,0x24663cf98242,0x245a9cd71e85,0x245a9dec0929,0x1b4571525c4b,0x1769a40347,0x17634214f9,0x118bab2eeb,0x2468e51784a5,0x1f66cee2b1eb,0x269715923d3f,0x1d81e8f89061,0x3833629dd3ee9,0x2471ff7d70d5,0x24664cb6bbe4,0x245a9d88efc5,0x1b4570ef42e7,0x251b5fb9ac73,0x1769a40313,0x176a62f504,0x1762defb95,0x118b481587,0x24663e314e61,0x1b4754fa5433,0x251b5fc5cc9e,0x251b5841d32f,0x134e176fe3981,0x134e18606249b,0x24664e432174,0x245a9f155555,0x24663dc21f29,0x24663cf9829c,0x246783e66420,0x245bd4b89801,0x24686553f435,0x2468655d9f40,0x24663cf98304,0x27b55971d0a9,0x1ea8ed21a9a7e,0x1ea8eca96a10f,0x1ea8ed2e32d28,0x1ea8ed99e8c29,0x1ea8ecb1b8649,0x2471efebb851,0x1769a40299,0x25f38888ec3d,0xb5268e463d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelNA s15_T 6 s15_d_6_9 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 598 [0x78f454cd9390a8df11d37fe6f014cc4d,0x64c40d474c214c40d89e1f50e8940d89,0xfc2c97d99c1db64c314c78f58f09cb19,0xdb00b01120101b922252b68f654ceb89,0xc0ab53c99f3dee3ca53c414c0d2c6c3c,0x774ce7f53dc1f674c774c1d2c89d8574,0xb754cfe3c874c9a5a499aa53c2d2c32f,0xc0d99939b53c9df99dd9f3d974c5a9ae,0xf954cdb021fd9d982dd9abd9d962d854,0x4cb74c934c2714ca74caa7c3c2e0d968,0x10df3d814c5d2c8c3cd74c0c74c9b17,0x7d2c084c9a9a53df74c084c6d2c8e74c,0xd9f3dd988ff3d0a284c5a88fc54c9a9a,0xd9d9690cd9384cd99bd54c80d98d2cd9,0xdb0d9a7d4b0909fb78fe54c4b80d911d,0x2d82d8064c0982dad2c0edd9474cf54c,0x84c08584c684c1e91584ce9e911484c8,0x779dd0d53cf14c99c53cd14c239f9395,0xc784c2784c77fb4777596f78d620d86f,0x9f0d11d39d0d88b6f00d8c98af938c43,0xc98884c01d41901d22a90ccb151902d9,0xa1fad0d98f5919694a2bfa7884c51977,0x1b02d98f4b4999902d40d89884c54897,0xe7faa84c07771bf53c00dcaa8f0b191a,0xde70cca01d01db84c20d7fa7b84c0731,0x720d190c434c190c43db8fc90ca91920,0x20d770dd90cb8f07193a777b8fa8f89,0xdf90c2e90cb8f889ebc1d0e897fa190c,0x4897a13a7d84c03777cad84c01d4301,0x3fbcaf92f90c3b2a190dc92c1d89d84c,0x5373a7c93b2a7e84c032a1e7ca8e84c4,0x9891fb89e84c0426f0aa9890a3a7f84c,0x34c2acddbac9820d240d89f84c548918,0xe2c53e1f094cf901d56d0763c2b793a7,0x91aa34c59765dee2c02ade2c0934c2ac,0xdc9144cba66977fb4787c9693c209c9c,0x4c7294c087778294c01d4201d194c270,0xfc9244c2494cd0d394c592244c4a4a49,0x94c42a84c2594c2494c3a3a00dcacaa8,0x7094c5877c9894c7694c087775b094c6,0xdd8a863cb84c2fa8794c8269863c69fa,0x1f28a7c63c193b63c20d894c944c8c93,0xb20dca0a0c01d22f70c994cb1d4201d5,0xcac8f01d1b32]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := decSt W_tab 398 [0x245aa0a8fe4d,0x1b45740f516f,0x2466b1799186,0x25f388950cee,0x119a7d04c125e,0xb5269a66ee,0x24664fd6ca6d,0x177506fcfd,0x119d7016ef,0x1769a4028f,0x24663cfbf79c,0x1b45740f52fd,0x245ad8f5e97f,0x245aa0a90038,0x27869cbd15cf,0x4149a6b34d26f,0x5ee424c5d,0x118a9543d3,0x1769a46ab0,0xb51f13f7d9,0x932792b7ba9,0x11999d2eed,0xb5269819b2,0x247260a755e1,0x1b5d340da903,0x176a6ca014,0x18acdb0149,0x12d5441b3b,0x1769af6ee6,0x24664ca5d088,0x176a5209a8,0x284f0f83c20fb,0x119a7d7d00409,0xb52e1e5899,0x1b5cd25ed569,0x2472375179f9,0x1843a35d29,0x4149a7a3cbd89,0x1d4c91cec9,0x24663d80f3c8,0x24663cfb4472,0x17622e89b1,0x24663cfa13ba,0x1769a40156,0x1b45703c6afb,0x245a9cfa551a,0x245b6f699cd9,0x245a9cfa54f6,0x245a9cd84daf,0x245a9cd6830d,0x932b27fcfdd,0x932b18474e9,0x245a9f930525,0x176335ff25,0x6bcdeac89,0x245a9db94715,0x17622a464d,0x17622bf049,0x245a9e0ddfe1,0x176363ebb1,0x4f79a4e79eec9,0x5ea6f645b,0x1762229167,0x24663cf29e99,0x1769a45fd5,0xb51f0cc26f,0x9210cb4b281,0x118e682421,0x2467bc3cfd7e,0x26454f2488ad,0x1d30228adbcf,0x2466414ef9e6,0x176a41292e,0x284f0ed07162f,0x119a7cc9af93d,0xb522e94dcd,0x1769a67b4a,0x1b4b65e80c41,0x25e7d5b627ad,0x4149a6f07b2bd,0xbe01b05a1,0x1b456507602f,0x1762234f13,0x245a93154d1b,0xaa84fe9229d,0x17622361bb,0x17640f92ef,0x245a92a888a7,0x1763448a9f,0x4f79a4344e3fd,0x5df3a598f,0x48aa7d769381a,0x24663cf9e001,0x2ebd6bb70f4,0x24663cf9df3c,0x1d3d89dbfb,0x2471f22d654d,0x1b5cc593b86f,0x82917ac98eb08,0x53fbce4c180,0x24664bfb3f94,0x1b5e3ed114fb,0x2f5a7bb22149,0x246774d8936c,0x2469786d9bfc,0x59b28f1454c1c,0x39b1b32ff7c,0x246774d80464,0x1769a740bc,0x12c2708093,0x207fb0d5929,0x48aa7e66a4df4,0x2ebd6c51720,0x24664bfac650,0x1b5cc3e31163,0x24664c96a996,0x48aadb6847ae0,0x2ebd6c57aa0,0x24664c957750,0x1769ae3fbc,0x119a2e34cb,0x40443103a20,0x1b5dce15776b,0x246bbb050c40,0x63ea613f8dd70,0x40443b49630,0x1769a75b2a,0x12991aa4ab,0x119a4ca303a70,0x5d245c0876d09,0x2471f1ccb6ad,0x2efd0243c049,0x164668c2f69,0x9326bffb19d,0x245a9ccea749,0x9326ba3d885,0x245c3dea9aef,0x245e90b67a75,0xd604611858ecd,0x245c3de9fc5b,0x1762237463,0x78b824d01,0x6bcd5018b,0x17622b7577,0x245a9ccd7691,0x9326b371411,0xd695b3d13ab41,0x245a9def8271,0x17622ac2ad,0x5eb87c519,0x9345ddd53c9,0x176223d4c7,0x7d2e80ea9,0x5ea65baa9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelNA s15_T 6 s15_d_6_10 := levelStepA_fast (nl := 996) (nx := s15_x_5) (decHints s15_P 661 [0xd8a8ac94c3bf70cd8ff1db8fadd8994c,0x354cadd1bd8fd94ca919ca0a0cc94c01,0xd8a480c07fc90cf94c897c98ad94cf6f,0xe94c4243d3ddf92c9e43cf94c71d2a00,0x981a4ca8f7a2c490c43d0a4cf943dc0d,0xa0cf94c21d3a8c9490c58f3a4ca8fc9c,0x1e7fa77fb47f98776bd8f83caca1a0c1,0xd2a61dba17f490cf1f70d3a7c8f033a,0xbc94c319b54c191977bd8f59319954cd,0xb19778a4c77a4c0876a4c1e75a4c2a7,0xe199a4c480c591b198a4cd0d9a4cadd0,0xc2aca4c7ba4c07aa4c1e72a2a78a0670,0x7d90ce54c480c5bd94c071975a4c7ca4,0xd93b2a79a4cda4cd90cda4cadd0c98a7,0xdbbafa7c0d58761f72c9cddcddfaf94c,0x3a773c70d7faf54c1a0cfa770a4c5777,0xc490c098c9fa4c8fa4c7ea4c0877c977,0x73a7c90677c9fa72a4c5777fa770dda4,0x7973c3ae8f2b4c3a3a2b4c71b4c01977,0x898949280c89994c04897a1183a4c093,0x49c1d89b7d898940d89890a4c5893b4c,0x2d02d71d991b280c02f21d21d89c8f0,0x95b4c0e8990d90da902fd8f5999a990d,0xd94c889a90e897b4c11d7b4c896b4c88,0xfc4dc4d89e94c04fe2c0aa90a890a02f,0xc1dd1df94cd90b71d89d73c78fe90c37,0x4c5489189891c97a40d89094c5489891,0x9897a89140d89c95289c9c98940d891a,0x89c7dc1d474c9b4c8c1d9b4c898b4c0a,0x4c8be93b4cbb4ce98be94bfb3a4c09cb,0xe9a74ce9ebf1f095901ed909bb4c09cb,0x88db4cc74c5959b74c598e990d2a790e,0x4c851d1f2cfb4c0e9a051daa0f2ceb4c,0xa960d89890a0c4c82da91c4c5a0c4c6a,0xd990d82dd93c4c897a4c01892f2c2c4c,0x7f9a4cd95900ed93c4c8a4cbb03f2cd9,0xc4c8b0ee94c4c59598e990d2a791ee93,0x6b4c0777c4c775c4c2a0c6c4ce95b4c5,0x2adbd97b4c8c4c5b0d9d92a0cd98c4c7,0x4f2c1b9a9a53d592a5a0a2a40a0a2a0a,0xa4c045f2c0aa9890a9c4c5a0aaa4c40a,0x9ac4cca4c5b0d96f2cd982dd9ac4c89b,0xc0bc4c2b3a37fda4c4b80d92be9384cd,0x1dcc4c89ea4c0a90e89160d891100bc4,0xd9c1d1edd9cc4cfa4cbb00ed9dc4cd9c,0x91e73a7c95677c9c9d9c1de8fbb0dc4c,0x97a1d99b4cec4c5901ed9ec4c78b4c01,0x4bd9fc4c2b4c5900ed9fc4c891b4c048,0xd9c1d3a790d909]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ (s15_d_6_3 ++ s15_d_6_4))) ++ ((s15_d_6_5 ++ (s15_d_6_6 ++ s15_d_6_7)) ++ (s15_d_6_8 ++ (s15_d_6_9 ++ s15_d_6_10))))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_6_0 s15_l_6_1) (LevelNA_append s15_l_6_2 (LevelNA_append s15_l_6_3 s15_l_6_4))) (LevelNA_append (LevelNA_append s15_l_6_5 (LevelNA_append s15_l_6_6 s15_l_6_7)) (LevelNA_append s15_l_6_8 (LevelNA_append s15_l_6_9 s15_l_6_10))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 2554 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 398 [0x1b45998fd14c,0x24318172892e9c4,0x24663cf9bcaa,0x24664bfa6f40,0x245a9ccca321,0x1b457032f643,0x1a4adb91d34,0x3896f2cbddd8ae,0x39b9a3ff407b92,0x1b45998fd13a,0x2ec8b1f3b941cb2,0x24318172892e9b2,0x24663cf9a0ae,0x3896f2cbddeb44,0x24664bfa5344,0x245a9ccc8725,0x1b457032da47,0x1769a46c3a,0x3f95aecdfadd6,0x3f95aecdfa610,0x62dab5c43d39d80,0x62dac173e066c64,0x24663f256c1c,0x246a429051e4,0x62dab5c43af5760,0x3f95aece94960,0x62dab5c43af5761,0x3f95ae5654ff1,0x3bd18546ab532f,0x3896f2e62bc1b3,0x3896f2d361d21b,0x2a6634bd97359b,0x3896f2cbdde6b2,0x38970a1f1089e2,0x3884dfc5dd3023,0x2a65f46ef26be5,0xaca3d9fa9c8f,0x245aa45067c3,0x2a6634bd972f63,0x38970a1f06ded2,0x2a65f46ee8c0d5,0x1769a43457,0x1b4599a0bc93,0x243181728a3d50b,0x24663d0a8760,0x2466664837a2,0x245ab71a6b83,0x1b458a80bea5,0x1769a41b77,0x635c4dab2f,0x39b9a3ff455117,0x1b459994a6bf,0x2ec8b1f3b98f237,0x24318172897bf37,0x24663cfe718c,0x3896f2d361e00a,0x2466537e480a,0x245aa4507beb,0x1b4577b6cf0d,0x2a6634f5fc3207,0x3896f30442f5ac,0x389761cc10f9ca,0x2a664c1bf2dbcd,0x3896f2cbde489b,0x39b9a3ff407bd9,0x39b9a3ff409c24,0x39b9985f13829b,0x1ee5572524baa5d,0x1b45998fd181,0x1b45998ff1cc,0x1b9d120a508a,0x2a6634bd97438b,0x972b8d6f6cb,0x2ec8b1f3b941cf9,0x2ec8b139b6723bb,0x3896f4bbeb552f,0x24318172892e9f9,0x24318173793bcda,0x243180b8865f0bb,0x3896f2cbde59a6,0x24664bfac1a6,0x245a9cccf587,0x1b45703348a9,0x3896f2cc108e40,0x24664c2cf640,0x3896f2cc108e41,0x245a9cff2a21,0x1b4570657d43,0x3b009e44dccb0f,0x119a1f12eb70f,0x3884dfc5f2d9b5,0x2a65f46f081577,0x24664bfb3640,0x3b009e53dd9e3a,0x1b5e2e5d268125a,0x119a2002f8a3a,0x38970a1f263375,0x2471f014cf55,0x1b5cc37b2277,0x3896f2cbdde6cc,0x3896f2cbdde6f8,0x2a65f46f081705,0x245a9ccd95a9,0x3884dfc5f2db74,0x3884dfc5f2dba0,0x9326a47ca45,0x1b457032d5af,0x3896f2cbddd949,0x3bd18546ab5344,0x53d9dbb7e184f44,0x3a1477bd414f0c,0x3896f2e62bc1c8,0x3896f2d361d230,0x2a6634bd9735b0,0x2ec8b1f4a94e200,0x3896f2cbddda10,0x3896f2cbde0758,0x3896f2cbfb086e,0x38970a1f10aa88,0x3884dfc5dd50c9,0x2a65f46ef28c8b,0x3dc8f9f34647139,0x27bdbbc980d26,0x2679df9d432d,0x53d9dbb7e184f3d,0x3897adbeba9ab9,0x3896f2e62bc1c1,0x3896f2d361d229,0x2a6634bd9735a9,0x2ec8b1f4a94e1f9,0x3896f2cbddd92c,0x3896f2cbddfc76,0x3896f2cbfafd8c,0x3896f2c0b5076b,0x38970a1f109fa6,0x3884dfc5dd45e7,0x2a65f46ef281a9,0x3dc98c0012b24fd,0x27bdbbc980d3d,0x198fe8b5114,0x3896f2cbddd8b9,0x1530a7662fbe17d,0x24663d0a66d9,0x24663cfe5105,0x1b45998fd145,0x24663cf97bf0,0x3896f2cbddfc5c,0x24663cf9b1c8,0x24663cf27183,0x24664bfa645e,0x245a9ccc983f,0x1b457032eb61,0x3896f2cd411486,0x24663e5589a6,0x3bd18546a42581,0x52f75af5a66d71f,0x2679df9d4312,0x1769a4e0d4,0x2679e7179618,0x2679e7179175,0x53d9dbb7e1d24ae,0x3896f2cf71d626,0x389c4fa4624416,0x53d9dbb7e112181,0x53d9dafddeb483d,0x35ef2f6ab32f6,0x35ef2f6ab2b30,0x53d9dbb7e3c9540,0x2469b002d1dc,0x35ef2f6b4ce80,0x53d9dbb7e184f21,0x35ef2ef30d511,0x2466b53de7ee,0x2466b5391278,0x25158fa9367d,0x24663cf97b7d,0x3896f2cbde488e,0x3897e25308aafa,0x10c66bce39f522a,0xaca3d9fa9c86,0x3896f2e62bbb72,0x3884dfd88a0a5a,0x3896f2d361cbda,0x245aa45067ba,0x38853772dd8bda,0x2a6634bd972f5a,0x3896f2cbddd27c,0x3896f2cbddd8a9,0x3896f2cbf12eba,0x3896f2c0ab3899,0x38970a1f06d0d4,0x3884dfc5d37715,0x2a65f46ee8b2d7,0x24663da0423a,0x255ba3358d22,0x255ba3359b0d,0x198ca61963deb,0x1530a766300b6ee,0x3897f9a2638436,0x1530a6ac2ceda7d,0x24663d494354,0x3896f2cc04723a,0x3896f2d379eb12,0x3896f2cbf5f1b4,0x3896f2cbf60442,0x3896f2cbddd8ad,0x3884dfeb540025,0x2a65f494693be7,0x24663d494e36,0x3896f2e6525b42,0x24663d18e75a,0x34144a34525a182,0x24663d0a66d4,0x24663d0a7962,0x3896f2e62bc1b5,0x24663cf24dcd,0x245ab71a5d85,0x1b458a80b0a7,0x3896f40f0ff3d0,0x24663dc95ddc,0x3896f30bc6d644,0x24663d229714,0x389805609e18be,0xf028e635d5d30e,0x9a7980c742c6,0x2a6634bda338be,0x2ec8b1f4aa0e50e,0x3896f2cbe9dbe0,0x3896f2cbe9ee6e,0x3896f2cbddd8a3,0x38970a31bd6a4c,0x3884dfd88a108d,0x2a65f4819f4c4f,0x3896f2d361d2b9,0x3896f40f14c19e,0x24663dc960f8,0x3896f2d361d21e,0x3896f30bcba406,0x24663d229a30,0x3896f2d3886baa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 2535 [0x923d50d3939d2d1e3950d3919039391a,0x893d2fb4d2d2f9f93ba7f92a9244a547,0x93d0b44a0c0a192a5900a50d50d250d8,0x74d164d1423d88d188d3a09115874d0a,0xd39a3d39439396a0c0939b3d39cb790b,0x44330e7984d7963d15e479cb1e344835,0xd3939fb39463d23293b47979d5d18c3d,0xa843b4798d3d393904d3e39c6d5b3947,0x8e5d2fb404d2f9f933cbba19f92f9247,0xdb2d301c29d3d0ac3d1b0a98d222f298,0x1855d0ae5d0b4b2d0ab2d94d2a0a59a8,0x90b55d157d1445d7a17ad5d3a15b0112,0x4d3967d3943939696b39b8d39fb39cb7,0x92335500446655303554442b1e46e68a,0x1e42b9222498c8d4221495b39391e42b,0xa25b8b994fb1842498e8d42517b23939,0x4dfb22791b3941afb3951239392b4221,0x106d227984479fb3929112b411a27981,0xd4d6b292a6b2914dd4dc8d792b792fb1,0x8ad4d0bd8abb4006d2a2b0a0ae8d59aa,0x911d8d09eac915a5dc9513addd7955b2,0xb92982b4454c9a5d0bdc97b40f5da5d0,0x2950d325b4b9fb99295b9b3819262b46,0xd3111e3cb3091e919959999b3ea0010b,0x2261b9b96282162612b91311bd1b3116,0xaf8d2bdbb099398edd1212f8d3311,0x7d31914e65e4fdd4b09998b990b1bdaa,0xe8b99295b399b334bd13bd1966443337,0xd393909d0e3950d3977da93039295b0,0xf92f9227b626f9a96b92433241b35bd5,0xe50db9aa2250d298819df92b909d3f92,0xa19d0ab92a0a3bda919c8d5900a29290,0x1b95bd3a4bd1c9d8d1011001e10839da,0x9396b399b35933959d399490b39d129d,0x9d31914e65e486bd3926d394b9b39b3d,0x7d336d14e36e43379d17bd1966443336,0xe3936d195453389d1846d33443338,0x3932f3939f8d3969d9b3039390398bbb,0x7b6b9233544954332438a7d393999d0e,0x6df92b999d33f9f92f922f927b626f92,0xa0a88c7d03b46d0a1900a088bd24885,0xab997d2a0aedd7bd0a19e8d0a00a0a00,0x9ddd5b015511b91e7d221589bd0a56d0,0xb399491b9bd166d1b92b89d3a1179d1c,0x94b39fdd39b3093939d99b309339abd9,0xab390a00af92f939290390bd7d3965d3,0xb9b3a5d151aa0cf92f9394292b92b439,0xd992e3920d05b29cb391a38b9939396,0x4d19d2d7bbaaa0c839920d82ed39392,0xd2983edaa0c20d20d9999d09d20d20d,0xb2ed99a7dd4dd4da9190d3dd4d5930e5,0x9a1d09f00ed045d9920d086dd4de0f0,0xa1d0bbbd995bda5da5da1da1d023da5d,0xa2a4eb421a83479024101429286da5d,0xa292ed0a298a19f242913a513abbcb0,0xaaa49b0a0a9b0a5904b3b0aa90a4ed9b,0x14bbdc911c915b0c9117a111585ed0a8,0x92b5900d38b99396ed39cb790b5ed1c9,0x19d1993d32219818d3900d340e3900d0,0x6d8a61d8ae5da919a98a29f8a4b193ed,0x7a0ec9766dc957d2878b9d8a8aaa68a5,0xbb9dc9c91608dc929dc970dc964d7ac9,0xd00d3665d26d00d67d00da3d8382e30,0xb7d50d333cb3098d2950d4d9d548c9d0,0xd39d074de9deac903e9d50d1b319f383,0xd29aa1e50d6bd5935d992b59a6d9986,0x87ed0e8a28ac7d195b59039f292950d5,0xa8d0e50d29aa2a5b592a2b0a251c00a,0xa8a0a6d42ff4d3b4ed32aa9da9192a59,0xd0bd31d42f60d7ed060d9ed09bd055da,0xd59d4d59d4dd4ddbd60d3b5ed1bb0e60,0xdbd11d3b18d3aad7d11d2ad9a4d11d8e,0xf7d09f2d9900d09b9624e7d73d5b92b4,0x1c91209f7a17a15b0651c55115ea11c9,0x9fa5d09a5deac9c9573dc9eaea51b9ed,0xf0d3bcbd3149df0d0bd9e4df0d49f095,0xb36ed3abd59d33309b8d59b3d3379dbd,0x2a9b919951c1919019192247a38ba6d1,0x4b1c51c6a0caed88d1969f22a94b9f8f,0xc51c388161c3061c388d51c333cb3e91,0x51c0e51c0d51c37952f0089f1979f1e0,0xb161c19300061c190579f590ad05030f,0x111e94b1152fced59361c190261c81b2,0x49f61c4979cb3e3e61c1d61c1ebd175d,0xfe9491b330e7928d79e91799b4972f49,0xd11e01f61c4b1992b47903797999f182,0x92f100100010172f4b1992b4eed001de,0x880cd3e083d28d83d75d1a9939fbd001,0xcd1117791a1a11911cd12b4010083d,0xbded33ebdba2f9000730fed1a9f11ad,0x1038d189494b12b17a4b98881b1ad01b,0x2f2ad61c59a90a000581c0481c12b48d,0xe099f3a1091100190a2f01b1ba9f0008,0xedd9d999394cd1a83dcb79b2f01e6d11,0x1909505b42985b45b480b0b2bfed00be,0x52fc9f289f20fd00b9f19193e0190019,0x950d9f19e81c506d81c5106c81c00fd3,0x1955000554442b1e409095d81c500440,0x8192e9f19f9719198190909550044e9f,0xa0cb9da0cda0c9b19719191c53ba1919,0xd0e89191c50bcb89a92892dad9f4b9d,0x9042dea0cb6d32988590db494940e2d4,0x9f59391cfb4b1492959eb494291c2295,0x14949e2de2d49449291c20e2d694949f,0xa112b411a3fb179291c494988591c695,0x82959829593bfb11c2f1b32e791a83d1,0x5eb49859d2f90d4b790c2fe93b0a691c,0x2d7a1f9f5b042d1542dc1d51e9791c79,0x2e2f222691e23a42dd2fc1d3a79042d4,0xb0b290e19e2f191fd190b29190b02f2f,0x9fb19b2b41b0c9c92fd292e02a2fd194,0x1c3fd184fd02ad53fd83d001e3d12e07,0x6a1c3f51c85fd333cb30914b10b4fdc8,0xaf051503621194b5fd2902903887a1c3,0x881b23f027b85cd22d6909ba1c12ad10,0xd02983f029023f62929629888888fd69,0x3ade81c590ad02958b6a1c191905297f,0x290362f7a1cdad9fda19fd30e19e3d00,0x246cd59095983d35913f05019ab6fd0,0x97192af0e198193002819300202e6335,0x89897cd6ca892122293f197197cd81e1,0x590b3f2093d9d9893f6330ed9333a3f2,0x2191966293af19614419009329b3f609,0x68cd290193af5b42b4367a4643c3f196,0xbc3fea1ea1a94a96b927b62a91b2b4b9,0x919a90e1900b292e3f144193999b3390,0xf291c390068d41be3f19b5d45b48bfd1,0xbdb49394cfd008804f005af023f00f3,0xaf0b29191904f1efb0bbb01921b2b429,0xf1981d19ded19f90292a92919824f196,0x940ea942a94b98efd1934f0b29191914,0xaf29dada89a9da391c398917af24a0ca,0x24f291e0bfdf9fa0dea11e0800fda1b6,0xafd9eed72d395d1c595999499cd01b1b,0x91b2b40b9cd591b1bdfd29cfdd959594,0xa0c194b7985b92967d1c1b2b45b41962,0x196629610f1961441935b4488af1919d,0x1c9af34946d1c49af5b44320f1962193,0xc3baf3ed1c3aaf8cd2e3cb3091994495,0xeaf42933292e1c1999397b9b38caf2b0,0x6e1c45e1c31928b19f903bbaf191b2b4,0x7a18af120caf19aa0a3b0a874f7a4598,0xf88878d593993954f3984f59daf020f,0x880bf0b9952b488a4fba1c4094f010f4,0x450f22d243f26ad48ab94f5ad0048888,0x44ad4888889ad692bf0002c02888ad14,0x8ab8ad70fa4f]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 398 [0x2466ed9bb6b6,0xf032070295592e,0x9a7980cc184e,0x1b459994a6b6,0x1e179a583474e,0x3896f2d361d224,0x24663cfe5100,0x3896f2d361d20a,0x24663cfe638e,0x3896f2d361d213,0x24663cf24dc3,0x2466537e3a0c,0x245aa4506ded,0x1b4577b6c10f,0x3896f30442d520,0x3896f30442e7ae,0x3896f3043ba769,0x2a664c1bf2cdcf,0x1b45998fd140,0x1b45998fe3ce,0x1b459988a389,0x972b8d6e8cd,0x1e179a57e71d8,0x1e179a5774421,0x1e179acfb3d8d,0x3896f2cbddd95d,0x24663cf97c21,0x3896f2cc8e37de,0x24663da2acfe,0x24318172892e9b8,0x2431817288bbc01,0x3896f2c0b4ffa5,0x3884dfc5dd3e21,0x2a65f46ef279e3,0x24664bfa5cc2,0x24663cf97c2a,0x460957738dcf38,0x1520667d46351738,0x24663cf9aa02,0x24663cf269bd,0x24664bfa5c98,0x3896f2cbddf499,0x245a9ccc9079,0x1b457032e39b,0x3884dfc5dd15b5,0x39b08ed2a6e146,0x24663d0f4281,0x24664c17355c,0x3896f2cbfacd5d,0x245a9ce9693d,0x1b45704fbc5f,0x246640d14a16,0x3896f2c0b4e217,0x245a91a37df7,0x1b456509d119,0xb52697eb16,0x2471efff0e71,0x1b5cc3656193,0x24663cf97bf9,0x2a65f46ef25621,0x3884dfc74070b1,0x245a9ccd5907,0x3884e0c185451d,0x245b6f3bbcbd,0x6580812a8429d3d,0x9326a320961,0x1b457032c7b1,0x1199938d31,0x24663e16b1ba,0x251580ad46ca,0x25e1fa49e572,0x3897adafb9d56d,0x3897adafb9e1e2,0xaca452308d1c,0x251580a87908,0x17da5fa1a8,0x3897adafb9e1dd,0x2466b52f6c07,0x2466b52f73c5,0x1c00540ed0d3,0x245a9df0d879,0x1b4571572b9b,0x1769a49f88,0x1769a4b86c,0x1769a3fd06,0x176346e449,0x118baffe3b,0xf029a119a5d460,0x25e1fa49ed30,0x3897adafb9d567,0x2b8882af0159cb,0x3897adafbeaafa,0x9a79f8fd3670,0x185de52ec8,0x2466b52f6f14,0x3897adafbeaaef,0x2466b52f6757,0x1c00541399eb,0x246738b4f920,0x246738b4f47d,0x1ccccdb03893,0x25e1fa4a88a8,0x185de5ca40,0x185de52bb0,0x185de5270d,0x176229ae97,0x18d47e331f3,0x251580a87779,0x251580a1420f,0x1c0054079531,0x176229aed5,0x12bc0aa350219,0x118a92c897,0x28e0615cb66e2,0x3897e24407ec02,0x10c6fddb0660c32,0xaca3d9fa9c92,0x245aa45067c6,0x2a6634bd972f66,0x243180b8865dc96,0x3896f2cbf14162,0x38970a1f06e37c,0x2a65f46ee8c57f,0x27bdbbc980d22,0x2466d70af4f5,0x10c6fddb0660c3d,0xaca3d9fa9c9d,0x3a146c1d142f41,0x245aa45067d1,0x2a6634bd972f71,0x243180b8865dca1,0x3896f2cbf1527c,0x38970a1f06f496,0x2a65f46ee8d699,0x10c67ac5bc96bb2,0x10c6fde4a6ddf2c,0xaca474026f8c,0x2466d71be036,0x24663e5a5f2a,0x39f92c975331ea,0x254a14fb5d5a,0x254a5c5c497a,0x3897e24407ebfd,0x3897e24407f85e,0x3897e24400b819,0x2bda41405c6447,0x10c6fddb076f77e,0x10c6fd21045086a,0x10c6fddb06ae1aa,0xaca9b196581a,0x10c6fd2489e01aa,0x3896f34062a08a,0x10c6fddb0660c2d,0x10c6fddb05ed849,0x10c6fddbf66cb24,0x10c6fd21038ff05,0xad994036ae2c,0xaca3da0b87de,0xac9839d998ca,0xaca3d9ff720a,0x6f0405fe6a,0xac987232920a,0x10d896e1701fb42,0x10c66bd5824204a,0x1b45e4b78f8a,0xaca3d9fa9c8d,0xaca3d9faa8ee,0xaca3d9f368a9,0x10c66bce39f5224,0xaca3e8fb5b84,0xac9839cd8f65,0x1b457032c193,0xaca9b90be076,0xaca9b90bd8b0,0x10c6fddb08a5240,0x24663d446dc0,0x10c6fddb0660c20,0xaca9b9157c00,0xaca9b1918291,0xaca3d9fa9c82,0xaca3d9faac06,0x6f0b7b86c6,0xaca3d9faa440,0x6f0b7b7f00,0xaca3da1ee2a0,0xad5ed451b184,0xaca3da458ee0,0x118addba40,0xaca4830a626c,0x6f0b7b7be8,0x6f0b7b7745,0xaca3d9fa9c80,0x6f0b852250,0xaca3d9fa9c81,0x6f040128e1,0x118a92c80f,0x255b9bc00f8a,0x24663da04236,0x3a1477bd413c4d,0x255b9bcc255e,0x1762d074c6,0x245cc8f9bc82,0x198beeac62dea,0x3a146c1d142f31,0x255b9bbb3a0d,0x255baabbf904,0x255ba3358d17,0x255ba33594d5,0x1530a76630cccbe,0x1530a766300b6ea,0xda139096b87a,0x1530a6afb33d6ea,0x3896f38b8a5eea,0x1530a7662fbe16d,0x1530a7671fca064,0x1530a6ac2ced445,0x24663e7764fc,0x24663d494350,0x245a9cf30e16,0x245aa46886ee,0x2a6634bdaf4e8e,0x243180b887dfbbe,0x3896f2cbf5fe0a,0x38970a448753ac,0x2a65f4946935af,0x24663e776fde,0x3896f347f78556,0x24663d494e32,0x245ab740f71e,0x24663d18e756,0x17624919e6,0x34144a34525a17e,0x245ad5425c46,0x1b4599a0bc86,0x1747b86d7492e,0x24663d0a66c9,0x3896f2e62bbb6a,0x24663d0a732a,0x24663cf24795,0x24666648236c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 3928 [0xb6b09405f008890f00aad053f021bf04,0xaf9a691b7ad49eb09160f44faf069496,0xf00e2d990bf3988888cad693b880f5a1,0x969bb00e2d8835f000ccd07fd00e2d2b,0x28d12c407200e2d07bf69b12c0069206,0x5f01b5b3b90f04f78fd7e2f9ad0b9951,0x92fb4ff900d0f0265f079fd202088884,0x22c488885b45f0695b3bbcd14f6930d7,0x88d888e22c4d22c3b9bcb5f1c4e2d28b,0x22c00b6bf8963f894b591c39891232c2,0x7f1c0a832c0b08632c0202088bb4b0,0x5dbf0ab4bb0f025f073f502c691c10d,0xb4bc0f000a0f1e0e4f791c098f1c122e,0xf09fbd9f1c398b32ce2de2d9949ebf0a,0x195682bab4b55f005fcfdd96cdd969f4,0x9383dd32c28921214f196e3d0004f19,0xb2935f2e1901934b791a990b2919cfd3,0xa19d2d02933b0c2919f32c19f9de32c0,0x9142c193b0c042c0b295bf1919d6d2bb,0x989a920db6d8938db6d994b0c4b0c8b9,0x2d42d09a1d23d1e0242c0bb6d0be32c2,0x9b12c1e198b2919042d80bf32c290004,0x2c292ca99ea0cea0c19f9d8342c0b291,0xd542c3a442c29005b000bb6d542cca34,0x5f3642c30001e379cb31a1a02b433042,0xbf3030001e3cb3504943fb9944943007,0xcc902a94975f7b2fbf5191a300942c3f,0xab42c4b19819e12c0e192a1919359a42,0x1191190191911e4b798b2962b480b292,0x981921971919052cdb1988d42c19c42c,0x8ff8f4b980cf19ecd80e1945f1931971,0x193be32c7cd01d8a0bcb89128aa901df,0xa59019a90b2919752c2a1e19881becd2,0x15c0f751f8f71582b95f0b2919b0f192,0x3bf32c24f72fd3a09c9b42c7a1073cf7,0x993959d0d8c52c4bcb791b1b1b0cf019,0xb1b85f31955fdfd93fd0d2a09c42c32a,0x92a92e28e52cd0f19e3d1966c9c900b1,0x2988dbecd26ca042ccaf1d191c48d89a,0xbf1961d192cd1993d029193319198196,0x8562c70abf7e6d02197681bc5f0b2969,0xbdb0cf063a142cefd3a70dc964d0c907,0x6922cffdfaf6d00da3dd9593593e32b0,0xc0aa9862ccada2a928ada1b0bdb85f3,0x89189887bab95f2928990d71d8958d4a,0x89c9c1d21d88d17a89189cbf8989188d,0xb998d62cb6d99491b6bab1cf021b242c,0xb652c32a3f02d00d40d481c6a0c6a0c8,0x2c191e30832c30f8e30bed1969f0b6ba,0xc1b00c90c92e033f62c0862c630c3375,0x31e5935b4b9b2cf029d2f8b60d74df62,0xb4b9ba5f329dbfd9d9a2f11d35d59359,0x119192e0190791a00b2962b46292904,0x57e0ebfd909b2f6a0cd9172c098172c0,0xd09188d0050372c01562c11e01095011,0x2d5b0c15b0472c088dab3cf22e088dc1,0x93af0de4d472cd9372c098572c42d094,0x33094cd99b3d3cb792b3babb5f309cdd,0x9d62c3c52c29590bb32c595d1c59d3f3,0xc84f2e3c9fced830caed4e31a33572c5,0x2b2be62c830c33d52ca42c293830cc32,0x2dd6923002613001dd0201e61e329024,0x20a72c27cf280d8206921dd21020b022,0xb72c3002613001dd0206661e32902269,0xfe98cf3e9e92b2ddc72c2332d17cf159,0xcf22dd63e93e98082c1e3f72c3e9e99c,0xbcf2028382c202c30c222033282c2208,0x782c69c30c022e09cf69c30c00cb2dd,0x76b082c7b0c68ccf0b0200888882c22e,0xc63e7982c7382c77092c6c9f82c7e82c,0x192c6ca2228989acf891e2292c777192,0x3d9ccfd9bcf3d9d93337b0c392c89289,0x9100c95b00c91c910005d93d98292c63,0x9595909395984e3cb79492c0112b290c,0x3e42fb21dd02044492c6b399b329ab3,0x222dcf22b0d25e6692c391e044dcf24e,0x42b44433792c76a19222963336a3196a,0xcf1daa9223b4ca1a9da39a913e244424,0x2b291e0c91000c91b00c916e0992c39e,0x900d692c390e59ce3fcf1b00ecf1792c,0x49434282cfcfd95959992c9b33293595,0x2b90203310bb98b9229022262cb1b92c,0xbcf496bcb17a4482c82980df00212021,0xb699a6969cb16942dd2690df999b339,0x96909f92c169e92c699a6946989a782c,0x269241d02021690b699a1df69490a2c3,0x2c0b1e03a2c12a2c24e0f92c691b93e0,0xc2230d69222a2c787692dcf2f973e24a,0x9cb11df894a82cbb0c246a2c697875a2,0x82c89a72c89f2fd5f27b48a2c897a2c8,0x2c0e895a2c289d1d3989893a2c18989b,0x39d9ccfd98d96999ba2c69bb69bb0caa,0xe6d98d9aa2c692094a2cd96969692c69,0x2291e36a196a196a22a2c722dcf726a1,0x29ca10b99daa91a915e24b92b923776a,0x90df99692cd939593e3cbcb32df11da2,0x29022262d9d9592df3291e5900d4a2cd,0x26921dd02021da2c0021202122203318,0x1b2c0b1e00b2c1fa2c24e0ea2c691000,0x19222963336a3196a222fa2c226a25e6,0xaa922292ca1a9dadaa91de2332b2c76a,0x1e07a1000c91b007a16e04b2cca3dd1d,0xbda2c0e59ce35b2c1b003dd12b2c2b29,0x975b2cd959594b2c00d33293595900d2,0xc970d3ac97c9792cc9c972ec93dfc97c,0xc91eac97ac914dfc989c9893ac97c906,0xd49cae5fc989c902c921d21dc98989,0xf00d392c02d00dab8b9900d9900d9949,0xb000c9c97e5e5f00d02d00d3200d6b2d,0x95b004dfc93df2b295000095b000095,0xd9d90bd94bd94bd9d9099b2cd9cb0cd9,0xe79cb2e79d9d9e5f3a30d9fcfd9492c,0xb491b332b7959eb49ba2c4949eb1b4e3,0x1f5f11133379cb335df14949b2cd959e,0x9127a7909fb2415df131db2c1313cb2c,0xb016df10c2c106f1eb2c7a111c72c7ae,0x16dd1185dd69112dd12141d11f5f6915,0xb2c3b06f2316f17a3f0f8c2cc6d8801f,0x79cb33e914b17dd12feb093b0c2cb2dd,0xdf12e01131cc2c131311f1ac2c111333,0xd2c1fc2c175d111e94b179098df0017,0x12d2c111011011ac2c6910911131d2c1,0xb0b7df3001032d2c009b11f821f19df1,0x17d2c11315b8df83d092b2bcc2c581c2,0x33fd4fd29097909388889d2c91d38d2c,0xe9edf1e9ddfe90e2c49fd2ce91cdfe91,0x2c0ee985e2c7991d91de90933e983e2c,0x19e2c100026f0100013b9d2c159a917e,0x1dd011e013bad2c18290a94ae2c00,0x2c80d211de2c2120e2c19ce2c001fdf1,0xd0126f010022ad05cdcb4b2b7d2c01ee,0xdf1294f2c00881f2c080d5b000f2c01d,0x7591cd296f2c0015f2c10026f01004bb,0x24d61b5b0b2b5e2c7df5032d111f2c11,0x2c30b6b0bae2c38df35985d2126e2c12,0x91adf49516918217a133304a7f2c19d,0xc699f2c08f2c6980d6916917f2c22e69,0x367983ddd2c5b0337f2cbdf369698af2,0xce1dcaca132d3a9f2ccb790933058f2c,0xe91e1338be911e93309111096302abf2,0xc1ff2c1ef2c14a36f131f1114ae91cdf,0xa17a133118cf7a1130e2c4b1131b3003,0x1113b3be91e91118303c11203c1103c7,0xd2c1a03c11903c1803c1703c1691846f,0xc691eb31f169699cf6903fb03c6918b7,0x3513c6988213c1113c69013c16988d03,0x13c1156f1613c3131f11e913edfe9131,0xeb2c391de03c333e2c91d191d146f388,0xb13c4e2ce98d2c75d91da13c91d75d49,0x888885b613cbb7b3b2b36fe93f72ce93,0x1013c1e13a082c1a091311323c4b1091,0x6f093e9093623c1523c1423c33ad13c,0x423c335b4b8b3b2bef2c5e2cfc2c050c,0x13caf13c11caacf6e2c1117a11b3881b,0x9e90d2c3d23c7ae9c23c1b23c11b723c,0xd0c2c88f23ce9e23ce97b3b313cff2ce,0x93186b0b1b523c32aab3b303ce92a90,0xb233c1923c13223c1e9e91113433c113,0x3b2b003c3337e2c1d2c496df331a0931,0x44b166f204907d0b6bb23c3623c32bab,0x9494988833c0b4b14b129733c4907d49,0xb0949b33c6b09094946b0966f256b3b6,0xb1790966f496b09876f69580d6b09496,0x1a1a83d1a19b492b733c2b4cb331a31f,0x909497988e33c1b37983d797983d0e79,0x2a292ae1d90d29f33ce9e1d933c792b7,0xa790e1de9e1da90a2ae1d8dd5902ae1d,0x941f0953a090950e7b2ae1d143c90d2,0x4b13a09143cc1d3a790043ce9097a17a,0x4b13131343c131311f1243c111333e91,0x14b1643c4b18443c0e4b149499b6b091,0x149886fe914b119dd1494a6b14a5fd6b,0x131e43c49d43c1c43ce9b43c196f0b4b,0x4b1153c49851f2e4b1799b4949e9114b,0xe99dd1bb6909243c1690af6914b1253c,0x853c1e6f6949d6f14988a6f091c5d4b1,0xb111499dd11131b53c49a53c09953ce9,0x951fe933fdd53c1e911c53c1e98be9f,0xf53c7991d91d8be98be949e53c091a6f,0x919b49ab86f4949cb1e3163c098be98,0x1c3663c316d7988363c1b379263c7979,0x3c493b053c493b443c49763c311f33f5,0x3e63ce9d63ce988a63c49963c30ee986,0x11f63c1b37979263c1e91d6f10e4b133,0xbc53c33050c4b153c050c3b543c5e3fb,0xa1c7e1b338888073c050ccb1e3963c31,0x73cdb9b1e49a63c49063c14949ca1ca7,0x79e9e90914949e913e94949773c183b0,0xf6fe97b463c2ee9c43ce9643ce96fd79,0x1bda73c80ee9973c90de98e9873ce92b,0xe9e9f63c2a90de95b253c2a8e9343c2a,0x909309c73c2a27fe9673c90d07f2a79,0x91e909109a53c09110917909109496b,0x3f7a1109109e73c109109d73ce91373c,0xc3a798be97b563c7a17ad43c13a4be91,0xe43c1b3e36e79f73c3a27fe9773c1473,0x2b873c491b3379792bd53c49b53c4949,0x240950bdd2083c55b0500b0226920b8,0xc09283c35026153050541d5201e61e30,0x3301229b2047f271f20061f21fb01083,0x3883c02266783c13683c322261f23e63,0xd03a83c30026983c303061f02663003,0x5713a09c83c5300920d3b83c03683c32,0xcc986c90b0b783cc9171f8e83cc9d83c,0x2a04b19093c60883c08a2a0003ac9093,0x91689211222fa71716771e1193c71617,0x57f822269251697b24a57f495940d218,0x6357f662698593c2493c2393c80d2169,0x3c2ac93a493c091a305393c667959590,0x466a98b91a9a9b929a9296513a602a69,0x3c121631441893c10ea9793ca9a979db,0x7a1161e161631b93c6213a93c166699,0xb9b91a911867f11d93c1c93c7a101331,0x1a3c6b111690910a3c11012993c12111,0xc0a93c296a3c9939a93984a3c1177f18,0x543c6a2f9793cf97a3c10c0c1334bc93,0xb994b1bb93c643ca90aa90a23b4bd93c,0x92929a9b91a94014b81f3599939893c8,0x4a5b4ba3c10ea9aa3ca9a90b99487f1a,0xfa3c114aea3c1010da3c2e14411ca3c1,0xb10da3c1ca3c11211a91187f111b3c18,0x6f111e01486b3c115b3c183b3c12b3c6,0x6f01a7f11a1f00191f10100010001fb6,0xd8db3c157f17d0023f8bb3c13b7f2c12,0x4b45c3c17dc1f03c3c188b7f10fb3c17,0xa3c010021129029290a914a3b3c4b149,0x9c3c07d8c3c99a9397c3c0016c3c1000,0x88ac3c00fb3c097f2e007dea3c292900,0x4aec3c00dc3c019b2fb04a2bbb00007d,0x149592b1212980d3c1a9401007d0fc3c,0x4d3c13d3c12d3c02bac3c1b7f11171f7,0x9e2cdedaa3cf90205d3c07b1f24a1920,0xc04a3b2b8b1b5b3c96f4aef2c81d6a19,0x9b43c833c11daa91e12114a98882b2d3,0xcd3c029bd3c12b6d3c101bcc3c1147f8,0x3c000b3cc43c933cff2c59a90a002008,0xed3c01b2b3d3c00c1f06b]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 398 [0x245ab71a574d,0x1b458a80aa6f,0x24663d229710,0x9a7980c742c2,0x39b9985f1f77ca,0x2a6634bda338ba,0x243180b8871e5ea,0x3896f2cbe9e836,0x38970a31bd6414,0x2a65f4819f4617,0x245adcb57220,0x3a2faba2ed3f2a,0xf031fb626f7fea,0x9a6de0a63f0a,0x6354d35cc2,0x972b8e2ebfa,0x2ec8b139b7318ea,0x245a9cd877b5,0x245a9cd88416,0x245a9ccc6e4b,0x3884dfd88a0a54,0x247202abfff4,0x9327cdef957,0x3896f30bcba402,0x24663d229a2c,0xf032070295592a,0x9a7980cc184a,0x245ad5364672,0x25212fdb12ea,0x1b459994a6b2,0x1747b86cb335a,0x24663cfe50f5,0x3896f2d361cbd2,0x24663cfe5d56,0x24663cf2478b,0x2466537e33d4,0x245aa45067b5,0x1b4577b6bad7,0x245bd0fb6a9a,0x245adcba3fe2,0x176252ccbc,0x245aa4770786,0x256d2284c1ba,0x9a7f5862fe5a,0x6354d8324a,0x613c7a012,0x1e1799dff4dda,0x245aa45067c1,0x17622e8385,0x245aa45067b2,0x17622e8fe6,0x245aa45067bb,0x1762227a1b,0x245aa45067b4,0x1778ae6664,0x5f1e9b437,0x3896f30442e176,0x2a664c1bf2c797,0x245ad550dcde,0x972f13be53a,0x245ad53170f5,0x38853772dd8bd2,0x245ad5317d56,0x245ad52a3d11,0x245a9ccc6ea4,0x24c99cff8174,0x98a17327ad7,0x24663d772b32,0x39b9a3ff407b8d,0x39b9a3ff4087ee,0x39b9a3ff3947a9,0x1c23619828c2,0x121954a4c4,0x2a6634bd972f61,0x1b45998fd135,0x2a6634bd972f52,0x1b45998fdd96,0x1b4599889d51,0x1b9d120a3c54,0x972b8d6e295,0x24663cf97cd8,0x24663e3d5dfa,0x2899316ed6e2,0x2ec8b1f3b941cad,0x2ec8b1f3b8ce8c9,0x24663da2acfa,0x24318172892e9ad,0x2431817288bb5c9,0x245a9d7cd3ba,0x1762d2df8a,0x245c8cd9f102,0x243180b8865dc91,0x1747b86c65ddd,0x1747b86bf29f9,0x1747b95c71cd4,0x3896f2cbddd2aa,0x3896f2cbf1399c,0x38970a1f06dbb6,0x2a65f46ee8bdb9,0x3896f2cbdde3b0,0x24663cf9991c,0x3896f2cbdde3c4,0x24663cf97ba6,0x245a9ccc7f95,0x1b457032d2e4,0x3896f2cbdde37c,0x24663cf998e8,0x24663cf258a3,0x3896f2cbdde37e,0x24664bfa4b7e,0x245a9ccc7f5f,0x1b457032d281,0x38970a1f06c464,0x3884dfc5d36aa5,0x39b08ed2a6db0e,0x251b5fb9aa58,0x38992f44a131ee,0x24663d059771,0x3896f2cbf1224c,0x24664c0d8a4c,0x3896f2cbf1224d,0x245a9cdfbe2d,0x1b457046114f,0x3896f2c0ab3706,0x246640c79f06,0x245a9199d2e7,0x1b4565002609,0x3896f2cc7ae1ba,0x24663cf9e068,0x25f3810e97a2,0x119a1f12eb702,0x2a65f46ee8a983,0x38970b13349f34,0x24664c9749b8,0x38970b56d86424,0x246787a126c4,0x25f3900f56a4,0x1b5e2e5d267fe24,0x119a2002f7604,0x2471eff56361,0x1b5cc35bb683,0x245a9d6e5321,0x245a9ccc6ec6,0x245b6f3bb685,0x245a9ccc6ea2,0x9326a285e51,0x1b457032c179,0x3a1477bd413c51,0x27b8aa3b78f5fdf,0x3a1477bd5227c0,0x1769a5333a,0x255ba33597ea,0x3a1477bd5227ad,0x255ba3358871,0x198ca61a7169f,0xf1a66b272d3b40,0x3a1477bd413c47,0x3a1477bd4611da,0x9b6ee7035780,0x255ba3359024,0x3a1477bd4611cf,0x255ba3358867,0x1b4599904112,0x24664ca83514,0x245a9d7a68f5,0x1b4570e0bc17,0x118aadce36,0x1769a46c3e,0x1769a3fce8,0x176a546e34,0x1762d074c5,0x118b398eb7,0x24663e5f3958,0x24663e5f34b5,0x1b479c600fa3,0x198ca61b0c654,0x198ca61b0c1b1,0x1769a64fbc,0x255ba33f39a8,0x255b9bbb4039,0x255ba338043e,0x255b9bb40acf,0x198ca618efc11,0x198ca7096e72b,0x1530a7662fbfa3a,0x1530a766300c66e,0x3896f38b8a6e6e,0x1530a7662fbe171,0x1530a767214bf9c,0x1530a6ac2e6f37d,0x1530a76630ccce0,0x1530a76630ce596,0xda13980c4a2a,0x1530cdbd75a9bd6,0x1530a76630e98e6,0x87adc0d1c70f6,0x1530a7663203262,0x24663d74cff2,0x174f0660ab4f6,0x1530a770c0bb22e,0x2466e6094c2e,0xda13980c40da,0x1530a76630ccccd,0xda13980c3161,0xda139826c7bc,0x1530a76630cccbd,0xda1390a2ce4d,0x24663d0a6725,0x3896f38b8a66a8,0x2561735227d0,0x1530a7662fbe167,0x1530a767208a9c8,0x1530a6ac2dadda9,0x1530a766300b6fa,0x1530a766300cfc2,0x1530a77138fa3d8,0x9af437a27830,0x1530a7663030be2,0x466590413c090,0x1530a7663202a9c,0x1530a7663772e2c,0x24663d74c82c,0x174f0660aad30,0x1530a770c0baa68,0x2466e6094468,0xda1439a1abf8,0x180b3976f8,0xda13980c3914,0x1530a766300b6ef,0xda13980c3157,0x1530a766300b6e8,0xda13981ab1e8,0xda139096b879,0x24663cfe5151,0x39b9a3ff4178e4,0x3896f2cd67c0c0,0x24664d8428c0,0x245a9e565ca1,0x1530a7663203bb6,0x1530a7664776038]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 4145 [0x1d7f10001d43c41f111e01110002020,0xe2ceedba3c3907d0e3c5907d9949fd3c,0x3b4d3c00bab0b7b3cd9ebd91b3c5959a,0x3e3c6212e3c6661e3c12163144181b0b,0xe3c1314e3c1111e379cb33db19944131,0xb993980d515e3c51f19317e3c1313385,0x53c27b62516f517a3305b2e3c8e3c998,0x99b3eb09bb02b3e3c253caa0aaa0a231,0x2198be3c2211ae3c2212122112160939,0xa113112b1131b31217a11380d211de3c,0x80f3c11fe3c1ee3c7a17a1de3c1282c7,0xf3c132f3c1e37a1a3c18e3de2c115dd1,0x3c99c6df0f9999c6d3384f3c0c0c1333,0x3c80d8f3c00bc6df8dae3c37f3c80d6f,0x3df3c0bc6d88af3c02a3c80d09c93c9f,0x3c3a11382c7a11c91b9b911b91512113,0x2104c6528ff3c11ef3c2af3c7a17a13f,0xc22b277f33fe3cd93c203c226dd62602,0x7a2e131504c5161618f7f22bef3c2bf3,0x20804c0808f1204c12cf3c7a17a1482c,0x4cb2d038f0df3c04a3c4f3c67f01928f,0x2deddbe3c19303cabb2d01faaaab2db0,0x4cb2d1b2bff3c2b2db4d5f3c2a0f3cb,0xce3c39912f7dd383d04c3b6980d380dc,0xc04c12f1b2b004c212f4b81fbcf69fdd,0x14c116918e04c152101e14415121694,0x5d4b11db11441516914b16b094214c18,0x4c1614c1514c16918314c113b695a11c,0x14c1000910000a3c0100021112e01171,0xc0552ad0e04ca6f0946f003d914c0018,0xd14c9944deb095088a14c580d0950314,0x8024c0005b0f14c00009f04c00e14c09,0x69324c5000b05690b06969bb0db00098,0x3c1716b092b1210524c2b45155b0424c,0x5824c1724c1624c5324c14ba14c1e108,0x3c30d792fb0d1b5548f20924c5726952,0x3b624c56933d4b1b1b514c91fe6f6970,0x11bdd89853c76f11891121f24c141888,0xdaa0a4e0134c13bb24c15424c14bc14c,0x724c50b4d614c00114c953c8dd803c10,0xc0915b00110950525255525234c02b3b,0x9334c0e09996b5b01d24c1501001a53,0x509914ca1f094bd9214cd9fbd72deb09,0x11a03c4b199ee2c141d110981b4b824c,0x534c1434cd03c6915b0111682c1e3c12,0xc282934c69e1f269243f1269228cdd11,0xc1b03c691fe2c11169d34c2c34c28a34,0xc1244c169144c3cd20b028f34c691e34,0x111b5d111844c111744c6988444c2344,0x188b44c1101a44c6915b01e1f1944c12,0x54c053fe34cc03c01103d8f44c11e44c,0x69654c0088354c080d5b00254c010021,0x854c0754c6980d091b44c24e691691bb,0x1d03c6910f2c1c5d15dd169698954c69,0x87b4bc44c16969782c691aff34c695dd,0x34cf0f264c6988f54c1e54c69d54c169,0xa34cf0f02d2c464c80d364c80d0944d4,0xfb3cd44c564c80d5b007fd80d80d095b,0xb0690b016949c64c080d0988888664c0,0x55100b0f64c69e64c5b00d64c010b020,0x2c1013c9f2c111f2c1e180d091068f22,0xca2d1674cb9115888274c19b664c1188,0x4cb7f1493ca2deb7cf3ad5bb34c11774,0xa74c18874c41d15b764ca2d3b854c135,0x9fd26dd69269202e74c2552d74ca2d88,0x284c2588f48f6985beb864c69b1f2692,0x6933d2f2c9dfb0d534c6dd6920484c28,0x9964c33de54c6933d454cc7fe44c113c,0x8a84c12b92198f69888ab6b174c41d26,0x1a82c344c1c34c11ea1e180d0910b8f2,0xc18f84c1ea186b584c19b4b954c1158f,0x72c63f213caf2c13f2c11394c0b18194,0x5b3ba74c141d12bb64c52d593c52dfba,0x8f0b008894c002000794c0694c52d8cb,0x4c0c1f0f44c00073f544c313c021faac,0xd94c00c94c05bbbabb74c0c64cb4d006,0xf413cbf2cb4daacdd01f80a4c08e94c0,0x274c41d05ba54cb4d693cb4d7bd34c01,0x3b693b6980d3b692a4cb4d6b3b6b2b8b,0x7dd4f2c5d2c72d734c7dd093a4c6980d,0xf41d09654c5c3c054cccf696cd744c69,0x91fc53c6a6e3d505b3b6b3b98f698b78,0x11e01112e011914ca1f359383d59814c,0x907a4c33f6a4c292905a4c001f1f1001,0x1033f0888a4c00fb3c0c93c00033f032,0xc11ba4c08a4c3a1b7f1171c912912915,0x93c56f195f2c66a600657b1f66658ca4,0x12127a118881bba4c09a4c32bc7ff1fd,0x606082b4c1ea4c10aa4cca89121a9,0x290050005b4c2902f01fa4c11e010035,0x3f6b4c00b2bca4c00c1f067f00813c29,0x5c3c5a4c81fd9d93596f2c35937b4c33,0x5501e53c0918290a940b80b2bda4c00b,0xd1a14c7599b4c095018b4c150041d510,0xd8c2c85d2063c224d8b4cb14cf53c532,0xcd14c6f3c8c3c09a83c91de9e96d2cdc,0x983fdcd2bd88888ab4c91d6a4c11f364,0xcdb8e3cdcd0c4ce99c3c6a3c090e91de,0xc0991d097a4ce9e928da13c09464ce14,0xb4c35b07c4c09884c4ce93c4cdcd81c4,0x39c4c298c4c32d1a1a32d993907664ca,0x8a4c32d764c024caf3cac3c7b83c732d,0x3024d07864c31c4c308cc4c32d8ac4c0,0xf3cbc3c19d6d2c4c24dbb4cba20d04d0,0x98fc4c24d2bac4c09a4c24d964c124cb,0xd8985da938d3c4c85dcb4c990ec6d8b9,0x31e02981d4c85d1bbc4c0aa4c85d8920,0x64c0df3c00e1d4c4ce1ddb4c59a9d3d0,0x9a1d45d05b0030300e1d0b1bcc4c00c,0x2b40090b1bdc4c0005b007c4c09fb4c,0x9cb3329049430013130003379cb31a1a,0x63cb32929629300131300d64c0103337,0x211e64c293d4c1a300131300d64c0103,0x30503541d51055379cb330049414b17b,0x33631117b20c0c1324c3c0c1a3501315,0x3c17e3011134d4c113180d3330133313,0x300337d4c06d4c1335d4c1380d1e30dc,0xc0953009d4c38d4c303030dc3c012e36,0x7aec3cc93a73abd4c1a1a32d5713aad4,0xa0c0c3a32d8cd4c3a58d4c32d5d4c3a1,0xacaed4ccacd4c59d4c85d20eca2b1ca7,0xd4c2add4c57d4c04d4c2a02a2a591e0c,0x4c423c24d67168f1323c10966290e1de,0xc9c97a78f30932d3274c523ce1d19017,0x17fa17157771574c3e171777a474c709,0xa1a0e4c2962b429751674c1fd4c1732d,0x88881e4c08c4c1524c80d3c1770ad791,0x2d7a3a6e4c18619c4c1c91c913a11c91,0x74c1e1f83c092c1159fd4c2b109132d3,0x97c97874c4bba7118e4c17e4c0932d17,0x624cef3c2d3c3baba7e4c60b191e4c2f,0x91117a4b98889e4c613aac4cba4c974c,0x21fbbc4c11c9192c0b992b121a92e4c8,0x3c78293e4c8fe4c7a7129ee4c12b9e4c,0xa90a07881f4c7a9f29cc4cca4cb74c3d,0x74c724cff3c7093c2a59598e4c196e4c,0x4e4c115116f4c1e185b1bae4c01dd4cc,0x623c791b4f4c1be4c51dc4c171090910,0x292c33a595e4c99eb09fa32d8f4ccb79,0xbce4c31da4cd74c824c004c4d3cfa3a,0x6669f4c48f363a566084c192a1900b5b,0x3d196377726333719772af4c7288f787,0x48d89289893e224dcf4c484cbf4c319e,0x9e4c26caec4cea4c073cca723cf1d01d,0x7d3cf6f192cd03105c2005c19688df4c,0xd8ae5d01907888205c190fc4ce8f784c,0x4cae4c062a884cc24cf7f07f2a823c61,0xd057388805c6865d24c373c526687bdf,0x4c560d4cd7f473c3a923c70d7e6dc957,0xd67d093d909333ba24d333b6bef4cbe,0xcce4c361b4c98fe24c404ce7fd0df6d0,0x17fa958db2d8d05c89c05ca912b6bff4,0xd0aa98015c89f05ca9ad3c1d4c2b4c89,0xe4c02ed4c898a673c90da23c71db2db2,0x118917a111515c2121415c118215cebd,0x5d99492b215cef4c1522d4c89773cc1d,0xd392c02d481c0e12f8b99ca715c998,0x355c23c581c1b315cfbee4c323b4c40d,0x960581c2b40062f295055b4c794ccd3c,0x5c1cd005c000dd3c08a3c7979815c8b2,0xfe4c5050a15c510650d23c29915c00c0,0x28f02e379cb332904998d0950ab105c,0x15c59b15c5909300e05c30f4c3300c8f,0xe23c006b4cd8fed3cd959a2f0912fd99,0x3c2ac15c8290a90a0296e0c94c133c00,0xe029d94c02ad15c0f05c3e4c205c00a7,0xe15c0b2d00b2d973c90df23c59abb2d1,0x25c00033c00029f15c0b2d305c1f4c20,0x2a592a590225c0ab405c2f4c50125c00,0xa73c2a133c59a9a8d3e029000a4c2a0c,0xb15c0ab505c3f4c301a4c0b04c2a0c00,0x27fdb233c8b60d55d2e02a001901900,0xc59e1d59e1d59e1de1dfbab605c4f4c5,0xa4c234cc04c1b2a11da4d1bf15cd9d15,0x18600095b00110555ebab705c5f4c302,0x109525255b01805c1500011356255b01,0x6651955b01905c150001e73c0915b001,0x5c1e0935b09ba05c6f4c5000433c0355,0xc35fd3cd9d9b2ff0df2d0e0930930942,0x594cd99b8d3359525c379bb9bb05c7f4,0x15c38f4c37b4c3a4c334cd04c0e3c1e3,0x2fb261f0204442999b339a946a97b2b7,0x25c2f972e2725c391e044625c24e02e4,0x928aa944a929b8719825c224a1921926,0x9825c2893989a989147f894925c89a98,0x9d9725cd939d9d9ebd999cbd9a25c0e8,0x69692697a40973d4940ed9a25c9b259d,0x69091b5ab25c6949395a1b5a5a3b690b,0x25c09d25c269877c25c52697876972e2,0x9390e891bdd8940df25c89e25c2c989b,0x99290091b20d39b39940d0e89c25c58,0xb3b0a19aa1e0290009393920d1e0095b,0x1c912e5035c00a0a3b69b0a005b59004,0xb9b5e3cb795b011860095b00095b00c9,0x3093eb09035c399b360909abeb09996,0x1e00909235c39135c37e009093683c03,0x92266333135c3197222b0d22625c26e6,0xc398914e24442b44244433435c7335c1,0x7e0735c39635c1535c892264ca1ca235,0xa335c1960009b0a000192a0883c03b0a,0x95b000095b00c917e5835c2a00535c0,0xd725c9bde3095b00635c1435c865000,0xc1921e60909835cd9735c9b33632e090,0x4b92fb371919263191933196a7192625,0xcb79935c0e8926ca89890b99da0c13e2,0x9d9935c360909594bd999725cd99b4e3,0x194b20d33193eb3135c320d7192e34bd,0x98920dcb8920d898b9920d9920d20d37,0x79554442b1e46e620d89894c0c20d3a,0xa19335c198a76e4b7979550044665579,0x435cc9c9710ec97c9c912a1978a08192,0x98a898aa98a893ac97c956c93a7c97c9,0xc989a35c8a898a028a71d899b0aaa8aa,0x9c952c921d89c989891eac97ac9c9891,0xda3f8b9900d9900d00d9949ca40dc98,0x5c0cd900d40da35c00d3200d935c40d0,0x2a30d9835cd9035cd91b2ad959d9d959,0x42b41247b245992d17a46479d9d9a35c,0xc4247b22ea1c913b0a3b0a2a946a982b,0x1e90e35c92dd35c4c35c3992d57f1b35,0xb919b35c2221545c92d888145c08f35c,0x291214992d249745c19a922645c21498,0x45c19e949eb4929295901e35c2b45922,0xe4b1e9e94949e9494a4a59945c59198,0x2202494959f35c4949e9e9b45c4aa45c,0xc4b1a45c4b19907d1291291045c11a94,0x5c9b219192f9145c1e207d11d45c1c45,0x9055c28aa944a9224af45c19e45c22c4,0xd81be45c2891b45ca9845c54d3954d4a,0x20d45ce93b0a345c0e82959259355c54,0x9655c01e9445c2059555c8591b155c19,0xd0b1bf45c20945ca0d745c1a0da0d10e,0x224919545c7b27b202292a9422755ca0,0x6b912226992b479595b449755c19355c,0x4b1855c2124980d27b2b9121799b49b9,0xc913a52855caa0a3b0a2a17a46955c1a,0x5c09c55c1b55c4a55c244b12692497a1,0x65c49f55c494494a55cbb0e69e55c2d5,0x22121e4988265c6949440e49165c4b10,0x4988665c25b92cb7b2565c27d49b55c2,0xca65c4e2d393c220965c2091214992d2,0x888b65ce949e2ddb0993b511bc55ce35,0x69075c0e6b8be9e90949e9bb6969e2d8,0xb15090910112b41212521e6b8be9175c,0x35c7b2209091375c1275c6b0909075c4,0x2b3f2124988475c27b2965c80d217b2f,0x75c1165c6b09b911e55c045c128241d1,0xc75c188975c1875c2d6f6b094980d097,0x2275c692b65c30d2f969145c2e280d49,0x1665c4265c4085c8226988d75c22875c,0x9c65cd1d39d1d593c4285cd1d2c9185c,0x498585cd1d84bd75c2893b475c1175c8,0xd693c985c08bba75c0e65c10d345c20,0x3be75c204b0b375ce9765c0a365c10d1,0x1465c445c0e095095820909b85c10d5b,0x85c422c85c094b3bf75c20f65c09865c,0xb585c224930d49545c7b227b2552202d,0xd8a6b29d4d0a1b87922fb9943b44984,0x4de85c0a0a3b6d4d0ad4d5900a859aa9,0xa5de85c1186a5dc91c95b01c9091115d,0xfb101e9]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := decSt W_tab 398 [0x24663e74fa38,0x3896f38baea508,0x1530b719978cc30,0x256173766630,0x1530a7663202784,0x1530a76632022e1,0x1530a7662fbe1c0,0x1530a76aa61a308,0x1530a6afb33d6e9,0x3896f30442d571,0x1530a7662fc36dc,0xda13980c86cc,0x2ab88ababdb4,0x1530b315d52f1c5,0x3897f9a2decde0,0x1530a6b827b60c9,0x3896f38b8c2b12,0x3896f38d05ddc0,0x17475afaac170,0x24663d74c514,0x24663d74c071,0x24663cf97c0f,0x24670ba6c6e8,0x3896f38b8a5ee9,0x245b5c78fac9,0xda0dba3a0e94,0x17476583f3dac,0x6f0b7b7be4,0x174f066145080,0x174f05e905711,0x1530a770c154db8,0x1530a7662fbe1e9,0x1530b7199548611,0x4261d32ac906ec,0x2466e6094150,0x2466e6093cad,0x3897f9a2638430,0x2466e612e7b8,0x24663cf97be9,0x256173522011,0xda139815e298,0x1530a7662fbe799,0xda139091e929,0x1530a7662f4b22e,0xda13980ead2e,0x1530a7662f4b22f,0xda13908ab3bf,0x1530a6ac2ced129,0xda1398e0e4b0,0x1530c03ae94f710,0xdab155002010,0x5d1a7fc2066e0,0x1530a7671fc9d49,0xda139f929ed9,0x24664bfa37b1,0x3896f2cbddd13f,0xda1391193dd1,0x1530d96c2bcfff1,0x9f85556d86fd1,0x245a9ccc6d1f,0x245b4d71176e,0x3885a09b91d82d,0x2a66b544a713ef,0x24663d494e2a,0x24663d494664,0x24663d6b1a00,0x17629b4c90,0x3896f304929cf0,0x1b4599df9910,0x2466c80301f8,0x3896f347e699f9,0x245b18d535d9,0x11e4f2a71c4,0x1b45998fea02,0x3896f2cc047232,0x24663cf9943e,0x24664c20da34,0x245a9cf30e15,0x1b4570596137,0x3c50adb712d6ea,0x5f5268e1b55ab9f,0x24663cf97c10,0x3c50adb712c75e,0x26cbb1582af8,0x34144a34514c5aa,0x3414497a4ffc83d,0x217f8b10edbb0,0x34144a34538fc40,0x2468f05d7934,0x217f8b1187f00,0x34144a34514b621,0x217f8a9948591,0x24663d22a1ea,0x1769a4152a,0x9a7f5fd886b6,0x635c4dbaa6,0x1b459994b636,0x3896f2d379eb0a,0x24663cfe6072,0x24665396530c,0x245aa46886ed,0x1b4577ceda0f,0x3896f30442e492,0x2a664c1c0ae6cf,0x2a6634bdaf4e8a,0x1b45998fe0b2,0x1b45998fd139,0x972b8ef01cd,0x3896f2cbf5f20a,0x24318172892f92a,0x24318172892e9b1,0x24663d881b30,0x3896f2cbddcc3d,0x38970a44874d74,0x3884dfeb53f3b5,0x2a65f494692f77,0x3896f3a99a5432,0x24663d881b34,0x24663d0a6d4c,0x39b08ed2a6de2a,0x2faaa0a927ef06a,0x24663cf981a9,0x24664c125fd4,0x3896f2cbf5f7d5,0x245a9ce493b5,0x1b45704ae6d7,0x24663cf97bcd,0x24663cf97b99,0x245a9ccc8597,0x1b457032d8b9,0x24721575ec71,0x1b5ce8dc3f93,0x24663cf9d8a2,0x2a65f494693421,0x245a9d5d67c5,0x9328fa8e761,0x1b45704ae0b1,0x883f139b61dd6,0x24663d493ec8,0x1769a4346c,0x217f8b10ed414,0x1b4599a0bca8,0x243181728a3d520,0x3896f2e62bf046,0x24663d0aa806,0x246666485848,0x245ab71a8c29,0x1b458a80df4b,0x24663d49577e,0x3896f34858437a,0x245b1946df5a,0x24663d6b24e2,0x17629b5772,0x3896f30492a7d2,0x1b4599dfa3f2,0x24663d494e2e,0x24663d493eb5,0x24663d0a6744,0x2466c813ed54,0x3896f347f78555,0x245b18e62135,0x1b45ec4c7457,0x24663dac678e,0x1bd24f30e22b6,0x11e4f2a7ca6,0x217f8b10eecca,0x1b4599a0d55e,0x3896f2e6525b3a,0x24663d0a7f9a,0x2466666ec33c,0x245ab740f71d,0x1b458aa74a3f,0x24663dac70e2,0x1bd24f30e2c0a,0x11e4f2a85fa,0x118aad7726,0x24663d18e752,0x1769a4152e,0x1769a3fc95,0x1769cd1354,0x17624919e5,0x118ab233d7,0x24663d0a676c,0x3c50adb723b2ba,0x26cbb15835da,0x26cbb1582661,0x3d5005b78a1bf,0x24663d0a67a5,0x34144a345390722,0x175bcdfac2926,0x2468f05d8416,0x217f8b10ee37a,0x217f8b10ed401,0x217f8b1296a5c,0x34144a34525a17d,0x217f8a9a570ed,0x24663d0a67cf,0x3896f30453c062,0x24663d1dcc66,0x24663d1dbced,0x1b45a8a8af67,0x1b4599a0bc82,0x118aad6dd6,0x1b4599a0bc95,0x118aad5e5d,0x613d3b5e5,0x24663d0a672a,0x1769a4ebb6,0x1747b8e40bbba,0x243181728a3d50d,0x1747b8e40ac41,0x3896f3a9ab3002,0x24663d882612,0x24663d0a66e6,0x24663d0a66f3,0x39b08ed2b7b9fa,0x1ea8ed20e8316,0x3896f2e62bb545,0x24663cf2415d,0x246666481d34,0x3896f2e62bb535,0x245ab71a5115,0x1b458a80a437,0x24663d0a6e08,0x24663d882616,0x24663d0a6d1e,0x24663d0a6d2b,0x251b5fb9b53a,0x1ea8ed20e831a,0x24663d0a66ba,0x24663d0a6d05,0x1769a40299,0x1769be98f4,0x24663d0a6cf5,0x17623a9f85,0x118aa3b977,0x24663d0a6729,0x24663d0a66f5,0x246666483abe,0x245ab71a6e9f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelNA s15_T 7 s15_d_7_3 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 4231 [0x3d1095c11f85c183d79fb11a112b41a0,0x6291045c11066796f35c2957961e35c8,0xc3145c33f1295c11195c133f12bfb129,0xc0095ce9345c1601a21217b2195c6f85,0x2259595b46479545c50601e9445c5295,0x98b298590959395c19509092959595b4,0x495c4b791a7b59095682960b2b409595,0x979590909591965c2495c5b259190959,0x595c179e9e983331a83d4b1bfb2c9097,0xcb65c19221e679e9e9695c1b3e928d79,0x3e24fb3795c19192633193eb31919f85,0xbdb4988895c264949b6d0b9999b6d891,0x6695c1919d65c0e4b7919851981b2b48,0x5982b797959659596f9db95c19895c19,0xc19995c196e982929590095ce65c3b0a,0x5b042d15d95ce9051f65c59195259c95,0xd881b795c60e42d0042d945c7a142dc9,0xb379e979e90928d79e9cb790ee933342,0x9091e91b3e9119b6b092b13cb790ee91,0x9091799b49075c4949a45c4979cb3e37,0xe97979f95c09e95ce9491b330e7928d7,0x990d2a1ae95ce92a8e9e9fbe9e92a80e,0xf95c2b4be9e9097ae92b3a1a2e8be98e,0x3a675c56b192a2a575c2b4be9c1d3a1a,0x275c222c45c666096e9111775c13a6c9,0x24b923880a5c263e324d195c19f85c4b,0x4a5c2924b113a5c262e0b9985d1a912e,0x95a5ce9e1d295c29095ca75cd45c7909,0x1df63c06b375c855ca90a8590886a5c2,0xba5c2b485e1d84b1b0a5c6e1de9e95ce,0x11a5c632d132d1c75c1116b791a16129,0xc09155b01e1095790961e09632d19a5c,0xae75c59198591e19091aa5c12a5c6f95,0x75c67ba2192aca5c5b598190a5c2a198,0x9c9f45c09c9c909c9770dc9c92a5c3af,0xa2a94954dc93aca5cc9096c9795c70dc,0x71d9b0aa98a8aa990d155ca9995c71d8,0x928999d1d8a71dda5c5b5928a3a5c90d,0x5c21d21dc917ac918921d485cc91c1dc,0xc31d455cc903ac9c921dda5cc982c9a9,0x9205a5ce9198aea5c59595b829590c95,0x29595902b5ce97a5c80b5c859fa5c4b1,0x4b7982982908a5ce9eb90d885c0e8298,0x19604b5ce93b0a985c1e598593b5c90d,0x96b5c0aa5ce9a85c190594b8595b5c4b,0x5960de85c31d31d5b5c02bfa5c7b5c0e,0x2a19019a9859190b298b5c31d8ca5c09,0xba251162a8b5c4b196592ab85c2a0e19,0xd95c091c9099b5c0909c90952b3ac85c,0x110e5b0cb5c098ab5cc9096b5cc9c920,0xc90c97a109c9151097b5c1860db5c091,0x623a8b5cc9860970d755c3ac970dc93a,0x110eb5ca912a92a91a921222131a9122,0xb287f1282b415b444eb5c996b3939ea0,0x2b3e4993c123af4444afb5c192421925,0xb4142e66981c5c2420c5c2995844c122,0xc126333c5c19179cb38b2912844c1212,0x36c5c1e319122287f225c5c26e6314c5,0x77da93161429111338c5c197c5c12266,0x31b3c5c3fb831a0c5c19329329a93c19,0x93c3bda90e0b2919199c5c197c0c3a93,0x19a919885902b4c5c191c5c0b290b29b,0xbd1c915c95c91512c5c01165262aac5c,0xc5c0e869c5cc95b0eafb5c7a0c90c3f4,0x44330e790dd0bdb16e479cb2e34443aa,0x91ac93c0b50c9b3397979cc5c1bc5c9a,0x7a4ec5c6000e39dc5c2e039390dd393,0x3cbba0d5cfcdf9fc5c63d93cfcd7b6f9,0xa0881d5cf9fb4dc5cfcdf97f97f93,0xd50c0a00bc5c2a0a5967fd50c0a3b0a0,0xc3a1097a1c9100a9004d5c00a0a1d5c4,0x939fb39cb795d5c0112d5c407a100cc5,0x393d5c4d939d93981fe50c9b3396d5c3,0xdb462922b4996b39fb26af9f984d5c39,0x97781967d5c56095017d5c1005105079,0x6af9f9fa7778c0c43ba7198726a76a7f,0x8d5c4695149494b394e4239694ea0112,0xb391a1fb12b41413633fb1793b449498,0x192a2a829593bfb11ad5c1b37984479f,0x59bd5ca92a40ad5c2a82982959598d5c,0x93a3a15a0d9c0c511b09d5c7959999a9,0xbd5c9c0c3a40eaa0d5b0a0d0a0d1a0dc,0x421925b2b9b92295b2e4125b4443aa0d,0x5c4e044492d3900a3c000444acd5c192,0x6b49395e426b494b4a492d391e0448dd,0x3c14a8cd44449498fd5c40b49cb4b15b,0x42e5c0b4b1491e5c39db13e4494b4a1a,0xa3c07b390c5c395e5c494e5c13e5c9a4,0xc029006e5c398bbb0008b99290290002,0xd5c77f2f92f909e5c48e5c4000e397e5,0xf96af96aed5cf9f98be5c2ae5c24a19d,0xcf9bbb93b2e5c4af98b19f9f969f97f9,0x4a3c3b0a1c5c0a00f5c0a08b9088de5,0xde5cb92bfd5c0a598d5c0a0002902900,0xcd5c12c5c1b902f5ca90501f5c00aaa,0xc011ee5cb902b0e5c110009d5c09551e,0x95a3c4a3969394f5c6b8b990b99493f5,0x39fe5cb96b39eb09393959095992d393,0x9919a9399eb0999fb2f972f90b1f5c39,0x81dba20d34d195f5c33b1909d3d2d20d,0x1d34d6f5c2977e5c1920d81d81d7dc5c,0x9a9a9390a999a9798b29a93a97f5c6a8,0xc23d1e08f5ca939a96f5c29a9391ea93,0xa0da1d87f5c29000ea0d5b0a1d5bd9c5,0x422a9451d4a91a2f93b3f933492b4340,0x9798518b928e5ca9b929a9297a3ca9a9,0x9a9192b1df9a946bf5c4689f5ca9422a,0xc0d29dc964dea19f5c11919d1993da91,0x6acf5c3e26af924a26d3a3d9939af5c3,0x2bbf5c225f5c3ba7ef5c622ae5cdf5c6,0x6c19fb4219f9f929b87219226a6a2288,0x97b6306c2f93f92f9ce5c7f90d5c4a20,0x9b1df9b1d8af9b1df93ba7406c24b19f,0x96a226a1928a8506cb1dfb426f5cb1df,0x2b1dd0d7de5c2a61d71d5cb1d19ff5c1,0xc77ee5c72d5c87906c78706cb1db1d29,0xc0d080c7c93aabc0d0b006cc9c0d7a06,0x3c06c81d4aeb32b706cc0d506c027f5c,0xc5b205dfe5c05d00dfa3d5c05d4a106c,0xa9a947985a98b9b9a9291b806c05d606,0xb9b9a93b46a98d06ca94bf5c2a9a9441,0x6c1a94406c00ea94a9444a94a94798b8,0xc60d1891160d11097a1011d06c1115f0,0x6c116c3939cb79016c60d1506c048f5,0x1d3911d393911deb09f06c99396b9b3e,0x74d0ea7a007a2e0016c11d39606c9941,0xd706c02960dbc0cbd5c8b60d39dac5c,0x1d6bd2a35d99995959993e59216c60d6,0x8216c11d11d806c9929d91f5cd94d5c1,0x2f5c0a90079db4a980eb9029290a916,0x5d5c9939416c09416c00a94906c00a91,0x10010950551e07a11516c1e0d93f5c09,0x9716ca0da0d09a0d616c011a06c007a,0xb06cbb0d9f0df0d49d3ae4df0dd9616c,0xd5cd3f4959d3b3d4949cb79216cf0d3b,0x9716ceb493bc06c29eb494f5c0b4b096,0xb449498816c40b4b1495b39391e42393,0x2e44ab16c19224192a16c12192fb2125,0x16c2446b119d16c391912fb2c16c125b,0xc4a414a39fb244126c39026c1f16c19e,0xe3950d39d16ca9190398b9939398226,0xf5c24a944a0b49449526c50d3939426c,0x88626cf9fb4426c4af94af97f9a92a9d,0xc0af16ca919816c5900a50d250d2250d,0x26c10b916c11108926c0a626c0b4226,0xbd939c26c8b99490b926c1726c140b1b,0xa3ce3f4448a26c39826c39439126c4be,0x48e26cb35c390a7f1d26c0b5d4da3c1c,0x6c191c16ca9224a19d26c4111888036c,0x4214014a192436ca921929b2db4a19d2,0x36c191536c4b199292911a9a7f11a941,0x9b219212a16c1936c1836c11736c6b16,0xc36c670cb36c6b1a36c191a91a9a7f12,0x11146c4a046c19f36c1e36ca9d36c219,0x90e1999e26cea3c1919d16ca91912141,0x4224246c197c0c19a91904b636c0b292,0x6c192346c41929b24b736c2219f26c22,0xa939a9e36c10ea91a9a924a944a94a44,0x27b200228b9a92428546ca9a9346c4a9,0xdb4a746c19a92419036cfa3c19e16ca9,0x6b836c19136c0b3cf16ca90e0b29219,0x46c101236c1120a928846c19a95b4859,0x6c745ca0d0eabfd026c1b16c10b46c0a,0x3c4af126c4b4a2b99492b80b8446c424,0x6c4a646c4a4d96b936c4a5972d336c1b,0x2421925b287f12295b2e4125b4441b94,0x4b15b6b49395e426b494b4a44ad46c19,0xb4a2b3c14a3c1c44449498e46c40b4b1,0x6c9a44056c0b4b1491e5c39db13e4494,0xb0393944b35c393b3c4356c49256c115,0xb9997f0e26c397b0e398556c4456c012,0x6c4856c4000e39756c00039391e5c398,0xf98b56cf9a56c24a5b3cf26cf92f9095,0xa088d56cf9fb41b456cf97f9056c4af9,0xbe46c0a596b3c136c0a3b0a07a00f5c0,0xca900a900066c00a0ad56c4556c0a001,0xe56c40656c11bf46c11236c1d46c1166,0x36c4b4a39366c39396b8b9949266c011,0x3cf3f4440b066c3939f56c4d9397b3c3,0x8566cd35c390a7f1466c068d4cb3c1bb,0x3983944d35c39c35c39db3c4888766c4,0xb3c19a5af44439398c66c4b66c015a10,0x9a448076c5a19af66c39db1e66c395ae,0xb3c1e092d39566c39476c39376c1276c,0x1e092d39776c398576c2e0f66c39390f,0x1f714f666cf9b76c3900a76c108876c4,0x8086cf98885b3b076c145cead78b91fb,0x6cead774bb66cf9486cead386c7286c7,0xcead786c7686c7586cfb4dd5c7ead767,0x893c3c1899c1c444a86c44986c1e4886,0x6c897bc76c4489189776c39891245c39,0x1f0866c0a2e0e86c1e0d86c39c86c1b8,0x6c0a7bd76c40004bc66c0a345ca70c0c,0x70c00966c11e0166c2e0f86ca70c00b8,0x70c00c86c17be76c41e04bd66c1445cb,0xc393992d39196c92d92d0e3992d096cb,0xd86c397bf76c4390ed9aba1fd9cfda66,0x100a90b9940292900a94096cd9f86cd9,0x9b0d77f9722296c02396c001296c1000,0x1a86ca944a9a94596c777496c4781d71,0x9396c99cbd9696ca91a9496c4a912ea9,0xb015b394b40ed98596c45972dd9d939d,0x94a0b4b1494398796c4b4a0e6b49a94b,0x499b5a5a996c4a44944b15a12d4945a4,0x96c4b144199392912911a914b4141211,0xa19b0d81d4af9456c9b24acb11b96c1a,0x8b994499a9994a94a4a88c96c47a96c4,0x599959a939f96ca9c96c4a91996c1ea9,0x96c40b96c5a5959556c19796c226c829,0xd1a6c015a656cdb059a9a9590a6ca9d,0x88e96c40eaa0da0d1745c896c326c10a,0x949a939394db0498eb997b2492a6ca0d,0x2dd5c6c3c2ded002492a6ca9a94a449a,0xa73a6c296a6a19781d77b0ded5c7f977,0x1a989118915a6c1a97a14b91a94a6c76,0x97c3cd9eed5999496a6c1da13a6c29da,0x9d959d90b4a6c295959d9d972d92dd93,0x1981d19426c00b297a6c191981d99a91,0xa6c199a6c1981d8a6c576c19bc3c6a1e,0x7676c756c81d81d71919ba6c1981d19a,0xea6c76a1981d81d8ca6c2919196a781d,0xca939a939a9a9390a99999a98b9919a9,0x90b6ca999eba939a939a9fa6ca939ca6,0x6c29a9a9da893989cc3cdaa9da54d393,0xd246c526c6e01b6c89daa954d393b8a,0xa0da0d0b83b9a6c290a0da0d000a0da,0xafb0049fb004aa45c492bbb00290a940,0xdb1e03e449390dc3c0004407d002b6c4,0x6c7f9ab772ab792ddb1e0443b6c0bdb0,0x996c4a9596b7ab774b6c49ab7197773b,0x6cb45cfc3c45b6c89a954d899951da94,0xa9f9228954d89894b6c49cb1a90e892b,0x9df5ca90bbb018b9a9956c5d3ca9a942,0xa1919976c1e27b2022b429286b6ca94a,0x27b2292a94224a9b6c198b6c2297a6c4,0x5b249bb6ca76cab6c226b1191221911e,0xb6c0b4b129db6c49cb6c81d494b76c0b,0x92c6c4a9346cf9a94221c6c42494988e,0xd3c01d34feb6c39891a98b6c3c6c28af,0x921e0b29884c6c28a6ce45cf70c825c6,0x6c19db197d3c19626cfb6c59019a9191,0xc710e76c7d7f019c6c871281b4c6c2d7,0xc7efd446c726c0c6ca0d01b6b6c18ac6,0x6c4b0e2b99493b0b5c6c29a6cf45c080,0xc2f76c4ae7f4affd4a826cd94acb4a7b,0x24adc6c19fb4219f9f929b8722b0b6c6,0xaa6c4a81d70d6c19b0d4ab56c8ec6cf9,0xc7192ec6c9b872b0d288fb1c6c1d6ca9,0x7d6c24a6d6c195d6c22ba6c4a1919186,0x9d6c198d6c2219286c7219fc6c9b2192,0x781d7719777ad6c7f9386c7c56c7874a,0x4add6c81d4af9486c9b2cd6c777bd6c0,0x202292a944a4a880e6c8b7fd6c19ed6c,0x4e6c193e6c19dd5c29b2ab6c2192f97b,0x9496cf91d6cf94a81d75e6c22f9f924a,0xcf98ae6c2b1db1df98886e6c4ebc96cf,0x1d3a6c0e6cf70c1b8d6c01d5d6cf9f70,0x1d43e6cb0df94b6cf70c01dda6cf70c0,0x6a196a1926a6a1919fe6cf70c88ce6c0,0x96cd0d7686cd56c1e6c197192d6c196a,0x1f6cd0d0f6c74b6e6c2919b0d197d0dd,0x786c7e56c79d6cab719782f6c772d3c2,0x77786f6c75f6c74f6c7de6c07080c1e7,0x80ce96c080c2e6c080c71b4bdc6c8f6c,0x6c080c0f6c75b7e6c04e6cb0d77ea6c0,0xd4a4d6c4a81d4a81daf6c4a81d0e4a9f,0xcb4ab0d4ad0ddbbb886cf56ccd6c4ad0,0x940bbb0a982b4a93b1b1f6cd0d5b8e6c,0x9982b4a92a98bf6ca941c6c0ea941a9a,0xa9a9df6c1a945e6c00ea94a9444a940b,0x6e6c4a90aa90aa90a0a590a919a9a9aa,0x96c1546c11a0deaea11bf6c11108ef6c,0xbef6c7e6c4ebf]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := decSt W_tab 398 [0x1b458a80c1c1,0x24663cf25f43,0x24663cf25f0f,0x1769a3fc89,0x1769a68ad6,0x24663cf25ed7,0x1762229167,0x118a8bab59,0x178b7852e1,0x11b3e16cd3,0x24663d0acee0,0x24663d83508a,0x1769a45992,0x4149a72acb476,0x1b458a80a8e1,0x245ab7bc3c29,0x245b7315d275,0x1762b37395,0x4149a6b4341ed,0x604b3a241,0x118aa3b351,0x3896f40b4df718,0x2a6634fd803328,0x38976d7b4abb18,0x38854322176159,0x2a6657cb2c9d1b,0x24663d229a24,0x24663dc6f318,0x3896f3046bf0b0,0x1b4599b8ecd0,0x24668be33678,0x3896f30bc6ce79,0x245adcb56a59,0x3896f2cbe9dc48,0xf03207b32442fc,0x9a7a315b021c,0x38980551915814,0x2c10c04c027aeb,0xf0320702908b64,0xf03207119d4c08,0xf031fb626f7fe9,0xf14b97692c7a80,0x1b45c6a7b188,0xf028e635d5d306,0x9a7980c74a84,0xf028e635d5d308,0x9a798fd40b28,0x9a6de0a63f09,0x1b45703ecaef,0xf0320702b4c9c0,0x24663d3117a0,0xf03207029083a0,0x9a7f5fe22240,0x9a7f585e28d1,0x635c4db2e0,0x635c4e1c98,0x9a7980eb88e0,0x9b347b1e57c4,0x9a7980fedf00,0x118aca6420,0x635c4dafc8,0x9a7980c742c0,0x635c575630,0x9a7980c742c1,0x6354d35cc1,0x118a92c807,0x3896f30442dccc,0x2a664c1bfed0fb,0x3896f2cbe9dc16,0x39b9a3ff408344,0x39b9a3ff407b87,0x1c3abff3c8c0,0x12285c97a4,0x2a6634bda338b6,0x1b45998fd8ec,0x1b45998fd12f,0x1b9d121645b8,0x972b8e2ebf9,0x3896f2cbe9dc5a,0x2ec8b1f3b942464,0x2ec8b1f3b941ca7,0x3896f2cbe9dc36,0x24318172892f164,0x24318172892e9a7,0x3896f34f6a9b28,0x24663d4e18d0,0x251b583f5f10,0x3896f2cbddcc33,0x38970a31bd5ddc,0x3884dfd88a041d,0x2a65f4819f3fdf,0x3896f34f6a9b2c,0x24663d4e18d4,0x24663cfe5778,0x38992f44a12d44,0x39b08ed2a6d664,0x251b583f5f14,0x2faaa0a927ee8a4,0x24663cf9819f,0x3896f2cbe9e200,0x24664c064a00,0x3896f2cbe9e201,0x245a9cd87de1,0x1b45703ed103,0x24663cf97b8b,0x24663cf97b76,0x3896f2cbddda2a,0x24664bfa422a,0x1b457032c92d,0x3896f31e90c5d0,0x24663d2eacdc,0x119a1f12ebec0,0x2a65f4819f42fb,0x38970a3285f530,0x38978ab13d3968,0x24669ead2610,0x1b5e2e5d2740788,0x119a2003b7f68,0x247202abfcd9,0x1b5cd6124ffb,0x245a9cd877da,0x9327cdef7c9,0x1b45703ecadd,0x28e0bf4dca310,0x1a4adb92050,0x24663d229276,0x1769a41b7a,0x9a7f5fd87742,0x635c4dab32,0x39b9a3ff45511a,0x1b459994a6c2,0x2ec8b1f3b98f23a,0x24318172897bf3a,0x3896f2d361e4b2,0x24663cfe7636,0x3896f2d361e4b4,0x2466537e4cb4,0x245aa4508095,0x1b4577b6d3b7,0x24663d22ab3e,0x38980551ba6f14,0x9a7980f06184,0x3896f30c94494c,0x24663dc6f634,0x3896f30c8d0900,0x245add7ba4e0,0x3896f3046bf3cc,0x39b9a3ff699a44,0x1b4599b8efec,0x24663d229a28,0x24663d22926b,0x24663cfe5145,0x3896f30bcba400,0x24668be80c00,0x3896f30bcba401,0x245adcba3fe1,0x1b45b0209303,0x24663dac5fc8,0x1bd24f30e1af0,0x11e4f2a74e0,0x9a7f5fd8900a,0x635c4dc3fa,0x1b459994bf8a,0x3896f2d3886ba2,0x24663cfe69c6,0x246653a4d3a4,0x245aa4770785,0x1b4577dd5aa7,0x24663cfe5168,0xf03207b3244618,0x9a7a315b0538,0x389805519625d6,0x2466ed8d3ddc,0x2466ed8d361f,0x1c57f5eb14db,0x24663cfe5186,0xf0320702b4ccdc,0x1e1c5981e7d40,0x24663d311abc,0x174c780ea62c0,0x9a7f5fd87ef4,0x9a7f5fd87737,0xf0320702955928,0x9a7f5fe6f7c8,0x9a7f5862fe59,0x24663cfe510f,0x9a7980cc18e6,0x466a4f6bd6f60,0x9a7980eb8bfc,0x9b347b1e5ae0,0x9a7980fee21c,0x118aca673c,0xa383589302ee0,0x9a7d0a5c88a8,0x9a7980cc1846,0x635c4db2e4,0x635c4dab27,0x9a7980cc1848,0x635c5c2bb8,0x9a7980cc1849,0x6354d83249,0x9a7980cc186f,0x118a979d8f,0x3896f30447aa8e,0x24663d1dc4a0,0x24663d1dbce3,0x1b45a89c9993,0x24663cfe5136,0x39b9a3ff455106,0x252137509384,0x39b9a3ff45510f,0x252137508bc7,0x12285c9ac0,0x1b459994a6ae,0x118aad6610,0x1b459994a6b7,0x118aad5e53,0x11c2f56c30,0x613c7a011,0x24663cfe517a,0x1769a56b32,0x1e179a574ce74,0x2ec8b1f3b98f22f,0x1e179a574c6b7,0x24663cfe5156,0x1747b8e40b3f4,0x24318172897bf2f,0x1747b8e40ac37,0x3896f34f6f68ee,0x24663d4e1bec,0x24663cfe5112,0x38992f44a5fb06,0x24663cfe511f,0x39b08ed2aba426,0x251b58442cd6,0x17de219e58,0x1ea8ed20e7b50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelNA s15_T 7 s15_d_7_4 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 4565 [0x3939df6c99993939cf6c107c398b9949,0x207ca9890ea98ff6c8e6c4696c39646c,0x7ca98307ca92c6c4a9a91a94a9a9444,0x1a9ae6c40ea94a944a944a9607c0ea95,0xc891a97af907ca9a9b9a9807ca9707c,0xc6c0a9891a90b6c970ca95a6c1055c97,0xdaa9daa9c07c970cb07c1a07ca9be6c3,0xdc0c89ad3c0aa90aa07ca90aa9dadaa9,0xcd07c89ce6c4c6c29a94a989dc0c155c,0x1b07c117a1139a989189441a9e07cdc0,0x9189c86c11f07c89de6c889189891891,0x280c8900f1280cea60d60d1307c18918,0xd07c89ee6c5c6c0141891b6c280c255c,0xc3954d39117c54d3954d3939017c280c,0xcbd3c02d44f393b707c9911d11d39407,0xe07c02dfe6c6c6c6b3943902d6a6ca25,0x6cbc0c455cbc0c846c926c000eaae088,0x9ae59217cbc0cdbcb0f6c7c6c002900a,0x959d9f86c066cd9ed3c946ca26c59599,0x2290241e2217cd9dbcb1f6c8c6c5982,0x9a910166c0a92317ca91fb00122002bb,0xc1e0a98417c004a92f6c000b994a98b,0xf6c9c6c5e0a9ec0c4166c00b90555cec,0x492900494026b1617cec0c1e0a86ca93,0xd94bebd9d9a0dd9990edb0010b0b9949,0xc00ed9096cd9266cd9fd3c59d90b417c,0xc011ac6c201a0d001101000d9f07c4f6,0xf6c001a0d001a6c11817ca46c1000717,0xc0c000655cec0c001a17c4e0917c0116,0xc1e0b17cec0c00b07c17f6cbc6c2e01e,0xc17c3ea0dd91a0d018f6cdb000111fc0,0x99cdc46cb26cd9d90b917cd9717cd9d9,0x49eb49217cd9eb5b9f6ccc6c5980a0dd,0x6c366cd90e3c595d1ccb4ac26ceb49eb,0xc17cd95959eb5baf6c4adb490e59d919,0x3c0acb99bb0d17cae3c39392b43195b4,0xb09ce3c393927deb53a1152aaaa02abe,0x7d2995b9b9224ad441e3c1210f444994,0x98514ad1b2b45b4666296698e17c2422,0xc31969d9b316145113027c19192634b7,0x27d320d339983291931a27d1930302e3,0x901903e3c197bd0a0e0b291919127c19,0x95262a227c194b1988590aaaa19e17c1,0x5c9520f79d1c91c95c91c951f17c511b,0x5b43a227c0e86127cc95b0027ccd5ceb,0xc3327c9af4fb99bb9939444327c1b2b4,0x527c79e0d39fb0949427c39db16e4de3,0x96b495930d2f9f9527cf9627c5a9a9a4,0x7a090999aa051d0a0a2f969f9f94b093,0x9e0d0e39ee3cb92c0dd9b3396b494095,0x7c0e39727c390dd490dd0e39427c8393,0x9c27c3fe3c69f93f9b27c494a27c4882,0x727c69f995df995df9527cf9d27c95d6,0x7c51d1b9aab49494137c488e27cf9fb4,0xa0f3c51d0a2a0a337c51d0a237c0a82,0xb2b1092b188437c0a0ae27c451dbb51d,0xb437c11f27c4927c7a17a15a17a13a10,0x4939627c391f3c499b36b0e491a99491,0x333633fb1bb99540b537c4939037c40e,0x944791afb391a1799b4939392b4394cb,0xc792bbb9999798837c6b1b31b39791b3,0x10d0e2a292a10d51d29837c2a10d0fd5,0xaa51d10d59010d051d10d0a10d192a2a,0xc93a3a2b3a0951e7b2a10da37ceb2a40,0x1d0c3a40937c3a090950957a09090e5c,0x9144449eb094e3c169aaf4443a09a37c,0xe37c09d37c9a44c37c694b149b37ceb0,0xe79047c790913e479cb2e3444f37c49,0x1e19941413117979247c09147c5a4433,0x547c5e3c36d447c15a11347c5a099afb,0x647c79e0deb09fb09fb0999409409ab3,0xb49398b994394cb3e3747c09099ae40c,0x39798847c6b1b31b39797909179047c9,0x5c6b49a47c9b3ab6e3c33ed1c39b387d,0x390dd49b47c39a5a5a6b49b37c6b491e,0x7cf995d2e5cf97e3e47c5ad47c9ac47c,0xf47c95dfb41e3b47c31b347c33395dc3,0xcaf46d790b8eb0910b9951d43ab33888,0xb847c9a9a5a5a8b51d3e5c9a0a4f3c2a,0x5a8b51d51d0a2a9a357c5a51df47c2a3,0xd37c0a0e2acb7e3c51d97d0a457c2a9a,0x557c5a51d0a057c2a41e51d147cbb51d,0xc09110911bb2b1090b4b094309657c2a,0x857c09757c5a1157c0915a0910909e37,0x4e5c10e3adaf7a89d11091091d0c1091,0xa1d0c1257c3a42b3a3b947c7a247c17a,0xf37c49495e5c1b5e37e79957c3a557c5,0xc6a2f90b81b357c491b334791b447c49,0x8547c1922b45b49939599939592f9347,0x398f3cafd39d17c39397a459bb30d2f9,0x7c39b57c3939a57c39eb099939398398,0xceb09eb9e3cd57c399a2e1c9932f39c5,0xeb1b5a9a0dd8b99e0d8b99e0d8b996e5,0xc3267c09167c39067c9aafd998e57c09,0x8467c3e57cbf3c34d99d304d09939367,0x30d30d19dc5cf57c30da57cba667c34d,0xb388867c30d34d767c9930d720d77e5c,0xe39cf3ca1d8b993929b67c391afb3909,0xe029a1dc67c3939767c9939893939890,0xd067c10db57c59df3ce0fa7d19d3ddb1,0x9bb00bb00010de0f2b867cbb00010d10,0x5b00267c09c57c09a1d0ed127c45d099,0x93f93cb32b434009a1da1d967cbb0009,0x1a2f9693cb37b22b4347a429d67c1a2f,0xf64ffb42252b4a27c104cf9f97a47a99,0x795b6b929077c2f67c9e5c2b4e67c416,0x5b952033b27c052022688177c422367c,0xf9477c7a4ba6577c4609502477c20209,0xf7fb1d56d19e5d0aa0a177c19204cc0d,0x3ba3ac0d66dc957d7a1277c12677c12a,0xf9c27cf92404c6965d367d099939377c,0x3ba6219977c2877cbe5c6af4c777c4e2,0x2d77c72872af4cf922883b577c22467c,0x3198b19698e77cfb42567c69f92f9269,0x7c2ce5c33d27c0d5c22262f92330d2f9,0x93f93bb677c287c2187c5667c2fa2208,0x87cc0df93babaf920b19487c7f97b62f,0xd587cfb42767cc0df9c0dc9f9c0df91,0x7de5cf47c191d5c887c87787c19687cc,0x87cb1d2ba77c19a87cb1d7987c19867c,0xb1d587c02b1dd1f78a057c2ae27c61d2,0xb77cc922c0d72c9ef3c7157c8728b87c,0xdfa7ee5c257c3af27c70d72d5cc0d2b,0x30d69ba30deb30bb87cc0dc0d52967cc,0x5dfe5cd0d3d5c387c05d69c77c3e87c,0x295e1cb973d48c87c05d687c5b26b00d,0xc4577c2a67c73d4416e1c73d4795b6b9,0x1a1a197c8b9b9894465e1c097c73df87,0xb67c14dd489489444504c7e1c4dd479,0x29297c497c7a4429397c4dd297c4487c,0xa00a19f87c597c60d0a0a29c67c890a8,0x460d0a890a0a08f60d0a0a592b0aa90,0x97c797c3939cb1b3979697c60d0a587c,0x939f0d3918ff0d8b993959397c099b30,0x90a2b4137c0af0d697c39687c994f0d3,0x5c00ab902b404804c74f6897c53d8bd4,0x87c007979997c8b82b40a53df3d0000f,0x94929028f30f49b7d398da97c00453d7,0x7c5999db0049ab887c0b992edb0799b4,0xa3b0a19d91f5c594d5c9939a97c59b9,0x97c53d1ed3e0337c00237c002ac97caa,0x2ae97c829053df3d002902900038f19d,0x10d2a592a59f97c0297c53d987c0457c,0x37c59b04cf4da9d19a8d000290aa0aeb,0xb97c0f4d9ba87c49f4d82d00457c2a3,0xb437c8b60d9bd227c55d2e0aaa900a90,0xd10d0a7c60d60db87c5060d690c557c4,0xd2aa4d11dd9f97c5910d10d5910d5910,0x250a7c11d8bc87cbb0d911dc04c11dd7,0x95b00857c09637c0073de7d3bb9b955,0xb09094b09091a7c4e5b073d73d677c50,0x87c995d93f5cd95d5cf0df7d3af2d994,0xabd3b8d4949592a7c49790a7cf0df0dd,0xbe87c490b99494f5c596d5cd04c84f49,0x4b1496b49392e426b4939694bb97c497,0x4493969f5f1695ad44494983a7c46951,0x188a7c447a7c694b1496a7c395a7c13e,0x241d12ca7c2fb21226ad44ba7c49aa7c,0x12fb21b7c120b7c3e4698ea7c224da7c,0xc397b7c1884b7c244691693b7c392b7c,0x989b7c69416913969fb26939691e48b7,0xcb7c39bb7c16939695dd1697ad444393,0xbb5a7c1c7c390c7c188db7c694469169,0xf0f393b7c39da7c0392c7c398b99397b,0x694944985c7c39394c7c0e393c7c3939,0xf9877c696dd2697c7c4f67c696949469,0x5bdb7c69f9f97a7c69f9f97f98c7cf92,0xb7c0abb8a7c00a88cc7c4889c7cf9fb4,0xa01f6b7c0a3b4b3a7c0a0a88fc7c05be,0x1214d7c22182d7c0a9c7c0b44b9b7c0,0xac7c144b4bab7c117b7c13b4b4a7c15b,0x7c398d9396d7c39eb098b99491b2d7c1,0x1e1f8ad4440b3d7c39bc7c394397dd8b,0x88ad7c488d7cb55c390b5d17d7c068d4,0x44427d03d27d1cfd7c4e34ced7c1bf48,0x49eb09c5d169690e7c439f34c169ff1c,0xe7c24044c10f0b7c6982e7c694691e7c,0x9518fd7c68d7d1c468d4934c240ca7c4,0x121b7c12269111888886e7c695e7c0b9,0xe7c2ce7c25b24e7c69697d7c002c1e3c,0xc03d0f7ce04c2b7c121411169fe7c28d,0x144cf04ca34c2bf3b7c39da7c27d51f7,0x27d044d44dce7c05e7c27d998d7c2f7c,0x26e7c699d7c222422486f7c27d883f7c,0xbf7c6989f7c28f7c43f7c2692b0db0d2,0xde7c897e7c344c1c34cc4f4248bf7c44,0xf67c2428883b8f7c44f7c665c3989ea1,0xd7c444c014c2d4f4b7cf927b2552b902,0xc5b7c6920308c26982bdf7c245f7c69a,0xa7c8608c08cb6f7caa0cbbd7c544c502,0xd0aaaabb2e7c644c114cd34c6b7c0ae,0x91a08c5111b952285b1b3b9f7c4765c1,0x5b05b5bcd7ce4f7b7c1fa7c15a08c52c,0x6969994927d1b4b1b3baf7c47f7c865c,0x72d6969cbdd7c744c214c69f4f8b7c39,0x944c1270f4440b908c69008c6940972d,0x4698d08c242c08c2995844c1224ad3e4,0xf08c469514b1496b49395e426b493969,0x39db14e4493969a44c169acd44449498,0x8c49318c1218c9a44118c694b149b37c,0x15a1039839444b55c39a55c39b44c441,0x395ac44c19a80f44439398618c4518c0,0x1b18c9a448918c5a19af66c39db1818c,0x98b99d44c08d7c39c08c39d18c39c18c,0x4028c4000e39f18c000e18c0e39b37c3,0xcf9228c2918c69e44c9d7cf92f90128c,0xfb43b3b518cf9f97f9118c69f9f98328,0xbd7c0ad08c0a0e86c0a000a088528cf9,0xa0a528c43b618c0a0a1bf08c0a0af44c,0x18c109cd7c1e08c1102f5c100828c00,0x98b9949928c011628c403b718c11001b,0xc4d939054cdd7c396939a28c92d0eeb0,0x4c0ed7c0b9950407d1c48828c3939728,0x6b096b09394f28c0088c28c0b28c0015,0x9fb091038c39db1444254c69b28caad4,0xd28cbcd0020238c5a9a9a4138c49e0d3,0x30d30d77b0d77138c7f9778730d454c2,0xc3bf4a94986c894489438c777338c469,0xe89338c489d1d398989189158f89e28,0x54c69f28c05f99638cd9cbd9e80c538c,0x99510eb0940ed98438c40972dd9d9396,0x6b094398738c39691e6bbb696939448b,0x694944944b1497b4944987bbb1e694b1,0x394065c39754c692396b499b5a9a938c,0x8c5a6b4983944390993955cb12eeb094,0xb5a5a1b5abb69bb6969398b38c3939a3,0xf9518c6921e69496b1b5ad38c696b099,0x6988e38c469b0d6930d69a38c6930d69,0xc39265c39954c9944099949948148c69,0x93983be38c4891d38c18939938c39665,0xd648c0b38c9a10d618cdb06b09548c3,0x65c738c365c10da54c9b7c848c0748c1,0x9a48c10d4b2bf38c40aa5a10d10d0a7,0x18c865c838c465c09ab7c09509094b09,0x7b249b48c093b2b048c40c38c5a0e097,0xb496b4949396b493969394495b900b99,0x39eb091693939446b498a48c39694496,0xc818cbb0e69398c48c39690e6bbb6969,0x6911494988058c6949c5d4b149498e48,0xbb7c458c15a11358c5a097b4b1e14141,0x58c49e0deb0909fb099afb09558c314c,0x94e48c39b54c69693939858c09099a86,0x8c3939958c5a6b499ae0d09cb10e3943,0x4ce92c9abadc58c391e7ccb7c39398a5,0x9038c9af66c39e0d39f66c395ac54c41,0x8c9a168c39068c398e58c9a5ad58c5a3,0xa9a468c694b1499a7bbb1e69368c5a26,0xb11668c1568c6b0939db1116911499b5,0x7cf9694939968c3b6919a698768c694c,0xbe58c918c0e69e54c514c6969dad69db,0xcf969698078c69f68c698d68c696988a,0x8cfb46969568c694b1b1b358c138ca18,0x94449444978c44878c4778c69888827,0x68c39758c1058c39b25cf54c11df15f,0x99ad78c39c78c186b6ba68c44d38c12b,0x4c9a25feb7c088c498eb0918e78c9a46,0x5b378c9a6ba58c9a9a5a9ab18c9a0a06,0xa8588c9a5a9a8388c0a288c9a188c5a,0x9a5a668c3bc48c5a164c614c2e7cfb7c,0x9496b0910988788c5ab78c0a7bb68c8,0xc09a88c5a1578c0915a091109116b091,0xc5aa0f3e7c0c7c1109109491d0c11b88,0x8c18bc68c41b5a6bb58c5ac18c13bd48,0x9eb09496b6b0909496b4983b788c5ac7,0xd396b492b888c3969496b49396b49396,0x14c694bf691c7c396b4939e88c6b09d1,0x778c694492b458c238cd18c3969264c7,0x9772dd5c814c292f5021b86b2bd78c39,0xc777f88c57776930d358c77b0ded5c7f,0x8c5891898911891e1198c8914b911098,0xdd939914c69fbdd9996b09298c1891f8,0x1f7c44bd9d90b098c5094bd9d972d92,0x8c500558c052ad00f7c0b99541d52ad0,0x7658c778730d2498cb14c52509508839,0x758c09798ca9fa777698c56930d30d2e,0x9598cc14c40d998c89898ca92d0c8939,0xc7c3940d0e89698c589d1d390e891898,0xe18ceb09564cf14ca98c399accd2f7c3,0xd98c398b98ce0d09eb1b5a9ab37c399a,0xa8c30d991a8c390a8c09f98c39e98c9a,0xc864c75bf30d30d3f7c4c7c0083a8c02,0x886a8c30d5a8c30d576cb98c7964c124,0xcc98c30d30dca8c7ba8c7aa8c30d30d8,0x30d30d8da8c030d7730d730d7676cf18,0x99993902b8ceb0999393980b8c7fa8c7,0x8c39da8c398939d98c0e39a64c4f7c8b,0x1d8b99a1da1d3986b8c39d1d3939883b,0x8c0398989d1d893989b64c224c896bfd,0xc7c0010d4e09b8c898b8c89d1d397b5a,0x8c2e0e98c10d10d0c64c010d10d6f7c5,0xf7c6c7c005b00bb4e010d10d3b2b7b6a,0x9093b2b7b7a8c2e00a8c095b0009097,0xb8c690b00b0db00b0690b99500069400,0x9db0db1e03e449390d64c00044e2d00a,0xb8c69f9697692696992ddb1e044bb8c6,0x8c4db8c099b696977cb8cbb69769769b,0x4c7bf4fb8c89eb8cd1d999c0c8989493,0x9489d1d8989cb8ceb891398989ab8cf6,0xb0bb6950b069075cbb6999541d50b006,0x69777697692696909500c8c69695b050,0x991d0c89d38c4b099b6969771c8c5697,0xc5cb12e890c8c175c424c99992c8cd1d,0xb42f9269284cf923c8c289d1d89891c8,0x8c868c69768c128c384c924ce74c65ff,0x6c8c45c8c877c1a8c0b99553c8cb904c,0xc222a8c69976c2e27b255229c8c42288,0x22b45230dec8c484cdc8c2026988ac8,0x20d8c248f2691fc8c1253a8c111e27b2,0x76c2691d8c48f22d0f28c7c692023c8c,0x209541d520027c7c69882d8c4a8c69a,0x9550085d8c88f25500055968c095b00,0x951497d8c30d49449b76c0b5b2bb6909,0x4949888d8c6]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := decSt W_tab 398 [0x3896f2d361c5a3,0x24663cf24153,0x3896f2d361c59c,0x2466537e2d9c,0x3896f2d361c59d,0x245aa450617d,0x1b4577b6b49f,0x24663cfe57e3,0x24663d4e1bf0,0x24663cfe574a,0x2467ad329684,0x24663cfe5757,0x251b5fb9ad74,0x17de219e5c,0x1ea8ed20e7b54,0x24663cfe50e6,0x24663cfe5727,0x1769a4028f,0x24663cfe5720,0x1769b28320,0x24663cfe5721,0x17622e89b1,0x118a97a3a3,0x24663cfe5113,0x24663cfe50fe,0x3896f2d361d39a,0x2466537e3b9a,0x245aa4506f7b,0x1b4577b6c29d,0x24663cf24f75,0x24663cf24f60,0x1769a3fc66,0x118a8b9c15,0x24663cf24f4a,0x1769a67b4a,0x24663cf24f4b,0x17622281db,0x118a8b9bcd,0x24663cfed1ec,0x24663d2eaff8,0x1769a42328,0x119a7d03ff330,0xb5268e47c0,0x1b4577b6b7bb,0x24665446c4f0,0x24669eb1fb98,0x1769e2d438,0x119a7d04e6c08,0xb5269cc098,0x1778ae6349,0x11a1177d3b,0x24663cfeb90c,0x17622e83aa,0x245aa4f24c91,0x5f1e9b2a9,0x118a979d7d,0x3dc98c0014f6b00,0x27bdbbcbc5340,0x24663d18e771,0x3896f304430b70,0x2a664c1bf2f191,0x1769a652d8,0x3896f304f5b654,0x2b40f71e00d51c0,0x1bd1f142124e0,0x3896f30442ede6,0x2a664c1c196767,0x3896f304f5ca8a,0x2b40f71e00d65f6,0x1bd1f14213916,0x3896f3046240fa,0x24663d1dd5ba,0x24663d1dbd21,0x1b45a8b72fff,0x1769a65466,0x39b9a446a63d26,0x2521377e7cf4,0x2521377e7851,0x2a6634f5fc31f6,0x1b4599b4174c,0x1b4599b412a9,0x389b94b185820e,0x3896f30442d532,0x39b0836adec426,0x2faaa0a92a32700,0x3896f3043b9af9,0x3896f2cbddcc8c,0x389761cc10df5c,0x38853772dd859d,0x2a664c1bf2c15f,0x3896f30442db98,0x3896f30442dc5b,0x246937c33ae0,0x3896f30442db6a,0x3896f30442db77,0x251b58639d74,0x2faaa0a92a32704,0x3896f30442d506,0x24663d1dc319,0x24663cf981f8,0x2466845f4340,0x245ad5317721,0x1b45a897ca43,0x24663cf24c8e,0x246684580dd6,0x245ad52a41b7,0x1b45a89094d9,0x1b457033538b,0x1bb47065d17b,0x98a17327949,0x1b45a897c41d,0x3896f2cbde4a09,0x24663cf97c12,0x24663cf9fdf6,0x24663cf2bdb1,0x245a9ccce46d,0x1b457033378f,0x3896f2cc62b60e,0x24663cf9d0e0,0x245a9d5151f1,0x1b4570b7a513,0x24663f391314,0xa655375872e2c,0x24663d772b2e,0x1769a451d0,0x1769a3fcc9,0x1762a75dc1,0x118b1077b3,0x2faaac58cd5f5e4,0x39b9a3ff394171,0x39b9985f13682d,0x1ee5572524b8fef,0x2faaac58cd5f5e8,0x2521375091fd,0x25212fd64399,0x13df6a39570bb,0x25212fcf0e2f,0x13df6a38e3b51,0x118a92c95e,0x1b45998fd180,0x1b45998fd152,0x1b45998fd15f,0x1e0368724bde1a6,0x1b4599889719,0x1b9d120a361c,0x2a6634bd97291d,0x972b8d6dc5d,0x1b45998fd7b8,0x1b45998fd78a,0x1b45998fd797,0x134e1771658b4,0x118aad6489,0x11c2f09ce0,0x1b45998fd761,0x613c2d0c1,0x11c2e96776,0x1b459988a1f7,0x613bb9b57,0x5d8c3d3299,0x1b459990394c,0x972b978c771,0x6144a2569,0x24663cf32769,0x245a9ccd4e25,0x24663cfa505c,0x245a9e1784b9,0x1769a4d14c,0x1769a3fd0e,0x17636d9089,0x2468f7e172a8,0x2468f7e16e05,0x1e179a574cced,0x1e1799dfa7e89,0x1e1799df3491f,0x24663cf2ef71,0x24664bfae24c,0x245a9ccd162d,0x24663cf9ecdc,0x24664caa9fd8,0x245a9d7cd3b9,0x1769a46dcc,0x1769a3fccb,0x176a56d8f8,0x1762d2df89,0x24663e388d18,0x24663e388875,0x1747b8e40b26d,0x1747b8e4a5d78,0x1747b86c66409,0x1747b8e43280e,0x1747b86bf2e9f,0x24664bfac018,0x245a9cccf3f9,0x24664bfa7894,0x3896f2cbde1095,0x245a9cccac75,0x24663cf98e06,0x24663e11dc2e,0x389b142a8dbcae,0x3bfee3857ea02d,0x24664bfa8cca,0x245a9cccc0ab,0x24663cf987ce,0x39b08ed35c160a,0x24663daec2ca,0x3896f4b0a55ef6,0x39b08ee1a7876c,0x39b0833279bb4d,0x3896f2cbddcc5e,0x1769a4758e,0x251b5fb9a5b5,0x24663dc21d90,0x24686553f29c,0x2faaa0a927ee0e0,0x1ea8ed2181ea0,0x2faaa0a927ee0e1,0x1ea8eca942531,0x3896f2c0a18bf6,0x246640bdf3f6,0x3896f2c0a18bf7,0x245a919027d7,0x1b4564f67af9,0x24663cf97b78,0x3b009e44dccafe,0x3884dfc5c9c2b1,0x2a65f46edefe73,0x24664cc2d1b8,0x246787a1208c,0x3b009e53dd83cc,0x119a2002f6fcc,0x38970a1efd1c71,0x2471efebb851,0x1b5cc3520b73,0x24663cf97b6d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelNA s15_T 7 s15_d_7_5 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 4446 [0xa68c584c8f7cf9eb5c8c430d22bd8c42,0xd8c189ac8ced8c2c9dd8cf9cd8c4df7c,0x684cb24cf74c5a2c8bf8d8c396d8c892,0xe8c872e8c288fd8c25a8cd75c43dc25c,0x8c7b0f06a8cd76c784c79bf00bc8c693,0xc9f7c9c7c9d8c10d002b7b6c8c0a884e,0x586bfd8c2b68ce75cd1f7884cc24c084,0x98ae8c4d8c79e8c874c157d24c512871,0x5cfa7abfaf7cac7cad8c5b03b7c8c12c,0xd696999493b5b0e8c27a8cc68ce76cf7,0x9922c69bc7c093b698d9698c8c396930,0xde8c7222b5b1e8c2f76c6998fe24c696,0x2698fe8cfb428a8c69f92f92ee8c6922,0x8cb0d74f8ce68c69d68c328c881f8cf9,0x86f8cbd8c5f8cf67c9a8c6930d88f73f,0x186cbf8c78721f8c692af8c7229f8c28,0xf68c7ff8c7f92e726988cf8c22aa8c69,0x72b0d2109c777009c06930d30d777697,0x876988209c22ba8c69286c7872f8c698,0xf8c2fa777509c56930d69fa2e7078c77,0xcfa77178c69fa7386c428c6987bf8c23,0x909c69ae8c7809c78609c5269fa69ca8,0xbb69b09c69a09c30d69f969486c69269,0x2dc8c2f97b2552202f67c4696988c09c,0x9cf926988f09c30d69dd5c269280d8c2,0x9338cf9fb5f8cf96930d30df922f9721,0xf98719cf9888319c4da8c278ce38cf9f,0xc43d0b1b0b2bcf8cf9919c43d2c0dc0d,0x9cb0df91c8c43dcbea8c43d5bf88cc09,0x91e78f19c7745f2e19c43d888a19c4f0,0xcd1f777378c7686c7528c77df8c129c6,0x629c7778429c7329c7229c7a19c07fa8,0x478cf38cd1fd09cd1f809c7bb5bfe8c8,0x2929cd1f829c76b319c0019cb0d77d1f,0x19c57fa777578c77409c69777287624c,0xb5b0f8cfa7772c0dc0d974ca29c7fa7c,0xb8cfa678c048cfa7786c628ce09cfa75,0xe69b29cfa829c77b419c5119cb0d770,0x109c698f8c6930d6930dc29c6930d30d,0x9b0d69fa098c438c886c728c909cfa69,0x973d0bbf4bf7cb29cfa5b2b7b519c3b6,0x148c44b84c1a84cb22cbf7c40b995b9b,0x2b4892bbf88d29c4bd8cf67c1b8c878c,0x8c4489444b8fc22ccf7c46b0999039c5,0xc8439c44088139c4219c02b8c1978c24,0x9c8639c0a0a03b8ca78c890a6ba90139,0xad84cef7c0a0a10d10d0aaaaa0a0ad2,0x9c1e29cea1188839c319c4b78c348c0a,0x44b8cc78c448c11891ff7c1109091023,0xcc39cd1d0e8b99f37c6b491b839c419c,0x38c39e84c008c8b99993939339c39f29,0xd39c3989ea173d89d22c0b939c519c45,0x4eb5b8c094c1f84ce22c4473d4e39c44,0x9cd1d39349c891249cd22c88f39ccd8c,0x8c1194cf22c4549c62d44dd1e4e39c44,0x49c62d89b94dd8888649c719c4439c6b,0x198c89185c62d89294cf24c898032c8b,0xc89819cdd8c0d49c8962d897b8c62d89,0x1d1d1dd1d39d1d39059c62df49c89e49,0x40d140d394c1d5f232c99444549c444d,0x9448989359c18159c919ced8c44d1d39,0x60d0ae49c89649c8559c8939891459c8,0x9c8898b8cc4d0e89494c89332c159ca9,0xc8959c0e89859c89b86c0a89759c89a1,0x89594c034c0a259cc4dbb60d60d0af39,0xb59c89b19cfd8c00b48989c4d385cc4d,0x1898918911ea11891cb189189c59cc4d,0x9c1049c1891891d59c8940d89c19c589,0x9b8c40d485c40d89cbf1359c40d16b74,0x78c39e59c40db59c89d19c0e8c514189,0x849c39149c39d1d39f59cd1d39d1d39d,0xc40d694c134caa2c532c99f0df0d396b,0x9c40d3b759ce19c1e8c093943940d298,0xb00459c2200b02995069c0202242e2e5,0x3d0e86c00a894c632c2169c308cdc7c0,0x88c49269c9952b40af78c548ce78cf,0x3d0994c00732c088369c004439cf19c0,0x9c3e8c5e08669cf3d0b904e86c0685cf,0xd0269bb0e69869cf3d1e0986cd49c02,0xb00559c6950db00b994910ddb0494491,0x4982d000bb0b0c8f00832c069ec7c49d,0xdb1e0659c539c129c69db010d1e0088c,0xd9398d9d9969cd910d10d4bd99949e0d,0xed9f86cd9828cd8fd9dbf4bd93b369c,0x69c608c0a0d94c408c1e0d9759c229c0,0x859cbc8c4e8c2288c985c10d0b69c0a,0x8cf3de94c608cd69c508c0d7c2e0c69c,0x429c0688c848ce69c10d00488c648c38,0x5cf3d0f94c08079c6e0f69c0139c639c,0xe49c479c529c5e8c1e08279cf3d00078,0xd985c82d885c10d0a4c1e0579cf3d00,0x10d10d0959c629cdb1e0848c0a748c1,0x8c779c82d679c82d01a4c0708c1d7c5e,0xa4e0969c82d00a59ceb729c6e8c1e068,0x788c948c690ca85c690c808c2d7c7e0a,0xe10dd9879c690cb59ceb829c7e8c5000,0x34c908c3d7cd9d94bf69cd9c69cd9d95,0x9cd9c59ceb929c8e8c4b8010dd92a4c2,0x255095012201029941d52202b4522287,0xb88c095b000095b000a08c4d7c1e5,0x11012555095b00d59ca39cae8c4d8c55,0x94b3e09979c6e5b011be8c5010095b00,0x90954bd9096c928cd9ebfb08c5d7c090,0x9c82dbb6949879cd9e59cebb29cce8c0,0x28c093a4c334c698b32c696d7c0949a7,0x969cd9f59cebc29c0b06b4bd9d9196ca,0xe9fb11149c79c11131fb1fb10b979c09,0x101018b79c1114e79c1e911d79ce91,0x46e6089cd9590bd79c00089c001f79c1,0x1fb10416140111331e0446633303005e,0x9c15a11189c5a19afb1e1494141311fb,0x19a5a115a11015a1101e1d9597189c28,0x77589cf1f7f79c001489c15a11389c5a,0x98c891b911789c777689c01e7ead389c,0x89c1891689c889189891189115a6c111,0x789c0d9d95a4cd9089cd9393d0c3d0c8,0xe044330e79079006e479cb2e3440ed98,0xda897a11fa6a77989c296a76a7779791,0x76c9a4c6a3d6d0a89c036bda11989c29,0x96a1977ba76a20d676c7dc5c7b89c735,0xb20d38d89da8bcb896b76a4d0c7c89c2,0xd89da5d0c89c89c29daa9898999aa4cc,0xfb18a76ce89c66a89c976c6556d89ce3,0x19fa4c026716ea4c248d898922f89c,0x6d4bd93e76cc9e6d0171d76ce8f192cd,0x2099c7f9777589c77f9776f76c1b4c3f,0x9c186c1e76299c777199c03ba66a7677,0x5719377386c70d5c776286c776a6a6b8,0xc6e3d506699c3599c486c499c777399c,0xcaf1d0b199c2fcdfcdf92fcd2dd5ce89,0x1977728771ad6888799c16a1b989c01d,0x7196a71976a6ab99c77799c06a3e73ba,0xcc99c77899c296a761d78a686c71d5c7,0x6a7770d7c9786c72d5c70b1971977ba4,0x89c3d5c0b299c3e99ceb3d99c77999c5,0x888a99c596afad0d098c4a6c00d886c7,0x99c0189189117a0b99a91891289441b9,0x8d890aaa89a9da89a989dadaf99c1897,0x918910a9c8989899c2918971d2b4c8a5,0x1a9c891999c5189891c917a1ea11a91a,0xd481ce50ce50c8b99e50c992a9c9949,0x9b3d9d9cb79883ba99c5911b02d3b4c0,0xd92bb99c5901ed902f59d94bd999abd9,0x9f86cd94d5c6b4cd9a2f0959092e59d9,0x5909590e4bd9094bd9d92bc99c829d9d,0xd9d92bd99c595d9d9096cd95d5cd9b2f,0x5999196cd96d5c7b4cd32c34cd59cb79,0x2962b4291919d959d92be99c290e59d9,0x84a9c193a9c0b291919398c0e4b79856,0xb291919498c193ba19819621b5292919,0xb99da0c2a926d0cda4b987a9c196a9c0,0x7a12e589a9cda1b3a9c29dada89a90,0x93993959cb795b00b1b4a9c29000095b,0x4a9609590b1b5a9c2959095909590935,0x196a3ba721928c0c19ba9c8197b6f9a9,0xc1c911e58ca9c6af9ab296a8c0cf978b,0x9cb795b011ca9c290095b00095b002d0,0x9c290909595909995999a90c9b3390e5,0x859503d10b295b4415b444096b3939da,0xc5090929594b1e47b3948ea9c195b40e,0x19f91b9c5950b2919a94a959094b40b9,0xb9c1983b9c192b9c1922199b198b4c0e,0xa0b9cf97b0d8b19b0d6a6b9c1970e195,0xa8b9c76a197b9cab291979b196a6a196,0x91395c39891a9da4442b442b4449b9cf,0x9c39ab9c1daa93b2b9c3b4891a9da39a,0xb9c295000095b000095b00ea9c16e5bb,0x9095959fa9c396e59095b00ab9c13b3,0x95959bb9c393b4b9c290e590e090e59,0xa9c5c9f1d26a9ca92229cb9cba1b9c09,0x3db9cba0b4b9c38a9c593370d3b9cc97,0x1d01d989c01d01d2f928c0c28c0c8c0c,0x7c92e7fb9c01deb9c0ba919caf1df1d0,0xfa77eb9c519770d70d77c98b9c7ca9c7,0xfaab00d9b9cfada9cfa2bfa3eb3fa32b,0xc1ea897a0e8918989fafad0dfb9c5919,0xd40d8989eb9c5a98921d21d8989c99a9,0xa9c8b99a90c99a90ca90c994940d4902,0x9cb2e7940d1b02dfb9c59fb1b02d00da,0x491b332b7959eb6b094949eb1b3e30e7,0x399b33391933303293391a33090959eb,0xc7a6c1920d1e3037d0c1a832930c9c7b,0xc0c1a83331c9c197d0c20d329a89c2a8,0x4d332c9c193c0c20d333a8c191e32933,0x920da920df1d991ecb8b9983c9c4a8c2,0x2985c9cf1d320dec4c20d042c20df1d8,0x9fc4c1961d193ed01961d59a91932e0b,0xc02c9c20d3732d37c9c61d5c9c36a8c1,0xc70d09a1d0c9c88c9c7dc4c07a8c70d4,0xd6c9c39a6c7142c70d70d190c08d01c9,0x33567c198d0c20d3731938d0c37c9c70,0x71937d0c737d0c320d3ac9c198d0c20d,0xbc9c197d0c20d33b89caa8cba6c1920d,0xc20d33ba8c1973193c0c1933c0c320d3,0xdec9c7dc9cca8c7667c7737cc9c193c0,0xd0e20d7779d0c0d9c019fc9c1e7ba720,0x1d20df1d20d34d34d20d34d34d20d34,0xf1d997bba20d01dc89cf1df1d0d9c20d,0x9e70c196a1931e6a0e19881d9c01df1d,0x2bba19761d7fa8c867c61d61d71961d1,0xd20d77ac4c34d9c761d61d1d9ce70c29,0x77770d70b8c7967c77cc9c19770dba34,0xc9c7770d76d9c190c75d9c7770d2d9c0,0x77ea6c7f5c70d70d7bc9c70d70d190ca,0x9daa9a94d9c770d70d3d9c190c070dba,0xc71d71d89eba9eba9eba9daa9490edaa,0x8971d71dab5c9c29a999a98971d891d4,0xa1d89a98921d9920d89d1d3989997d9c,0x898921d2d9c80e8921d892d4c89a1d89,0x21d893ea1d898921d898d9c899b8ca1d,0xc8921d21dbb6c9c0a1dcb8989242c21d,0xbb7c9c002901e31d180c86d31dde07d9,0x33000329031a39b1e331d31d7d9c180c,0x9c8c9c30000909a1d9d9c05b2e00920d,0xbb1e0095b000909a1da1d4e0098d9c2c,0x2ca15b249494b9000909a1da1dbb9c9c,0x7a1000549ad9c8bca9b29b6d49caa97b,0x2333642d0ad9c3a3a290042d042d5b00,0x53bd9c6af9ab296a3378b196a3878b19,0x1bd9c290a0d100a0d5b009c0c1c91000,0x36a3196a337bb8c8b19b0d6a5e3a0d01,0x4449442b44433dd9c76a19cd9cab291e,0xcd9c9b3b40e49da49a914949ca1a9da4,0xd1000a0da0d003a16e04949ed9c1daa9,0x96a336a0da0d00ed9c1dd9c3a291e0a0,0x1b3776afd9c293336a19196a72bb8c7f,0xafd9cdb490b99daa92b1121494cb49cb,0xd9ccaf1dca2caca2ca2ad0cad0c4b11d,0xdd9c7bd9c77c91e7caca0e9c01d83caf,0x42c1ea897a891898973a70e9c033a7c9,0x9494b98921d890e9c09921d89c9ad9c5,0x9cca0b585d4949caca0e7b25b2a975f4,0x1d2a0e95ce1d2a5900a90a1e0db4981e,0x95c2b3a5b007a11e5e1d01e9c2a2a50e,0x2ba219f91e365b02e9c3a3a5002b1b0f,0xa1e029383e9cf9fb430d3337f97f9333,0xd0a0a0051d10d0a59004d4c51d0a3b0,0xc0915b003a1c912e510d00a0a3e9c41,0xf973b6cf96e35b0114e9c400915b001d,0xe9c76e9c75e9cfb41e330d3773337b0d,0x4949ca6d4c1ca942c1e42b4449444337,0x99e9c18e9c895e9ceb440e49d1deb891,0x7c10d0a00010d10d07d4c02a0a7e0494,0x3a17e510d10d008e9c0a6e9c2a400014,0xe9c17e9c3a45000247c095b000095b00,0x73eb37ba6a37723b6c7f91e36095b009,0xd4cca275f0e494cb49fb3777ae9c5737,0xb0e89ae9c589eb89890b99cb892b1499,0x3caf1dcaae9cf1dca20eca2ca20e95de,0xe9c73e9c2a77192a771977caca8be9c8,0xa77c93aba77ba73a72a7be9c032a78a6,0x9a9898973a7ce9c53777c97e9c74e9c3,0x971d898a1e9c90ded4c0aaa89a9db898,0xea897a7a89cb891cb0e8971d89be9c09,0xb298921d89ce9c5cb0e89c92e9cc1d1,0x7a11152ade9c0a191960a19192a5903e,0xb294e193ade9c1c9160c9c1113a5b01,0x87162aee9c4b0b296bc8c192a59019a9,0xc9b6cc9c93a097a10c9c9715cc8cc951,0x93319e3d2202962963aee9cc9c9061c9,0x99b202292a943fe9c1920b29319dc8c1,0x4a1f9c190f9c19ec8c229b2bf4c2192f,0xb2970d0bfe9cc9c9ec8ccf4c6e3d006,0x12a2f9c4b1906fc8c19192a59a91902e,0xa2f9c1c9562c9c1c93a5b0111511c911,0x4de89c80d8c2ab6c1e319e3d22560563,0x925202e67c429f4c22384f9c23f9c632,0x886f9c3c9c2bb6c26929f4c2e52c2f96,0xd8c4f9c19194c9cbb6cf52c6e3d00669,0x2095520444d8cc9c9211b5f9c667f9c3,0x220909550044af4c255000554442b1e4,0xe89260b99ca89a90e892289894b92b92,0xa7d0c517d8c8cb6c492b4cb3291a40d0,0x4136cb7989f9ceb1b3797d0cf89c61a1,0x2b792fb109bf9c1b37961a3c0c29112b,0x2a59192a2a292a90d299f9c61dfb6c79,0xc7952592acf9c90d2a60bf9ca90a9d8c,0xaf9c70d7a10c6c3a09c93a15c1d51ad8,0xa8aca201df8f23e6c2b3acf9cc1d3a60,0xa9df9c8a01d95fa94c6c5c9c8ac5fa98,0xef9c1928ac90c8adf4c90d8a891e9b0a,0xac1c90e8cc9ef4c891c9200ac12f09c8,0x6c9cc9a8fc94cfc1dc9891ec917ac910,0xd02d2eab8b994b00dca99492bef9cc92,0x429191bff9c3200dff4c00d262c40d00,0x19f8f0b2919192e8c1e4b79851981b2b,0x9c9730ac050ac640ac105c565f9d30ac,0xd38f9d32aba7c9c7c6c75cf0ee9c3ac,0x60ac198a0291e0b298c6c2a462c592a0,0x9a92e0b292a70ac4b0b2964e8c192a19,0x90ac8a280ac19db19305c198a90d5901,0x919752c190b29c0ac19b0ac405c01908,0xc192a19505c1929f2a59019a90e196a1,0x7605c02f9c4b197e0ac02aebdf9c36e8,0xde9c2b0b70ac72cf08f0ac74f4c07e8c,0xcef9c0b19ca5cd90caddb9dcf9c8b60d,0x1d2aa0ac2ad0da5f592a2a592a61d11a,0x111acff9c3198e8c2a705c2ac9d1b2a1,0x32d19e8c1e1c97791a1a161291cd2b45,0x32d1e0ac13f9c632d]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := decSt W_tab 398 [0x24663cf981ca,0x3896f2cc7fbd79,0x3896f2cbddccae,0x3896f39e4d146d,0x3896f2cbddcc8a,0x2a65f46edf0001,0x3884dfc5ee0111,0x3884dfc5c9c470,0x245a9cd617f8,0x245a9d6e5959,0x3884dfc5c9c4c0,0x245b6f3bb04d,0x3884dfc5c9c49c,0x3d7347aa1b500d,0x3896f2cbddcc2d,0x9326a1eb341,0x2ae16fdb0828,0x24664c046b28,0x3896f2cbe80329,0x245a9cd69f09,0x2988c0140278,0x251b5fb9aa84,0x24664c0423a4,0x3896f2cbe7bba5,0x245a9cd65785,0x2467ad3293a1,0x24663cfa3460,0x1769a4b550,0x2468e5178310,0x2467ad3294fd,0x2697158fc799,0x1d81e8f61abb,0x251b5fb9aa91,0x24664c0437da,0x3896f2cbe7cfdb,0x245a9cd66bbb,0x39b08ed2a747e2,0x24663cf9f4a2,0x251b5fba1ef2,0x1769a47592,0x24663e314ccc,0x251b5fb9abed,0x251b5fc356f8,0x251b583f5d89,0x134e176fbc3db,0x24663cfaf39a,0x24663dc21d94,0x24686553f2a0,0x1ea8ed20e79cd,0x2faaa0a927ee718,0x1ea8ed21824d8,0x2faaa0a927ee719,0x1ea8eca942b69,0x24664bfa342c,0x245a9ccc680d,0x24663cfbf73e,0x1769b0233e,0x24663cfbf73f,0x17622c29cf,0x118a9543c1,0x25f38888eaa8,0xb5268e44a8,0x245a9cd61639,0x1b45703c695b,0x24664c42b724,0x176a78b5e8,0x25f388929748,0x119a7d0499cb8,0xb52697f148,0x24664c03e259,0x17713414e9,0x11999d2edb,0x3896f2cc0bb8b9,0x24663cf9821a,0x24663d80dc79,0x24663cf981f6,0x1b45703c6ae9,0x245a9cd618e9,0x245a9cfa5499,0x245a9cd61848,0x1762b10f09,0x245a9cd61824,0x27869cbaa029,0x4149a6b325cc9,0x24663cf98199,0x5ea6f6449,0x118a92ce2d,0x1769a3fc61,0x25f38888e605,0xb5268e4005,0x245a91a10b6d,0x1b4565075e8f,0x24677899388e,0x25f3888b61de,0x119a7d042674e,0xb52690bbde,0x246640ced78d,0x1765ff0a1d,0x118e68240f,0x1769a3fc57,0x24663cf24c60,0x24663cf24c8c,0x1b456507601d,0x245a91a10d2c,0x245b8d4ba0ef,0x245a91a10d58,0x27869cb36abf,0x4149a6b2b275f,0x5df3a597d,0x118a8b98c3,0x24663cfa1860,0x245a9d94ff61,0x24663cf97b9a,0x1769a40134,0x1769a46aac,0x119a7c8c59d11,0xb51f13f1a1,0x9326a2388c9,0x11999383dd,0x24664bfba7be,0x38970b57cc7708,0x24664cee4d48,0x247327c6fce9,0x1b5dfb2d500b,0x176a6c99dc,0x18acd15639,0x12d53a702b,0x24664bfa9174,0x1769ae0ae0,0x24664ca5ca50,0x176a520370,0x284f0f83275eb,0x119a7d7c658f9,0x5d245b90aaa90,0xb52e14ad89,0x24664c9c1f40,0x4149a72b65000,0x1b5cc356e289,0x2472eba73169,0x184399b219,0x4149a7a331279,0x1d3d89dbe9,0x245a9ccc6e45,0x24663cf97bff,0x17622e8379,0x1769a401c0,0x1b457032bfeb,0x245a9d6e5352,0x245b6fdd9b61,0x245a9ccd9d6f,0x3884e0c18632fb,0x245a9ccd625b,0x93365da2c59,0x245aa0789da9,0x176335f8ed,0x6bcd50179,0x245a9eb97605,0x17622aeb19,0x245a9ccd1c65,0x17622a6881,0x245a9e0dd9a9,0x176363e579,0x4f79a4e7043b9,0x5ea65b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelNA s15_T 7 s15_d_7_6 := levelStepA_fast (nl := 2554) (nx := s15_x_6) (decHints s15_P 3342 [0xae8c7677c71c973ba60b19728773f9c1,0x5c5677a6be8c5f9c526fa7700ac56777,0x3a05c526721ac6119cc9905c51871580,0x170d7c9c9ce8c3ab05c2b3a00d3fa32d,0xe73a7771c93a777c0dc977be4c1c95c9,0x6cc93ac931acc9c9050ec95fa710ac52,0x9c971571c97eb53af0acc9c9568c9cac,0x9c9c41acc97bc9662cc9c9c1d5b0c91c,0x971ac0c976f4cc9c9761ac53b01acc92,0xe3a2b3a119cc95f9c512671670d81acc,0x62c3a96dd93af0d3a51ac3afa7f4c2b0,0xaf4c72d77c787666db20ac3c9cc6c3a7,0xe77c4b192a1972e19377726333719772,0xb1acc9f77c7c92a1ac62a91ac4b19196,0x3a91acc9186ac9c206cc9c93ac97c9c9,0x6377726333719772c1ac72af8c787666,0xa197194b4e19377726371977bf8c7876,0x8c77c926e1ac62ad1ac4b19196df8c72,0x1ac0e86bc9c6d6c7c93a2ec9f1acc9ef,0x77b61e263719192819193197191963ad,0x2cf5c2802ac6a2ab296a2f92f926a3ba,0xa6a196a4af97ff8c8b19b0d6a9b87219,0x7642ac4a32ac76a1922acab2987db196,0x776a52ac293ba6a1966a72ff8c7f96a7,0x26caf1df1d01d01d52acca01d6e262ac,0x777c932ac702ac77c91e7872ac01d01d,0xd0d12acd0d7e392ac7772ac06770d70d,0x2acd0dd0d82ac36fa62ac109c00d42ac,0x6309c7192a194b3e193177267191e769,0x74ec9be4c409c7263f9c2aa2ac4b1919,0x262087c23aa2acc9186cc9c9d6c73ac9,0xb2ac2fb4dc9c2f92f92f93ba6219f922,0xa777e2ac569fa691e788f7087c778788,0x7769f97b0df97ad6cf96987872777c2f,0x6913ac703ac7f2acfb4269fa69ec9cfa,0x5fc9cfa773ba66a772ad6c7f977623ac,0xdca0d9c01d33ac399c7e243ac77733ac,0x87c719771977773ac00ac853ac26caf1,0xac7753ac06761d78a03ac7b2ac809c72,0x56770d777c913ac7c2ac7736c91e7683,0xcfad2ac909cfa387ccd6c4e3fa7763ac,0xf9226fafa873ac36fa43ac499c00d23a,0xf933363893ac2fb48d0c2f97b6878b19,0xc699c6eb37d0c7599ca09c8dd6c306c2,0x599cb09c2f9fd6c3363888b3accb37d0,0xccab3acf1d3e23888f3accb3633c0c19,0xd3ac61d1e6c31932caca834ac26caf3a,0x6704ac8a93acd09c2a192a192a54ac19,0x93a774ac724ace09c3722a2a1b34ac2a,0x3a0b44ac3a67e3ac70dc9a3ac2e6c3ac,0xc192a194f9c198a2a59019a93e0b293a,0x9c93a5b0c97a1c9c97152a84ac3b6019,0xf901d23a84ac8670d4e6cc93ac9fe9cc,0xb1d8ab4acca01df1da4ac01decd294ac,0xa91901d1d9cc90c01d01d899c01d8a1e,0xac01df4ac01de4ac8ace6cb1d8a8c4ac,0xc34ac8a53ac8ab1d8ab1db1d0e8a805,0x245acc90c825acaa8a6a8a2b1dbe9cc9,0xc9c0dcaf1d01d65ac9e4c255acf9c19c,0x17ce9ca8f2d9ceb9c999c63acc90ec0d,0xc9b5aca8f8885acc9d19cc0dc93b25ac,0x3d9ca8f44acc972acc9c0dc9c0dc0d0e,0xd00dc5aca8f5bc4aceac9c0dc92c0dbb,0x5d05d0e00df1dcaf1dd5acca4b00df1,0xafb9ca99c73ac00d82ac00d05d05d00d,0x7f976a767673b1b5bd4ac9900d300d2c,0xa6e3fa776aa4ac293ba6a76a1972e5ac,0xa0c291e3eb3196a337129c887c196a6,0x77c0dc9770cfc92e733f5ac76a19b4ac,0x974d9cd90c770f6c7706c7d1acf5ac3a,0xf361d16acd0d2aba61deb306acc4ac01,0xcd0d806cd0d2afad0d05d00dd0dd0d85,0xe1906acd4ac5919d0dc99c229cd0d1f6,0xce4ac0e19329c2a197194b19726ac2a1,0xb1d54ac197194b196a6a196a0e19836a,0xd66ac7b1d6b291921977b8ab1d8a56ac,0x6ac796ac7786ac71976a6a196a76acd0,0xa196a196a2ab6ac77f4ac296a761d8aa,0xac2937d0d761d8ad0d2a61d629c2a192,0xc196a196a6a1926ac19192a2ac6ac05,0x193197d0d2ad0d7729ca87c2a197190a,0x77ae4c1971916ac2ad6ac715ac0a0c29,0x77d90c7829c7b87c7a2ac1e72a7b1d8a,0xac717ac707acadd7f6ac777e6ac25ac0,0xc64acd90cadd91ac8c6ac766acadd736,0x7acd90c35acadd084acc0d76a7addd90,0xcd0d46ac2a61d2a61d0e2a61d61d2a2,0x29cc87c83ac2a480c2ab6acd0d76ac48,0x72be6ac45ac480c592a361d6a2a480c9,0x97773ba20b19747ac6a29c70dc9737ac,0x57ac7c0d77c9fa77737ac2fa77fb487c,0xe73ba1972877867ac76fa7c0d57fa777,0xaface4c370d3a87aceb3fa7765ac56a3,0xcfab29cfad87c4f6cfa3a2bfa05d00df,0x973ac97c9c0d0ec9e6ac75ac0b7fad99,0xc9c7ac73a8897acc973a7c956c9770ec,0x9c13f9c5d9c5f6c3a70d70de7ac7d7ac,0xe7c9797ac3a77708acc9ebf6ac85ac5f,0xd74acc970ec9fa777a7acc9fa7c0d51,0xac7c0dc95c98776d9c7bc9c0dc918acc,0xe7b7ac3a7c0dc977838ac7c928acfa07,0xc978ac768ac7758ac7c9777fa795ac54,0xac93a7fa3a88ac77a5ac519770d70d77,0x9c63a3a17acb5ac537fa70dc9fa8f6c3,0x70d777c957ac7c0d77c93ba19728773f,0x3a70d98ac3a70d0e3a70d3a70d7c0d57,0x92ac3a490c3a88acfa28ac490cfaf7ac,0xc5ac490c2b3a3abc0d3a490c9f6cb06c,0x1a0cc29ce87cd0daf6cc06cae327ac2b,0xb87ac16acd0dd5ac1a0c1a333d0de99c,0xa39a9154d39891a9da444a86c42b1e4f,0xa54d39a8ac1aaa994ac3e6c2b4891a9d,0x891a9892c8ac89b8acd05c4b989b989d,0x9862cda7e4940d8989daa4acdb0b99da,0x9b4ac9bdb1e0b9949a9da4949cae05ca,0x989a8ac1897a0e891894949d8ac89daa,0xc8989962c8960d8960dd8acc1d8989c,0xd71d9971d9949e8acc4ac0a9897d9ce9,0x1d1b02d00d02d54d3902d9971df8ac02,0x9dae8acd4ac59a902d0a9c02da62c2e1,0xc8a6b2928a71d8a09ac8a9b0aa9bb8aa,0x8939ac015c0aaa89a989dadaa9da819a,0x9dada59ac8989f4ac29da8971d8a49ac,0x8971d8a370c90d71d0aa9f4da9f4ddaa,0xa9daa9a971d71d69ac05acdbeb89370c,0xc89115cf4da989f4da9f4da9daa9dada,0xac8915acdf9c29a949a989370c90d370,0x9fb898a8989ac0a89a989a9f8ac90d79,0xc25ac0189e90c89215c8960d8960d1e8,0xc60d89b9ac89a9ac89b59c60d0e8999a,0xa89da5ce90c1e60d869ac8919ac89d07,0x1d6e71dc9ace90c35acef9c060dea89a,0xc315c2e11d59ac02d29ac02de07c11d1,0x1b99ac45acff9c5971d9971d2b71da35,0x1d3989415c189b62c4442b444986c444,0x189ac8955acf09c2b489189d1d39891d,0x9c911e890b5b2c9a9894489b9d1d39ea,0xa9892289894489b940d898900ac520e8,0x940d898965ac5da89891515c89890b99,0x40d00d40dd1d3940d9921d21dd9ac994,0x99ac75ac09140d1a9c40d615c2e3b02d,0xd89c91d59c73d8940d0e89e9ac1897a,0x1d1f9acc97a11c91140d8910ac52e894,0xc989891aac1897a4ba9ac1c9528d9c12,0x891140d8995ac52e891898940d892aac,0xac5a9121d21d18914aac13aac1ea117a,0x140d21d140d117a21d140d15aac189a5,0xdf0d21d6aac4e21d121db9acb5ac54b,0xde5fc62c2ef0d5aac40d0aac40de59cf,0xb99cbe8acc5ac20ac0921d9921dea21,0xcca715cca8d62c490b99490b990b992e,0x967bcbf8ac02dd5ac81a99494902d2a9,0x16300069c02079cb38b2902b46662962,0x1b00e2b2900c95b0c97a10c900503002,0x909550076dd9d79797aac8b2962902b4,0x9550076d8aac0950b8ac40ac21ac0500,0x77acaaac550005509095550009aac090,0x1e409095a15c5004409095500c8ac76d,0x909550044e5ac50ac55000551e42b,0x3a291b0031d1b07a13a31d0c91e1b050,0xc1d0003a1b0f62c03ae9d6e02b1b0c1d,0xd9c2d1b00d8acc1df5ac3a29031d003a,0xf0dd9d90b2ed94bd9baacd931d4bd94b,0x9e8ac06ac590d9217cd9216cd96cff0d,0x2959d9969cb97cd9b15c2aa6dce597b5,0x9aa0e50d29baacd9f8ac90d16ac2a7b8,0x2a0298caac0a9b0a69b0a195b5900a2,0xaac2aeaac59a90a00290292e0290a69c,0x5e01bac009ac0bac60ac60b69c0c97cf,0x2bac19acee9c70ac0295b5c8b60dcaac,0x9ac2a2a329c69cd91bac2adaacd93e59,0xbac82dea5c82d0e15c083bac8e02bac2,0xbe09bac82d0087bac56ac80acb91e085,0x6ac90ac0029060d60dfa5ccd0c60d60d,0xdd9f15c11d11dae59abaccd0c60d60d6,0xcd911d11d76aca0ac9982959d99bac11,0x6d251ccbac2abbac8290a90a2e029aba,0xe0ebac039acb0acdbac500b5c2a0c007,0x76d2a0c00080cac2a0c0076dfbac7,0x3b0a1e0294cac2a0c0049ac76d82cac5,0x6ac453d0a005cac2a0a8290025c53d0a,0x1b5c82d0125c07cac0a7e06cac00a0a9,0x2d00acac0aa6acc0ac400088cac0a000,0x96cacd9d94cacd9ebac225c3e59bcac8,0x3b5c31d6e0d9d959acb6ac829d9bcacd,0x9acc6ac02960d570c990c31d5b5c570c,0xd4b790ccace9eb90d679c1e5931d31d6,0xc570cdcac570c990c42fce0859dcac90,0xbaac570c79ac990cd6acd0ac00290990,0x2a04b1919608590193b0a019000290,0x9592a090d2a52a002aa90a0192a2a029,0xed911d11dd91b2ad9d959d931dd959d,0x5e099ace6ac5b0d9879cd90a7cd9325c,0xfcaca9ac2f9cf0ac507b5c8b60decac,0xac01ac500060d60d6b5cdd0c60d60dbe,0xded0c7b5ced0c5e00dacdd0c60d60d07,0xd93e31dd931dd931d31db9ac17ac5060,0xbdabac37fd92bacd90dac37fd9fcac0e,0x65c9ac37f27ac11ac4bd9598031d37fd,0x5b015f9c16000f95c0915b0011355565,0x530028193000201e6798b2902b466629,0xe37c095b000095b00f17c11e5b92e,0x5225552026e6095b00ea157ac119cb95,0xb09093092b3a3bcb3355002266553035,0x909979c091a7cd909425c272c59090b4,0x555b00e86005b0c905d9d9ac87ac04bd,0xa5b01511c9155b011c9500095b001101,0xa1554e050051becac1c9169d9c7a17a7,0x3a09093dac0f9ac31ac2dac63e03a097,0xaac3a3a35717cd93dac3a1dacd90e2b,0x7e05b07a7a8600095b007a1014e5fcac,0x1acb92e06dacfc0c9b5cfc0c00084dac,0x2e09adac4e099dacfc0c0087dac18ac4,0x51ac4b0954bd99dacf0dd9472cf0df0d,0x7a1095b00c9c95e50dacd9f0df0d28ac,0xb000095b00c9c97e55b00e8600095b00,0x7a12e05095b002aacc9bdac865000095,0xc71accdac2900ab5c5b0c007a13a0950,0xe07a1000edac5b0c007a17e0ddac03aa,0xa17a100051eac5b0c004aac18fdac291,0x7a16e02eac01168ac2907a1007a09507,0xac178ac81ac291e07a1000bb5cfc0c00,0xd9ddac1e095eacd94bd94eacfc0c003e,0x95aac88ac595d94eacd92eacd9d91eac,0x909adacc1d2b3a09c1d0e3a570c4bd9d,0x3a1a5b00bd9c17c716cd98572c3a59fd,0xbaacd96aacc1d98ac]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2)) ++ ((s15_d_7_3 ++ s15_d_7_4) ++ (s15_d_7_5 ++ s15_d_7_6)))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append (LevelNA_append s15_l_7_0 (LevelNA_append s15_l_7_1 s15_l_7_2)) (LevelNA_append (LevelNA_append s15_l_7_3 s15_l_7_4) (LevelNA_append s15_l_7_5 s15_l_7_6)))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1595 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 398 [0x24663cf97b84,0x24663cf97b72,0x2d46dcbf64b4,0x3f95aecdfa2f4,0x3896f2cbddd8ab,0x3896f2cbddd273,0x24663d0a66cb,0x24663cfe50f7,0x3896f30442d517,0x39b9a3ff407b8f,0x1b45998fd137,0x2ec8b1f3b941caf,0x24318172892e9af,0x24663cf97bb9,0x24663cf99c04,0x3896f2cbdde69a,0x24664bfa4e9a,0x3896f2cbdde69b,0x245a9ccc827b,0x1b457032d59d,0x3896f2cbddd8c0,0x3896f2cbddd8b9,0x24663cf97b7d,0x3bd18546ab5326,0x2679e7179614,0x53d9dbb7e184f26,0x35ef2f6ab2814,0x2466b5391266,0x3896f2cbddd26a,0x3a1477bd413c46,0x255ba3358d10,0x1530a7662fbe166,0x3896f2cbf5f1a2,0x24663d0a66c2,0x3896f2cbe9dbce,0x24663cfe50ee,0x3896f30442d50e,0x1b45998fd12e,0x1e179a57e71c6,0x24318172892e9a6,0x3896f2cbddd8b4,0x24663cf97b78,0x3896f2cbddd89a,0x24663cf98e06,0x24663cf24dc1,0x24664bfa409c,0x3896f2cbddd89d,0x245a9ccc747d,0x1b457032c79f,0x3897adafb9d562,0x2466b52f6bfc,0x24663cfa3778,0x1769a4b868,0x3897adafb9dd20,0x2466b52f6f10,0x246738b4f91c,0x185de52bac,0x2466b52f6bf8,0x2466b52f6755,0x251580a87141,0x1c00540ec463,0x3896f2cbddd276,0x3896f2cbddd281,0x3897e24407ebf2,0x10c6fddb0660c22,0xaca3d9fa9c82,0xaca9b90bd594,0x6f0b7b7be4,0x3a1477bd413c42,0x255b9bbb3a02,0x255ba3358d0c,0x1530a7662fbe162,0x3896f2cbf5f19e,0x24663d0a66be,0x3896f2cbe9dbca,0x245a9cd877aa,0x24663cfe50ea,0x17622e837a,0x3896f30442d50a,0x245ad53170ea,0x39b9a3ff407b82,0x1b45998fd12a,0x2ec8b1f3b941ca2,0x24318172892e9a2,0x1747b86c65dd2,0x3896f2cbddd271,0x24663cf97b6d,0x3896f2cbddd262,0x24663cf987ce,0x24663cf24789,0x3896f2cbddd264,0x24664bfa3a64,0x3896f2cbddd265,0x245a9ccc6e45,0x1b457032c167,0x3a1477bd414bc6,0x255ba33597e6,0x3a1477bd414400,0x255ba3359020,0x24663cf9eb4a,0x255ba335f84a,0x1769a46c3a,0x24663e5f3954]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 1595) (nx := s15_x_7) (decHints s15_P 4481 [0xd122d5e42fb21222d22d4484db45444,0x9a3d164d50d4493d24423d150dd2d395,0x2fb212e4d41d4435d844db43b44474d3,0x8d5d4494d244c3d1863d39b3d141d5e4,0x4455442042265b955252224d3d3904d1,0x5002422558555000295055524b9545d5,0x57d42e5d4cb791b79792792e2409091e,0xe792b7998d797937d79867d1b8448442,0xb982b422d41e79888a8d2422579301c1,0x2626399b8d1b9b9242592e4d2929222d,0x121b922b4148814d22ddd23e8d28c8d2,0x6d121262260bd319950d1b9b92428252,0x443b1e4293b1e4edd1f8d221231bd121,0x50d132e42fb212c8dfdd4644e5d44404,0x3909d14bd50d443bd24477d150d2bd39,0x8d19d464457d44451e4044445d2e45bd,0x449d1839d3926d129d33e42fb216d12d,0x95129120241436d3979d1869d4459d24,0x187d150d399b5d112b4141611b5d67d5,0x829292450d45b3d2950d89d197d1146d,0xd150d03d2b450d426d50d632fa91922f,0x9956d50d0ed50d03d899d337d9950d50,0x944dbb020d63d392950dd2d3937d391a,0xbd3937d999920d1bd50de8d37d37d999,0x65d20d66d3950d87d37d999939d8b992,0x4791a084d2950d888bd50d37d9944d99,0x1ed31337d2b43436bd50d61e32929243,0x355243479cb385c3d023d33a9d50d1b3,0xd1b3d7d3139bd37d2b4343338b77d62e,0x3e2421e4db444243b4246442b44338e7,0xd18abd44222b4d7d13b66d3999d125e4,0x94d22293d2262626b9266b9223ed39bb,0x365daa0c3b46d1e259d223bd222ba222,0xd2250d3b4294ed388808d1e2b963aa0c,0xd64d50d0a18d350d995ed1b9b9aa4650,0xbd50daa50d14da919a8d590d5d292950,0xaa2babd50d8bd2b50d50d97daa69daa4,0x50db9d50d0eaa8a50d29f6b2950d8cbd,0x4d8af8d0eaa55d5b2b0a08a47d0a8c9d,0x86d8a2ed0ab9aae7dd4d1eaa7bdaa8ad,0xedb9b914639f221445a6dd4d8d9daaaa,0x79d111c911eaa4d0955104d110132b17,0x18251c1513bd9d109f1f7d13b0ed1ea1,0xd0eeaf2dc90910c9a3d11a5d19edea11,0x1b910bc7da5deaea1ea09d1c9a5dc9f5,0x1e31a99cb3dbda5d5bcbdea119fc9bbd,0x330900dd3d395900d74d8b8399651c38,0x9fb33b89d9936d8b995bd9b3edd306d8,0xd21935900b2b1b5b6ed72d994ed33ed3,0x88d51c22d8869f50d219951c3959f122,0xad0197a152f389f59249f88261c22d88,0xd1a1b91418888888888ced00862f83d0,0xd1038d1d6d83d001000cd7a1fbd798ee,0xe6d02cd188a9f10101ad83d007a101c,0x6290190019090ad0191959f58d83df6d,0xa2f19193590029002581c0481c1e0,0x541e500009096529554cd50019b8db2f,0xfd19558555000295055050909b95b9f,0x5d3191962f49951c09091e500c9fda0c,0x93e81c3293291931928c81c196291e31,0x191c49cb792b79cb3cb5e3e9f19d9f31,0x97915d7959391c1b840e9b49291c4949,0x88591ceb491b33579f9f1e79cb7915d7,0x334e29222c2f20e293e6330bed221e79,0x91fd29f2f10cd33e2f029292266d2f19,0x3e3d829292fd0cd2e4d3094cd5191212,0x350228888886a1c33888882ad06063fd,0xf360028196330290653f62006301e623,0x29600021e0c60220020031e0c000269,0x9d6d228fd3061e07fd21af196330330,0xfd32962919319623ad1931e6791a6b19,0x95b44aedb9b95b4422d6363f19281969,0x6cd0292919c8d73fa9622d0bbb01b9b,0x3f2922d882af292922d59083f2929359,0xf19aed191c8595900ebcedb95b4aed8a,0x19083e29d3f5908c3f859002ad0e293a,0xaf5b4449ff3f5968d0292988bfd19e3f,0xd8d814f6e4d0b9951b9b922d44c51c85,0x2083f24f36af82929cfd6cd04fd0222d,0x75d86d1c488800f22d8888dfd22de2d0,0x2d0085cd0c2f0888af4bc81c093b50eb,0xaf0bafe2d008aafe2d9af08cd20f3ade,0xd7a130fe2d74f07e1c088888daf0e2dc,0xd05fd29290060cd391c59052e0f2f00c,0x51c50f02908884f1e2935902928cd06c,0x85919e8d00ebebd15d197b599919d2dd,0x90590bafdfd0e2915d59000af0e2915d,0xf0292915d59a4f4b0c94f19faf0b292,0x9330caf34f0e295e31a30d61c19e51c6,0x92933b4f00bfea0c334ad0b2929330e2,0x63e35536f1c35f1c79cb38509923d2,0x1933005ad39f1c302903028f1c37f1c3,0x9cb19f61c19061c359019681920b2929,0x9f8f40b296a1987ad196ad0e19daf2e1,0xf0e19ddd792bf6b1958ff1c1961bf1bb,0x2e1cefd197b2af19f9d1af196a1c6ad2,0x99f1cf9d4ad19fafcb1984ff8ff9df8f,0x29296f4ff9d88d4f19c4ff8f9ad0b291,0x196366fd1e623319fed2236062966626,0xcd629196626296a19370f19219319eaf,0xd33ba3b0c0fd19db72f2293d161c360a,0xc3394f3b0c1978d23b0c264fffd27b7c,0x2db923bf388aad1980f29ad0b29633b0,0xd3b4bdb28d22d222d22d222d22d22242,0xb6dda40f2b6d7fd213fda2249d9f99b6,0x805fda80f26b6ad2925adb6d0bfdaa4f,0x64d261c15f35e2960e2962929dadb6d8,0x590023f1914d591c8595900db82faa19,0xaad19d4f0b29290594a0c5907e1c00f8,0x20060004bf190505a0f5925f005f4a0c,0xa1c00691c09550f6d099f7a13029022d,0x50ccd02b5b502c042d2e074f044f1e0b,0x8da3d361c7bf000b12c88d06bf00835f,0x5b63f42d0e2f088df5d5be9f0942d2b8,0xd3b0b8b7ad290b4f060f42d88d42d08b,0x2c33593337b3bcb3d12c42d25f0cad88,0x6d092bdbded996a0c74d79f593598e1,0x950f6a0c30f9cd598b9b8fd343f59333,0x224b0ba0f59dad6a0c3bf38b8ad2935,0xf0600b0f026022c620636606621e329,0xf37b0c000265f30602655f3691d366c,0x603560032e027b0c29bf08bf0602200d,0x96644662b4b22c3000600bbf28abf330,0x424441e2b84db45444298b9296262292,0x2964d22c3c22c0293b1e426382e29244,0x22c6382e29242e22c48b929636022c29,0x8bf02022262232c3132c02929032c4f,0xb0c22b922b4242033332c82929242429,0x28632c0202532c22e0d5b25cbf0202b,0xb0c02e22c041e02bb0c29bf0b0f00c2f,0x88ebf20002e0d5b0052dbf5e0832c69b,0x66c0f06641d0292962d32cbb0c000200,0xe2925922dbf0cbf0b92e22c0400e2963,0x2c31e02929f32c2e32c633590cb31a08,0x82e2925928142c0e29636c0f29296204,0x26a2be6642c3542c02929442c2342c63,0x3be32c6636a3196a222ebf266f22c626,0xb93e23375f7666a19222963366eb31e6,0x32c22a9dadaa9da222bbf2da4e242b92,0x8922daa922292ca3e0c22fad5b1e23bf,0xe2f0c9c91e0a42c056e0942c3e0cfbf,0xd5b2e0c9cb0c00132c0c22c1e0c9cb0c,0xb5e3b42ccb0c1e0fbfc975f2b29000c2,0x2c3d22c30e593b22c3593e31a3c42c3c,0x33293334b042c33595900d5b632c3323,0xd21d42c315b01b42cd9335959942c00d,0xcf17aecd1e1265f7a8f42c11e42c141,0x12cf0111752c31821652c11cf195f118,0x5f1f52c118d52c1c52c1110b5f08a5f1,0x61fd02fd88262c592cf01a9e42c4cf1c,0x962c00862c0762c2662c01562c011e0,0x9f42cd62c00088a62c0391d5b05c0f00,0x1d272c2131888e62c63e391d318ba5f4,0x52c13388572c3472c335133313372c39,0x7cf1332dd33d0f3e3d310b6b3cf14b10,0x282c3acf133138888cf131188a72c17a,0xcbcb30ecb3cb3e3782c3682c188382c1,0xa82c1b840e9b499b49982c4949882c49,0x991d0e7991d792b79b82c0e7991d7909,0xc33fd30bd1e79e82c098ccf491b33cb7,0x888492c9b49498292c498092ccb33f82,0x30022f92c798888fcf49992c379ecf79,0xc63530605061df6250a2c5206360621e,0x2c62623a2c23e63330b5f223650262a2,0x5f0226687a2c66636a2c365a2c62264a,0x5655520962e52002dd35b000213366d,0x59d6d22093565500ba2c2aa2c1655530,0xb2c91dfa2c628da2c22df31e679cb37b,0x4b2ca914416382b2c261b2c666133360,0xd15b2c161092c4b199292911b9b91441,0x18e5f141d104df110230953df1102041,0x929562c038d1db2c141cb2c1f5f115df,0xd03a2c0002ad8eb2c17bdb9be62c5912,0xd01001f07d06dd0f0f10880c2c12df07,0x4417df07dcc2c011f0ac2c1887c2c17d,0xa18df161292c4b1bb01b9b91441b9b91,0x180d2c17a0941d5201fc2c315b015207,0x2ecd1b9b941d115d2c121f119df12d2c,0x41d216d26d2c6219bf62c1762c1b941d,0xf1ad2c388d2c17d2c3df1280d8bf24fd,0xc1cdf2dd2c18adf80d41d280d141d24d,0x95b001cd1b9141edf80d80e2c41d2fd2,0xa2c0950a2c5005cd83e2c18bcb9b6cf0,0xd5b09e2c0926f57e2c085e2c5b06df1d,0x2c090f2c5fe2c0ee2c188fdf1ae2c580,0xf2cecd9b172c80dabc52cb92f2cecd1f,0xc80d6f2c5dd5f2cea2c80d4bb0f03f83,0xf0111303c80d8888888889f2c80d87f2,0x6df0151e0618ba82c1829290029290f2,0x11146f0001403c10105035b07e2c0102,0xfd06017a19b272c129962c012929c0f0,0x17a106dd105dd603c3df1fa2c33f005,0xfd03c0c03c0b03c188803c10703c33f3,0x5561fd550dcf099cf8290a9b3de03c33,0x8013c591d09550505f03c5126f50d2c0,0xc91d313c91d1a0999c6d63d0cf095508,0xaf91d91d09c6d1bd2901add52c413,0xd05b0ebcb8b1d2c0bbe5f91d5b06a2c0,0xa13c091d09913cc6d888513c0703c091,0x329293c13c3179cb38b2909984db13c0,0x3c5e13c3033002d13c31af2c0bdf062e,0x63355379cb31a0099c3d3300023c3f1,0x3c3223c35500505123c5135ae2c52d2c,0xbb9b2c658e31a30e52c0c0c85f535032,0x338723c5623c3391d35523c3423c1e30,0x916610b23c215513533a23c0923c0c0c,0x2c1e17a2cabfbb472c11a62c111391d0,0xcb9141588e23c1d23c13b723c513c1bf,0x1c7a1fb11a1a433c32d6333c12918133,0xc17a7c2c11b2c32d0b4b2a2c14b55f7a,0x223c17b613c32d6b803c17a11fbcbdd2,0x556b33c32d41f188733c18533c41d14b,0x2c631e66fd621e319fed223656660626,0x2658e33c3876f2533c3cbabfbce2c28c,0x2c48df52c2294d95f365e33c660043c6,0xdb9b9df2db5df992c3282c3ba24d6ab6,0x41d63324d3813c24d5b4b403c224d2fb,0x141d22241b92643c38888143c28bc23c,0xf49cb572c2b1dac62c2cd11241d141d2,0x13c85d5bb03c1285dba2c22bbf213ffc,0x943c184b143c2733c141d24b323c15b9,0x3c50041d20060008b43c02902996f85d,0xb482c829290e6d0c5fa9d5de43c300d4,0xd03c00103c00e2c011f0f5f2e023fdb6,0x8053c29051f03b8b833c00a13ce1d00,0xab2d47d1cf8c6f0b6f00a6fb2d0253c0,0x2ce1d0d5f0b2df8ddb6bdb672c59e1da,0xc41d0a23c0e1d0be1d0203ccbbb21f2b,0x555665853ce1de6f086fb2d5b1babd23,0xc5105550d92c0915b0011350541d2556,0x3c561556953c15b01443c155b05050f2,0x5b00f6d1ea104d130950c53c5b53c1a5,0xb0cc2c13dd5b00ba1c7a1eb6bdb1dd09,0x9e6f0943c16b1b41f141d50b13c097a5,0x93309e53c3093331a91d1a09cb3d53c0,0x43f3edd59d62c58d4cf9912fd3d652c0,0x9303cdbbb5d2c12ffbcb2c0933b22c3,0x7b3b96f12f643c3bbe23c41d3097b46f,0xb4242022309662424500202262d53c09,0x28063c2002f53c22bb029024e0cb922,0xe04a4e0c02263c041e024e0c03a2c020,0x2663c4e0c021e088363c202593e02921,0x209b952b454552033763c5b00520226,0x950a2c52002963c095502863c25bb05,0x63c25509555000550555a63c095b0002,0xb44462622626644662b409091e50088b,0x3e63c095024445444244484db4542b43,0x6656660666f6f3073c5f63c01e426509,0x665500221e6365530366065522555202,0x9502452b42263c46361b1df653f6433,0x2773c3673c517f0473c4373c6509307f,0x200b92263c0406365a2c0660662906,0x3c2873c6503300550cb31a0552902095,0xa73c3051e097]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 398 [0x198ca61b0c650,0xdf198e18e64d4,0x255ba3358d08,0x255ba3358865,0x255ba33f3370,0x255b9bbb3a01,0x24663cf97c83,0x198ca61962b43,0x1530a7662fbf0e6,0xda13980c40d6,0x1530a7662fbe920,0xda13980c3910,0x24663cfa78c4,0x1530a7663202780,0x1530b315d52f664,0x1530a7663772b10,0x24663d74c510,0x174f0660aaa14,0x1530a770c0ba74c,0x2466e609414c,0xda13980c35f8,0xda13980c3155,0x1530a7662fbe160,0xda139815dc60,0x1530a7662fbe161,0xda139091e2f1,0x24663cf97bc9,0x3896f347e6a97e,0x24663d494348,0x24663cf9943a,0x3c50adb712d6e6,0x26cbb1582af4,0x34144a34514c5a6,0x217f8b10ed894,0x24663cfe606e,0x3896f30442e48e,0x1b45998fe0ae,0x24318172892f926,0x3896f2cbf5f19a,0x24663cf98aea,0x24663cf97b71,0x24664c12599c,0x3896f2cbf5f19d,0x245a9ce48d7d,0x1b45704ae09f,0x24663d0a66e0,0x24663d494e2a,0x24663d0a7f96,0x1769a4152a,0x26cbb15835d6,0x217f8b10ee376,0x24663d1dcc62,0x118aad6dd2,0x1747b8e40bbb6,0x24663d0a66ba,0x1769a40bda,0x24663d0a66cd,0x1769a3fc61,0x1769be92bc,0x24663d0a66bd,0x17623a994d,0x118aa3b33f,0x3896f30bc6d638,0x24663d229708,0x38980551915810,0xf0320702908b60,0x9a7980c74a80,0x9a7f5fd87bd4,0x635c4dafc4,0x3896f30442dcc8,0x39b9a3ff408340,0x1b45998fd8e8,0x2ec8b1f3b942460,0x24318172892f160,0x3896f2cbe9dbc6,0x24663cf98324,0x24663cf97b67,0x3896f2cbe9dbc8,0x24664c0643c8,0x3896f2cbe9dbc9,0x245a9cd877a9,0x1b45703ecacb,0x24663cfe50fa,0x24663d229a24,0x24663cfe69c2,0x2466ed8d3dd8,0x9a7f5fd87ef0,0x635c4db2e0,0x24663d1dc49c,0x252137509380,0x118aad660c,0x1e179a574ce70,0x1747b8e40b3f0,0x24663cfe50e6,0x1769a40414,0x24663cfe50ef,0x1769a3fc57,0x24663cfe50e8,0x1769b27ce8,0x24663cfe50e9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 1595) (nx := s15_x_7) (decHints s15_P 4431 [0x307f0e63c4e0095b06a2c0300309320d,0x31e00909c73c20d27f32932e031a0008,0x67907955b96d73c64679795552026e60,0xb63c22363c2de6797955002266552960,0x63633327f366873c81972266373c6262,0x22242b92b96e23366f73c7e73c19221e,0xac73c4c0c22973c2898922ba2c2227fd,0xcca22bdd89083c892262225b2ca4c0cc,0x63c1e0195c0c0d5f0198a2e0296e0283,0x3c8ae73c196000590008a5c0c0017f0f,0x3c5000095b000c9c9be561f5c0c1e008,0xf73c865550950005505090955673c507,0x65b656629666b9b94e609095500bddc9,0x21e65530355225552026665666066679,0xd4b063c093338fd3331a3cb9e355002,0xd336333a73c3090933773c3f6f30e090,0x91a0971f5b2226233090961fd9283c00,0x9683c12db922b42427b247f226624247,0x922df2192a83c2498883c2783c221492,0xd59598f83c24e83c495988b83c5912d5,0x5988593c2028857f498292193cfb4912,0x497b5971f5b1e262b93c212d4988893c,0x3ce0db922b42427b22247f662424799b,0x3ad21a3c249881f267f25d93c217b2c9,0x4a3c6b0977fc83c2a3c09e0d828da2c2,0xaa3c6b5b0288a3c49e0d090986a3c248,0xb45b3c2e0d4997f098888fa3c2528888,0x185e4842b454443b4446262626645b62,0x979a1f187b3c1e426bb997937d996b3c,0xa3c093c2c83ca7f71f5925dfa2c6d6d4,0xdb3c25d09596608bb3c17979e91a7a17,0xe598195c3c25d8888b7f58eb3c1e929,0x9092959590959196b3c27c3c596c3c09,0x9599c3c0b296298c3c83b791a7b5950,0x6b1909bb3c628a3c192279665b885959,0x2679bc3c1919266ac3c79666794b791a,0x3cb924cc3c615d360b2c68195b629196,0x15d59519cb3cdc3c9b7b2bbc93c29b68,0x6ec3c793b797915d5959db3c79791a1a,0xb4e315d79882d3c591d3c190d3c2fc3c,0xc798be93e9b49aa3c494957f4979cb3c,0xb33797d3c2e796d3c79795d3c7979ec3,0xc222393c79665b61e79e7f09d7fe9491,0x63e795b6ac3c91deb3c59bb3c620bba3,0xc1636615b641d169fd6267988ad3c21e,0xdd3ccb3c19b7b20bdbd93c1b92412493,0x97d3c79ecf791a097991d0909fb3c129,0x3e3c092e3c188fd3c2ed3c6796d3c790,0x626222fa3c22593c25b1e65b4e691d79,0x225b666ed3c633366fc3c63eb319b7f6,0xd996bb1f5b3e242b98e26633884e3c19,0xe3c221a222fd3c2490b5b220d3c249fa,0xb7979591a0959225959659220b998887,0x93b2b3c59893c59883c0e59196682982,0xe3ce9298292d3c8595913d0e593c3c1,0x959de3c59ce3c5b598598592b7e3c190,0x5913d59192b2c198afe3c0b2959ee3c5,0xbd7f13d59aa1991f8a13d598a3b3c81f,0x1913d5986b8e3c8a4e3c197b590195b0,0x66095095791a1a095982209096092f3c,0x3c0909c1f7a10997f095b993c0e093dd,0x95b2b5e3c50955bcd3c09e7f0e5b03d,0x50909c2d095f3c094f3cc909c9093f3c,0x9c9fb983c09c2d09c963fc9c96f3cc9,0xa5b0c97bbc3cc2dc2d09eac9a1fc9c2d,0x65b667f3cc9c2d094b8ae3cc96e3cc91,0x3c22b93c26795e67966566629666b966,0x3c1922665b61e790b79195c3c797925b,0x4b92b93b42934a941a923e479792b82f,0x689f3ca92442a925b28f3c128b924242,0xbf3c4b96296291e65b2c6673f66fdd46,0xf3c665b6668df3c66296b96242cf3c42,0x464443388104c19662466333004c319f,0x444404c844db471f3903df106cdb5d44,0x4c01e4808f010504c3900b5d44404440,0x29044404a91e421a94a9438f3928f080,0x4c00044b04c0bbb08b90a94b90b93b4,0x2953b45544004090965d04c55500a94c,0x3d48e04c558555000295b95505094b95,0x444494491e4a9426b4943409091e5000,0xca944014c4b1498b9a9cb49b93b4db49,0x99214c49912d46cb30ecb3e344949114,0xb797912d7959314c1b792b793b479844,0xe7988514ceb49433579414c1e79cb791,0x44447f3904df1083f814c444cf3c4441,0x14c1e43b1e4214c44451e43b43b4914c,0x9024c0f14c01e48d14c010c14c39008a,0xc590500b902b404121b5d1ff3c1124c3,0x24c0edb0b99b5d5900298b902b404314,0x44d992bd39004ca9d2d39324c0290112,0xbb00504c3912da91abb0e5f0e2912d99,0x8424c29290bb099c14c390e2912d9959,0x77d323d724c0292912d9944d99624ca9,0x9955494494799b498502824c499b2c49,0x8924cbb02900cb492b4494c5d1edb00b,0x202292b9b92442b24ca9264649db0049,0x81d25df27cdb0d223bd2262693df927b,0x8d24c26b424c281d2d14c223ba6b08f2,0xf9434c2334c26a2b0d2234c28034c628,0xb0d2e14cb0db0d223014cbaf92b2b18f,0x924c81d6a524c81d6a224cb0d281db0d,0x4a34c4934c81d88cdd8b0d2534cbbb92,0x3c1a993faa2e4db444b34c42b443b446,0x624c39a91aa444aa444aa1e4783c39f5,0xd34c39c34c1aaa9447bc24c2b448f1a9,0x4bdaa104ca964d0a2e8b9b91e8b91e29,0x514ca9595900804c0a883c590f5faaa9,0xaa97bd24cb929059aaa9595900f14caa,0x440044ca9044520f34c59e34c0aaa9a,0xc0955028f0101ea1204c10b99290b9b9,0x44c011734c01000ea1000024c0100614,0x9d18b9f3ca3d11000ea100244c150101,0xd10ea04b114c091983ca0d0a3feaea0,0xc0ea1c34c18be24cb900724ca0deaeaa,0x9599912d991a999b0b9949344ca0de34,0xf72d995bd9b3af3c74d8b990b99444c4,0x24c3959994b090b38f39063ccb2c59b3,0x2d99d34c398bf24ceb9959324c72d991,0x744c4644c4544c44404440b0bf34c597,0x4c3950d1844c2e4a83c39163c150daed,0x9e44c1d44c50d448b44c44a44c150d94,0xc429b28eb2c23af19744c4644c4f44c3,0x83c2cbfb02888154c292b919a94a9054,0x854c4754c24a7c0c19654c7c0c1958ff,0x54c444e54c444d54c4a88a54c19954c2,0xc4440448f54c1e4b83c3900c2c10c3f0,0x664c0564c01e48364c010264c3900164,0x964c4c83c92d086df08cd864c4764c39,0xf0f64c0e64c48c64c092d0b64c92d008,0x44d83c7e0c00274c2e0a94174c92d68,0xc3e0574c4878f00593e0290b91e0a94,0x74c6b49cb4af0f59d3fa9844c4674c7e,0x94912d5959874c4b44a9164c4f83c497,0x4c4b74cfb049a74c39974c498db49b9a,0x90038d058f1084c4912d4988d74c59c7,0x74c591e0b90914c040093c5906dd0292,0xc5900292900384c1888f003e29005908,0xb264c12d59001f0e2912d59bb944c484,0x44c98f0292912d59888584c292905907,0xc49591e049a84c057f495907dd0004aa,0xb8f4a5900dbdb00db2e049b84c040974,0x4c22919194c28f84c4204912ddb1e088,0xc6a2bfd19754c28b44c494c4a5920829,0x4a81d5b7b364c593c281d4a363c288c2,0x88794c198594c4a81d19584c81d1988f,0x1d5b7b464c0a4c81d8e94c6a888c8f4a,0x4cb91a4cb8f81d6a684c81d6a5bb74c8,0x4c4b92b1e48a4c47a4c81d88f1f6a82a,0x44693c39463c1a94af854c2e44b4449a,0xbb6bd84c1a9784c39a91c74c444574c4,0xd48ea4cb9aaaa48ca4c39ba4c1aa4ca9,0x4dda384c793c54d563cac2cda3c1c454,0x4d88e8fdabb694c2b4e84c54dda884c5,0x4c893c59011fbbd44c2e8b91e293b4c5,0x2f04b4bbb794cb929059d74c5908b56,0x4c0002900087b4c00406b4c0005b4c59,0x68f0664c0993ca0d00cc2c000b54c19b,0xca0d001b4c1bb894c00a0d5e0e74c100,0xd068dcbe44ceb4c0008cb4c0bb4c0ab4,0xb3bbb994cb90098fa0df74ca0da93ca0,0x2d590c4c595912d5912dfb4ca0d02f05,0x9cb3b8b764c663c7df59f3fcbf44c591,0x214f23e43b3b5b4c595b3bbbc8fb9595,0x221c4c242424b922b44433445b46d2c1,0x1c6619d466883c4c24422c4c2995b9b9,0x426c4c42814c4b9645d641e68df6669c,0xc4c3198c4c665b666b9b9662967c4c62,0x4ccfd03d45b43388ac4c196624663339,0x3d404b902b44404448ec4c2e47d2c2dc,0x494341d4c000440d4c49e0dbb05b9000,0xc5d491e4494491e4ec4c426b49398d2c,0xd4c442d4c5cb4b1496b4939cb492b444,0x763c9d2c1332c6afc5d4443444494983,0xd4c1c5d444c5d44c5d444fc4c4444939,0x49bd4c189d4c1e487d4c4b1496d4c395,0x99e0d499a14c46cb30ecb3cb4e34cd4c,0x4c0e79e0d7909dd4c1b79e0d8440e844,0x98fd4c49433cb791b0e79e0d792b79ed,0x14c4cb339bfc2c324f329d41e791e4c0,0x379c5d798884e4c793e4c4492e4c449b,0x1217a18c4c1de4c798889e4cc5d48e4c,0xb902b4045bdd4c18292900b982b404,0xd19b3dfe4c00011ee4c0500b997a0950,0x55005e4c095d4c829050f4c0d2c03d26,0x3d81f4c5e0d99550500909b952b454,0xfde0d9944d9939d395b2c4c63deb0955,0x504c394f4ce0d3f4c391abb08b1d2c0d,0xe0d0bb099bb099c14c39e0d4b0999290,0xf4c08f4c0e0d9944d997f4c3985f4c00,0x799b498b2902af4cbdf34f496bd384d9,0xbb0cb492b44940e0b99db029db494494,0x4c492d2c4949d3c3d49db00498bf4c50,0x952b454c5d0e4955db0799b491a005df,0x4428005c264654950498ef4c9955005b,0x259d2262694df927b2205c52202b9b92,0x337d4cba1908f230d29b9df22ffdb0d2,0x28705c6288405c2cb5f4c230d222d14c,0xd4c18ff9d05c28b05c2a05c2b0d2905c,0xd22b0d2e14cb0d8e4c34b2d4cbaf96a0,0x4c30d3b6f4c30d1bee4cb0d230db0db0,0x5c4315c30d888f05cb0d2e05cbbb92ef,0x7afea2e41adb442b443b4515c1e46441,0xa444ea1e4ea44467f39863cfd2c1532c,0x5c449b305c2b4ff4c13b7f4c392f4c1e,0x9b904408915c03b42920815c39ea1861,0xa0e2c000faa69d19d5db15cdb09950b,0x10d2e0f14c0aa8b4b9d4c829290804c0,0xd15c0c15c0aa5bf05c08f4c10d000aa,0x5b3c4c47d0a8025c000aaaa008e15c29,0xb5b3d4c2b0a81f10d0bb21faaaa7bdaa,0xc0aab405cb90010daaaa10daa0aa08b4,0xb95445b9b9525325c10d225c0aaaa715,0x5500be4c0915b00517a1bc4c149505b9,0x5b9ea11425c55b011115c55b05009095,0xfea7a79d16b4c4c04d109505b9b9ea15,0x4c19b4b5b4d4c095b0028f10a3c5b044,0x1ea1bb505cb9509f4c09ea7a095b0002,0x991ae0d1a999b0b9949525c09225c0ea,0xd9b35c4cd3d8b990b99625c6b0999e0d,0x91d4c38feb09bb5d2c632c9cd72d9936,0x605ceb4b09fe4c09999972d99124c395,0x1e40444525c095bc15c72d99815c39bb,0x39963cecd1732c8afa25c4925c48725c,0xc44035c18e25c39d25c18b25c3e41a3c,0xa25c4925c4635c39535c18335c448135,0x5c6948735c42692eb4e2ceb3e2c2854f,0xd8e35c6a3c23b6952b9b98c35c028893,0x8888345c2245c4145c26927d69045c27,0x3905f2c1020f735c444945c444845c69,0xe45c39008c45c1e40448a45c1e42a3c,0x835c4355c39255c0155c01e48f45c01,0x555c404477fe80c06f2c000455c009af,0xc3e0955c48755c1e0e0d5b0050b94e08,0xd09097f2c5e2c69aaf69b25c4a55ce80,0xc09447bc45c46a3c49b55c394a3c49e0,0x49e0d5b049e55c39d55c49e0d0909c55,0x49465c0988165c4065c695494b39f55c,0x8f2c6e2c832ced1cbbc25c4565c49e0d,0x8dbf55c88888865c7bd45c48665ca63c,0x3c0957e2c2e01cd0e35c1888888075c4,0x505005b0abc55c5b1e0b90914c0407a,0xf35cd25ca75c5b051e0975c18775c51e,0x505965c095b000090955b75c5526f500,0x25c09091e500888c75c55e0d092e5000,0x5c085ce0d5b0eb9e2c0bafe0d09045ce,0x585c0e0d09888185c00e0d05b0b64ce4,0x9785c06b5b0af2c00caf069f25c685c0,0xb00db05b2e049885c040d55c6b5b1e04,0x2c50069035c049e0ddb1e088985c695d,0x555f55c6b5b00055c85c5aa3c6b095ae,0xc42550949550088d85c69091e505db00,0xc895c6982795c588495c208295c28095,0x3c2fbde2cfbce2cebf28eaf145c28135,0x65c6930d755cc64cf45cfa3c230d69b6,0x5c6988888995c6930d69185c30d3b7be,0xc30d855cd64c055c7a5c30d8888888f9,0xcb98a5cd85c30d5b285c30d3b7bdb065,0x2b1e41b5c4440b5c4fa5c30d888889a5,0x63cff2c1b32c5e1c245c2e4e0d0944b9,0x5c39e75c1db165c1e4955c4440b3c39c,0xb5c485b5c394b5c187beb9be85c15b38,0x3cee2cc32c6e1c49b5cd1db9eaea487,0x5cd1d5b485cd1d4b975c1b3cd1dd63c0,0x40fb5c000eb5cd1d888ebeba95c2b4f8,0x7e1c0fb335c82c5c1e0500080c5c00,0x265c10d00f64c0155c02b3c10d0103c0,0x5c10d006b5bebb95c1e0585c10d3e0db,0xcfe2cfb435c88c5c00086c5c05c5c04c,0xbc95cb90010ddb365c10d3b3c10d0203,0x55b9b955cc5c555bc5c10dac5c06b5be,0x95b0000909550f2c500645c10955505,0x95b00cb5c1ebd95c550950005505375c,0]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := decSt W_tab 398 [0x17622e8379,0x118a979d6b,0x3896f30442d525,0x246c01bccb6c,0x3896f30442ede2,0x24663d1dd5b6,0xe03c33ac1be94,0x2521377e7cf0,0x1b4599b41748,0x3896f30442d506,0x24663d1dc184,0x24663d1dbce1,0x24663cf97bc0,0x2466845f3d08,0x245ad53170e9,0x1b45a897c40b,0x24663cf97bae,0x24663cf9d0dc,0x1769a451cc,0x39b9a3ff407b7e,0x252137509068,0x252137508bc5,0x25212fd63d61,0x13df6a3956a83,0x1b45998fd126,0x118aad62f4,0x118aad5e51,0x11c2f096a8,0x1b45998fd129,0x613c2ca89,0x24663cf97bf2,0x24663cfa5058,0x1769a4d148,0x2468f7e172a4,0x1e179a574cb58,0x1e179a574c6b5,0x1e1799dfa7851,0x24663cf97bce,0x24663cf9ecd8,0x1747b8e411da8,0x1769a46dc8,0x24663e388d14,0x1747b8e40b0d8,0x1747b8e40ac35,0x1747b8e4a5740,0x1747b86c65dd1,0x24663cf97ce4,0x24663cf97bb8,0x24663cf97b8a,0x38992f44a1257e,0x24663cf97b97,0x39b08ed2a6ce9e,0x251b5fb9aa54,0x1ea8ed20e7834,0x24663cf24151,0x3896f2cbddcc2c,0x24664bfa342c,0x3896f2cbddcc2d,0x245a9ccc680d,0x1b457032bb2f,0x24663cf981f0,0x24663cf981c2,0x2467ad329368,0x24663cf981cf,0x251b5fb9aa58,0x1ea8ed20e7838,0x24663cf97b5e,0x1769a4028d,0x24663cf98198,0x1769adad98,0x24663cf98199,0x176229b429,0x118a92ce1b,0x24663cf24c2e,0x1769a6782e,0x24663cf24c2f,0x1762227ebf,0x118a8b98b1,0x24663cf9fc64,0x25f38888eaa4,0x119a7d03ff014,0xb5268e44a4,0x245a9ccc6b29,0x1b457032be4b,0x24664cc2cb80,0x176a78afb0,0x25f388929110,0x119a7d0499680,0xb52697eb10,0x24664bfa3749,0x17712a69d9,0x11999383cb,0x24663cf97b92,0x3896f2cc7fb741,0x24663cf9e384,0x24663cf97be2,0x24663d80d641,0x24663cf97bbe]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelNA s15_T 8 s15_d_8_2 := levelStepA_fast (nl := 1595) (nx := s15_x_7) (decHints s15_P 4225 [0xf5b074f745c535c09505b9eaea8dc5c5,0xe95cb950685c09eb465c5b068f255c97,0xde0d09e0d09e0dfc5c09ac5c07b4beb,0x303c1f2cd32c30f845c635c0e090d5ce,0x4bebf95cb90909a75ca55c174c355c09,0xd5c01011e081d5c15911fc5c095b4b7b,0x666066606665d5c00014d5c11e010003,0x2966303002960622202b966d5c646202,0x17a17d5c133006600226633665b66629,0xd5c00011ad5c1e017a14e088d5c15910,0x8dd5c1a7f3d0c0603c2e03d5c0cd5c1b,0xb4e32e5c3d0c3e01e5c18fd5c7e092d0,0x1b793e5c841e9bdb049db0496cb31ec,0x491b33cb792b7979079cb79079790790,0x80e29555000098292955007a11e791e0,0x98292955006e5c184e5c0e295550009,0x4c00703c00e2925d59001ad0b50c87d,0x5c0e292e01a1e00e2925d59bb0b64c05,0x5c6167a100292925d59009e5cb50c87e,0xfedfcd46dde5c5905ce5c129be5c00ae,0x7f4d0c74b403c903c6a78d67648d4d5c,0xb1b4e5c193ba775c88f2c64cfd5c08fb,0xc8f5c77f5c6a85f5c764f5cfcd888885,0x284c224c87d64c0e5c18fad5c9f5c4d0,0x5c6a6a37ba4d0cfcd4d0c7875cee4c6a,0xc7bf5cfcd29af5c74d0c6a8e5c4d0c5e,0x9b5db9117aff5c4d0cef5c7df5c6acf5,0x3c1da40f2892cd117a1b5d11b5d7a41b,0x5c5d0c6e5cdadaeb892b1b1f5d0c89b0,0x206c1106cda006c1bbee5c291891da9e,0x901a02900500b9b900406000306c5d0c,0x5c297e07a13e0c7f8e0c0c03c0007a17,0x2950e2954e29406c8e0c1e0006c1bbfe,0x804c03c3c590d03c000e6d0d50c97d0e,0xcbb0f5c29291e0590d50c592e0f64c0,0x10529055291e05005506c591e0106cd5,0x5b07a5b2e068f028f0c1f5b1e0f6d07a,0xd5925d606c5b1e0206c1bb1f5c2952e0,0xe50c89d590959706c597b3b7925d5925,0xe5c38fbd5c097b46f5950f3d958d5d5c,0x95909a75cfe4c59484c324cabd9174c2,0x6c59406cd9306ce50cbb2f5c2959095,0x9197b595541d1fd1e8b95b40b606c095,0x95b75c0f4c0e29859551fd0e291932f7,0x9b06c6d0ca06c19906c19583e296d0c5,0x5951292903d4446444d06c59c06c5292,0x44454441e2b84db4542b4298b9296c3c,0x116c59016c5293b1e48e06c582e2903d,0x6c452b48b9297c3c595f03c2929216c4,0x16c59716c52929616c48416c582e2931,0x19a7d916c8292919819650b2919a9198,0x6cc75c19199e0c8196a06c0e19113c0e,0x6c19a16c3baba19194e5c192416c19e0,0xd16c196a1981970e198c0c19c16c19b1,0xc219516c6af06c6a7d75c1f4c196a6a,0xaba6a6a79e0c196a6a5e5c6a6a8c0c9e,0xe0c6a19f16c76a19e16c8c0c291932bb,0x3db9a903d03da9a903da903da9026c9,0xe0c2a9b06cda89213ca9da03da94a9b9,0xd99dada89ae0ca9dada6e5cdada9c3ca,0xcdaa9126c89daa92ba16c29a949a9fa,0x90955c06c5002d0c0edbe5226cae,0xc29555c2d0955000090955716c5016c5,0x26c3b797e5909095500126c2d0c2bb16,0xe59359d06c5909095959a90c56d7b593,0xc29590959599959816c59116c590e090,0xd426c3595909095959226ca90c2bc16,0x65d20d08626c32919526c3baba1a3992,0xcbaba27f3856f6a394f2beb3baba34d3,0x3b197e5cbaba20d185c5f4c19584c424,0x6c6ad26cbaba34d888926c2bbaba826c,0xbaba34d285c6f4c6a684c524cbaba8e2,0xd9988136c6ababa036c34dabba6a8e5c,0x3cdaa4ffad9944d44d9944d44d0e9944,0xfad996b826c1a99da9e5cfad99c73c91,0x3c13d59e0f8bd292913d4e2988436cda,0xf6b926c8b290590585c8f4c13d590a1,0xa044dbb1e0836c000736c013d59436ce,0x95b00b13c0000909a1db7d290005b01,0x36ca1d6ba26c3e05b000685c09f4c1e0,0x9a1dc7d005b0a36ca1d0936c00009095,0x1d6bb26c1a0098f724cc2d5b060fc2d0,0x53c13c38b0e8fb343736c0c2d09636ca,0x785caf4c0e2b79cb1e30e293379791a3,0x79c36c02929b36c1b1e3cb32e2bcb349,0x2b454448b8b92bcb3312929344464443,0xb1e4d36c3bb992e2b8444494441e2b84,0x48b92bcb33d13c2929344979e36c0293,0x6c02929046c4f36c37982e2b8449885c,0xe2bcb33e13c063c13c029293112d7914,0xa03e298b0e2b9b49db00cb49885c0400,0x5d791e02929346c49246c37979079791,0x6c3d36c3337985cbf4c196a6a3367e32,0x9446cad0c1a333246c1e3eb3196a23f3,0xeb0e99490b99490b990b81e3546c76a1,0x49b36c490b99ca023ca90bfda449cb49,0xc81a994949346c490b9999fad99a9da2,0x9c0ca9d0057e00e0b99646c89daa9446,0x46c0e36c0c2d5b2e0c36c0c2d5b0b4f0,0xc2d5b00646c9c0c546c3a1a05b1e01,0x37d3ccb3791a38541d32936f1c3fb343,0xcb35c85cdf4c49a84c824ccb3cb3553e,0x379946c5846c0746c1b1e3537991d350,0xb42b43b444cb35423c137f1c34446444,0x79e0d995081e4544449444c5d8442b4d,0x95351e34979c46c5b46c01e4a46c3599,0x91e50579079550e79555db04955350e7,0x352b123c38f1c345579795500491b337,0x350979e0d09503e4c8452b449b84c4cb,0xf1c039bde0d79056c5f46c0e46c4d46c,0xcb49b84c0405d3ccb35623c0330636,0x55079791a1a00852900dd9b49500db,0x68e325d79051e0256c49156c35007979,0x3d46c3a46c1e37d85cef4c7b8f924c33,0x56c7356c95d1a33eb333156c33eb3772,0x99990b99490b99490b990b81e3556c74,0x746c0e0b99ca4b323cca5ad449cb49eb,0x999fad994949256c4949fadcb8989249,0x298e00e0b99756c89656c89356c81a9,0xd592e0846c0d7f13d590a23c051de7d0,0x51d456c2a1a0591e0f46c0b46c051d13,0x95b003af7d81e586e50013d5900656c,0x5056c5c46c51d0c095b00055946c5e7f,0xe5095b00756c1d0c556c3a8555050005,0xe795351e3795585529555b9b9554562,0x491b33855795579079550e79555db049,0xe47e67965b6566629666b96679795500,0x33956c1856c5b4466b96333426c31915,0x95c22194c28e67965b65666b96662966,0x8a56c192266296333526c319be5c2222,0x9636043cd56c191e819623601e626338,0x91923eb31919f56c319395c2e56c1921,0x22294c28e67965b629666b93e63066c1,0x6c1166c19221e6333626c3191222495c,0x66ce33c1e6e33c6acd6231e606263326,0x6c19666cce5c28466c28595c2394c633,0x20063541d5665560062388766c233372,0x29505505209b95a66c5455795c5205c5,0x363620931e500b66c2f33c65581e5300,0x40e792895c7b2494c4979cb796679796,0xc0e792b79c66c79790b79916cde5c1b8,0xce242b92cb0e79888e66c7b236579d66,0x2f1d222143c22280f27b222b66c222da,0x888276c62caf1dca826cf1da16cee5c2,0x91968196a1919776c190b29629676cca,0x92919a56c1919a919331919876c19221,0x19243c6a1919aad0e1908de66c5900b2,0x61d19190f5cb95c19794c19d24c1961d,0xb76c196a19d4f0b291985b276c19926c,0xaa8a856c19e76c2a19d76c19c76c4b19,0x76fb1d1986d8af66c2a591904b166c19,0x61d8ac95c405c4e3c1961d2ae73c195b,0x33c1665186c2a8ab376c3b8192a61d8a,0xba19786c228586c668386c966c7286c5,0xc0d09f076c09554b266c1c90b56c7a13,0x505c894c5e3c70df73c7c985b8dd790f,0xc97b9b476c3a70ddbb16c1f5cc98d95c,0xa70d88e86cc98c86cc98a86c41f986c5,0xc9176c3a09c902bc56cc9eac9956cc93,0x24c6e3cc970d3a75fc93b70fc0dc919f,0xb576c86196c3ab26c70dc970dc9994ce,0xed309333593338be31a3cb3296c3a5b2,0x5c605c00dc8ff24c33643c3333bf3334,0x6668b5b5b2b676c0b63c16c2f5c00df9,0x22905c22234c23e62663666396c6666a,0x663388496c19221e6333c26c3193f5c2,0x2d94c266896c666a1e63666796c66626,0x96c19221e6333d26c3196f5c2222a5c2,0x6ad96c6a26a6a367c96c66a662633889,0x6a336a6a196a2be0c23a5ca05c22e96c,0xa190a6c22963be0c33baba0e6a19f96c,0xc1e636666a66626662a6c31a6c76a196,0x3197f5c2224a5c22e94c2663a6c66c96,0x667896c62633884a6c19221e6333e26c,0x887a6c285a5c8b05c2f94c334c363a6c,0xc3f26c9d0c6a7ba6c778f5c729d0c228,0xc7ea6c7da6c7ca6c25633ba9d0c339d0,0x5cd05c20a4c434c366363626fa6c3386,0x2e31b6c33eb3d16c9f5c220b6c32327a,0x629666b96661e388883b6c2796332b6c,0x2663666366c666d56c666267965b6566,0xb6c1922333eb319af5c2228a5c221a4c,0x2b0d2b0db0d2b0db0d222339b6c196c8,0x46c036cf1de16cbf5c3b6c2ca6c20a6c,0x819eb6cf1d888ab6cb92b0d2356cf1d4,0xa6aba19fb6c6a6a19b0d20e6a199ad19,0x6a4b6c197196a19996c19b1d190c6c36,0xf5c6ab1d61d7ba5cf05c6a19f1f6acdd,0xb6cb1d2919761d6a19136c61d0e6a19d,0x6c6a4c6cb1d6a3c6c6a2c6c61d1c6c7a,0x15c5b6c61d7b4a6cb1d496c86c6c6a5c,0x1d298b6cb0d6a456c8bb1d8bb1dca5c0,0xc0dcc6c766fbc6c67ac6c61d8bbbb6cb,0x96cc0d596c3dbba76a7ec6c7b0d2dc6c,0x115c75a4c734c6b6c70dea6c785a6c7a,0x236c70df16c7ef5c7c0dabc0d78da5c8,0x70d8c6c7cb6cc0d5196c556c770d70d7,0x6cc0d696c6d6c70d883d6cc0d888fc6c,0x336cabc0dabc0d6a4ce1f7b6c70d4bb9,0xc70d6b2bdb6cc0dea9b6cb0d7d6c546c,0xfa6c32a6c305d3eb3ba9d6c3eb3338d6,0xd3026cff5c05dfa5c315c05d7a4c934c,0xd6c4daa9b9a97b3b6b2beb6c05d1a3b0,0xcd6c49dada99a9bd6cdadaa92dadaa9a,0xaa905fdaaaa9aaaaa9aaa90eaaa9aaa9,0x436c71d0edaa9106cda7e3c71d899ddd,0x6c71ddd6c89ab6c276c29a98971ddaa9,0x4eaa81e6cda0e6cdafd6cdae8faaaaed,0x76c29aab9aa656c71d8e3c71d083c86f,0x896e6c4cb5c1b915e6c71d83e6cbb6c3,0xa11ea7a17a4b1cb89da18e6c89217e6c,0x19e3c21dbdd89943c189bad17aea10ee,0xc51756c8921d189536c21d126c89206c,0xae6cdb5ceaea9e6c21d3e6c89cb6c476,0x6c21dae3c21dfbfcad4eeaee6c21d888,0xe6c21d5bdd6cdb6c576ceaeab9eaeb63,0xd72d9972d99990b990f6c0b990b9999f,0x226c306c283c96f942cdad72d72d9972,0x9629664b2b5bed6ceb6c676c1a99eb99,0xc20e29665b6661f6c62968b9643e6292,0xd5ed332f6c02929221e6332e29222fb5,0xe290959654f6c53f6c55d43c5292953,0x85550e2951e29529090bb955f6c541e5,0x293309591e52929bd6c53dfb6c876c55,0x499b492c5c490e296cb30ecb3cb33293,0xe793b79798b0e2913d791e81b840e9b,0x29318dcb0e796f6c029db491b335793b,0xb9b49493c5cb15c0e2bcb33e43c2915f,0x7f6c02929cd6c490c6c3795913d8b0e2,0xdcbd86f6c1e0eaea1e02f6cde050cb79,0x60d31d0002f0e34c0be3c31d0025f060,0x31ddd6c60d1c6c976c29000736c31d00,0xe5934e599f6c4e597b597b3b79598f6c,0xd951f5959a0f5911d6ed090e5972d991,0x506c59d94c5cc15c59595b4c59f34c59,0xb8e298f6cd9ed6c11d2c6ca76c290e59,0x959008bf6caa19af6c4b85900253c196,0xb76c0b29290595b5905c5cd15cfe3c85,0xfaaaa4e29ef6c59df6c0fd6c8aa56c19,0xcc76cb929059aa590ff6caace3c590a6,0xb6f053db9d8e29107c59007c0aaaa4c6,0x507c0407c1e0de3c5900307c0207c00,0xe6c53d5c6cd76c2929005900053d590,0x59ee3c0e590c6f2ac9d8e29607c591e0,0x5959aa0e59f4d0e5908c5c025cfe3c0e,0x59707c01e6cf4d6c6c2a292900595900,0x909c5c125c807c590d6ff4d96d5e291e,0x9907c02e6cf4d7c6ce76c2929059f4d5,0x9e0b07c000aaaa1e0a07c2e02909f6c5,0xd00ac5c0225c00f3c31d00e6f060dd9d,0xc31d3e6c60d8c6cf76c500031d060d31,0x60d0df6c0f07c0e07c60d0d07c000c07,0x29060d31d1f3c8b60de9d0b707c0007c,0x13d5959017c31d4e6c60d9c6c086cea0,0x59107c11d59ef6c595913d5913d5913d,0x295911dbc5c325c61f853c11da6d607c,0xb9b955452bc07c5e6c11dac6c186c7b8,0x9091e500073d39f7958565529555,0x386c966c2e500050509095dc5c5425c5,0x11555103505222e5090955007e6c73d,0x11486c55b0505ec5c5100909117c510,0x6b4c2665b641d66296217c6b9649e65b,0x3c5a07c0221e6533836c350225cc5c22,0x5a53c5004484db42b443b44464443395,0x9550044cc6c586c2b455000556e40909,0x90955b53c5001ea4955505552555090,0xc686c5509500055050909317c5ea5000,0x2955b9b95545417c61e5095b00ea1dc6,0x90955500009095c53c5004dd7ed79585,0x955008e6c4ddec6c786c295550001e50,0x90]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_3 : List (List Nat) := decSt W_tab 398 [0x4149a72aca994,0x1b457032bfd9,0x245a9ccc6ce8,0x245a9d6e5321,0x245a9ccc6d38,0x1762b108d1,0x245a9ccc6d14,0x27869cba99f1,0x4149a6b325691,0x24663cf97b61,0x5ea65b939,0x118a92c7f5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_3 : LevelNA s15_T 8 s15_d_8_3 := levelStepA_fast (nl := 1595) (nx := s15_x_7) (decHints s15_P 504 [0xb840e7950949499b4c496cb30e7953e3,0xb3379cb795579792b790979790979501,0x17c2e091a097909cb0e79095b07c0491,0xd9ccdf0d8ed590e0972d4b1e0935e095,0xfc5c09525c4bd9ab4c144c0909d53c4b,0x7cd99e6cf0dfc6c886c50e09606c0e09,0x42f096e5617c55095550555eaea1e5c0,0xc73d8a86c1e5000095b000095b00073d,0x6bf7a109505717c15617c55095b00ae6,0xc16f3c1095b008917cea1817c1c95b00,0xbe6c1266c1c86c8650936c097a5b0bb4,0xea2e5095550555c17c555b17c09d07c0,0x6cd86c4555000095b000095b007a11e5,0x5b0b12ceaea09505717c5095b00ea12d,0xd6ce86cb950a36c09ea5b0d17cea4f3c,0x5eaea1e58f17c1e5e17c09e07c0eaea3,0x95b000095b004dd9ed5505e50955,0x5500505095b00ce6c4dd4d6cf86c1e5,0x327c1e05f3c5b00227c0127c0007a105,0x5d6c096c29500c2d5b2e07a5b00427c0,0xa10955050909509095527c5b1e0de6c1,0x5b00909ea2e5b0eb4c16f3c2e5b07bf7,0x565551e09f07c0ee6c16d6c3a7950009,0x90955117c5007a17958529555b9b9554,0x6c550950005505090955317c5ea50000,0x627cc2d09c2d09c2d1e5b00ea17d6c19,0x12cf0ddbd527c09e17cf0d09b17c0909,0x8d6c296c1a09ea09f0dfb4c344cb42cd,0x12c3651c3b9b49cb379017c7bfe6cf0d,0x706c490d5c625c490c4c444c3e53c38e,0xfb517c9f6c590f6c499d6c32b7959]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := ((s15_d_8_0 ++ s15_d_8_1) ++ (s15_d_8_2 ++ s15_d_8_3))
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append (LevelNA_append s15_l_8_0 s15_l_8_1) (LevelNA_append s15_l_8_2 s15_l_8_3))
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 313 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 398 [0x24663cf97b6f,0x24663cf97b66,0x2466b52f6bf4,0x24663cf97b62,0x255ba3358d04,0xda13980c35f4,0x24663cf98ae6,0x1769a40bd6,0x24663cf98320,0x1769a40410,0x24663d1dc180,0x252137509064,0x118aad62f0,0x1e179a574cb54,0x1747b8e40b0d4,0x24663cf97b5e,0x1769a400f8,0x1769a3fc55,0x24663cf97b60,0x1769ada760,0x24663cf97b61,0x176229adf1,0x118a92c7e3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 313) (nx := s15_x_8) (decHints s15_P 1002 [0x4d2a3d0eb964d2db493d223d4292d2d4,0x84d37d8b3d1eb9e4db9b935db9237d27,0x857d37d88804db9b947d2d5d494d37d8,0xd2922da3d855d1a15d88822fb922dd2d,0x22d15d22d8f5d2988e8d15d88b8d29f2,0x3bd22d8888f8d15d1bd2916d15d290bd,0xe29636829d29f2d296219d15d884bd29,0xe29869d4e292592849db9296bd2939d1,0x846d387d01e2936d279d63829291a8b1,0x4d88899d1a91d2932f98d89db941d23d,0x88a9d41d88b7d91d8866d829db8d41d7,0x8888808d91d8bbd91d88f7d41d2b41d8,0x6d638866d68c8d62c9d91d888818d41d,0x9296251c050209b968839f258e9d289,0x659f549f0651c2dbd69ed61a3509342f,0x8d51c28aed0e5b6b7d6e8d6269f3951c,0x8b2968261c0e1a8061cb96f51c21a1a2,0xd61c61a1a888862f20ad69ed68879f1a,0x12d96dc7d29dddb9b935db98e61cd2d4,0xb912d0eb9eed1eb9899fdb48872f4aed,0x8b9b91cd4880cd12d29fbd12d2992fb9,0xdc51c12dd9d1ed2914d8848d12d881ad,0x88884cd12d29b2f12d298581c12d88f6,0xb9b9e4db98191c23d4e9f12d88d81c29,0xb429391c72f4d51ce0de9d8a9d49df5d,0x2fe0d8c2fb9b9e0d3eb9eedb9888f9fd,0x885fde0d8882adb9b93fd4881fde0d8e,0xd6fd58d7a1ce51ce0da6d8d7d59d06d,0xde0d888888887fde0d853fe0d88813fe,0xc25d08f7d290bda3f098d93fb5db3d7c,0xba1cc2f29eb92fb9058d3af72fb3f061,0xd29d3f25d8cd2929c3f01a25db5d25d0,0xaf25df3f068d293c1c04afb5d8e3f025,0xe29161c8292904f2952ed292903d63d5,0x292903d0bb9299c1c2914f29543fd2f0,0x924f03d8cfd29291a8b2929580e298cd,0xbd2916d1a1a44d84d34f82929dfd5292,0x9d3f1a1a44d53fe2f29ebfbd1a1a42fb,0x91bd293c3d8800f291a1a7af44d8efd2,0x91a1a491aff2f2e295d1c291a1a33ed2,0x329298af292e8b298b9297d1c296d1c2,0x3f8d394d29291a1a20f0292910f4954f,0x7fd1fd49eb0cd9ed59af379f1a85808d,0xe8b295caf00e850b9588aaf49c5d1a85,0xe1c65e1c51a1a64f5eaf02e1c49daf30,0xd647d240f35b68830f62987e1c6b926,0xfd2ebd6d0ad6eb3dbd684ed79d682bdb,0xd3888850f23eb3efdba8be3f2ba28fd2,0x3ade3db0deb38d8f1cba888b4fb0d84a,0xdb99f1cdafba7bffdba8bbfdb0dbab0d,0xfadfb18dcb3bd7eb9ff1cba88885adb0,0xbb50fb9b92e1cfad7b7affad8b4af62f,0x4f0e8b9b91e29502c0e29d4ffad8884b,0x90cbd29294bd29aa04d8f4f29298b29e,0x29aa59073f2ad2929d81c291ad29bed5,0xd0002caabbfaf08292900f13d1e2968d,0x3d83bf29bcd2990faa29aad2980f59ac,0xaf13daa13daa6cd4fdced13deb6edaad,0xf58815f5dad13d8db2bfaabb94fb929e,0x9dea45d5bf098529035f5b9b9ccdea4b,0xea5883f85cd0fba9f75d0959f5829f00,0xabbab64f5c2d5b044f09dfd5f3f0ea09,0x5db0fc2d88e12cea8886bf09bad09ade,0x9cdc2deac2deafbfedebdc2dab5bdeae,0xf2e1a55fc2d6b4bc4feabb60fb9c0f5b,0xfd72dfb48debc9dab19d72d57d0e1a65,0xb6b4bd4f72dbb4adb91a6b5af72d7cd5,0x7b6]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 23 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 398 [0x1769a400f4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 23) (nx := s15_x_9) (decHints s15_P 33 [0x4db99bb98b3db98874d1a88823db9d2d,0x98d1a888845db98847d1a894d1a88]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 9621800426177253626
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,33,35),(2,0,4),(3,1,9),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (281470681808895,11,[2,1,0,5,3]) := mkSliceA (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(281470681808895,11,[2,1,0,5,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[1,3,4,16,23,33,58,63],[0,9,31,35,36,41,42,59,61,62])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,65536,8388608,8589934592,288230376151711744,9223372036854775808]
def s16_QM : List Nat := [1,512,2147483648,34359738368,68719476736,2199023255552,4398046511104,576460752303423488,2305843009213693952,4611686018427387904]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 398 [0xe15ed93f51854]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1dfe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 9621800426177253626
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_128287__k12

theorem PEqualNP.Outside.V_meta_128287__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9621800426177253626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9621800426177253626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128287__k12.upper, PEqualNP.Outside.V_meta_128287__k12.lower⟩
