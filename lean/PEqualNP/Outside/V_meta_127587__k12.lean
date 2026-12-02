import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127587__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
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
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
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
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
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
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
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
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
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
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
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
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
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
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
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
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

theorem levelZero {T : Nat} {l : List (List Nat)}
    (h : l.all (fun s => decide (W T ∉ (s.map W).toFinset)) = true) : LevelN true T 0 l := by
  intro s hs k hk run
  have eq : k = 0 := by omega
  subst k
  have hmem : W T ∈ (s.map W).toFinset := run.1.symm ▸ Finset.mem_singleton_self _
  have hnot : W T ∉ (s.map W).toFinset := of_decide_eq_true (List.all_eq_true.mp h s hs)
  exact hnot hmem


def w0 : Nat := 0x3f003f00

def w1 : Nat := 0xaa00aa00

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xcccccccc

def w4 : Nat := 0xf000f000

def w5 : Nat := 0xf0f0f0f0

def w6 : Nat := 0xff00aa00

def w7 : Nat := 0xff00ff00

def w8 : Nat := 0x150000003f00

def w9 : Nat := 0x3f0000003f00

def w10 : Nat := 0x3f002a2a3f2a

def w11 : Nat := 0x550000005500

def w12 : Nat := 0x55000000ff00

def w13 : Nat := 0x554000005540

def w14 : Nat := 0xaa000000aa00

def w15 : Nat := 0xd5000000d500

def w16 : Nat := 0xff0000005500

def w17 : Nat := 0xff000000ff00

def w18 : Nat := 0xff00aaaaffaa

def w19 : Nat := 0xffff00000000

def w20 : Nat := 0x33003300000000

def w21 : Nat := 0x3f003f00000000

def w22 : Nat := 0xa000a000a000a0

def w23 : Nat := 0xaa00aa00aa00aa

def w24 : Nat := 0xaa00aaaaaaaaaa

def w25 : Nat := 0xcc44cc00cc44cc

def w26 : Nat := 0xee00ee00ee00ee

def w27 : Nat := 0xf000f000000000

def w28 : Nat := 0xf000f000f000f0

def w29 : Nat := 0xf000f0f0f0f0f0

def w30 : Nat := 0xff00aa00ff00aa

def w31 : Nat := 0xff00ff00000000

def w32 : Nat := 0xff00ff00c000c0

def w33 : Nat := 0xff00ff00cc00cc

def w34 : Nat := 0xff00ffff00aa00

def w35 : Nat := 0xff55ff00000000

def w36 : Nat := 0xff55ff00005500

def w37 : Nat := 0xff55ff0000ff00

def w38 : Nat := 0xa0a0a0a0a0a0a0a

def w39 : Nat := 0xaaa0aaa0aaa0aaa

def w40 : Nat := 0xaaa0aaaaaaaaaaa

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xccc0ccc0ccc0ccc

def w43 : Nat := 0xcff0cff0c0c0c0c

def w44 : Nat := 0xe0e0e0e0e0e0e0e

def w45 : Nat := 0xf000f000f000f00

def w46 : Nat := 0xfff0aaaffffaaaa

def w47 : Nat := 0xfff0fff00000000

def w48 : Nat := 0xfff0fff0aaa0aaa

def w49 : Nat := 0xfff0fff0ccc0ccc

def w50 : Nat := 0xfff0fff0f000a00

def w51 : Nat := 0x1100110033003300

def w52 : Nat := 0x150015003f003f00

def w53 : Nat := 0x2222222222222222

def w54 : Nat := 0x2a002a003f003f00

def w55 : Nat := 0x2a2a2a2a00000000

def w56 : Nat := 0x2a2a2a2a2a2a2a2a

def w57 : Nat := 0x2a2a3f2a00001500

def w58 : Nat := 0x2a2a3f2a00003f00

def w59 : Nat := 0x2a2a3f2a2a2a3f2a

def w60 : Nat := 0x2a3f2a3f00000000

def w61 : Nat := 0x3030303030303030

def w62 : Nat := 0x3222322232223222

def w63 : Nat := 0x3232323232323232

def w64 : Nat := 0x3300330033003300

def w65 : Nat := 0x3320332033203320

def w66 : Nat := 0x3333333300000000

def w67 : Nat := 0x3333333330003000

def w68 : Nat := 0x3333333333002200

def w69 : Nat := 0x3333333333003300

def w70 : Nat := 0x3f002a003f002a00

def w71 : Nat := 0x3f003f0000000000

def w72 : Nat := 0x3f003f003f003f00

def w73 : Nat := 0x3f2a2a2a3f2a2a2a

def w74 : Nat := 0x3f303f303f003f00

def w75 : Nat := 0x3f333f333f003f00

def w76 : Nat := 0x3f3f2a2a3f3f2a2a

def w77 : Nat := 0x3f3f3f3f00000000

def w78 : Nat := 0x3f3f3f3f3f002a00

def w79 : Nat := 0x3f3f3f3f3f003f00

def w80 : Nat := 0x3f3f3f3f3f0c3f0c

def w81 : Nat := 0x3fff2aaa3fff2aaa

def w82 : Nat := 0x5000500050005000

def w83 : Nat := 0x50005000f000f000

def w84 : Nat := 0x50005000f0f0f0f0

def w85 : Nat := 0x5050505050505050

def w86 : Nat := 0x55000000ff000000

def w87 : Nat := 0x55000000ff00aa00

def w88 : Nat := 0x5500550000000000

def w89 : Nat := 0x5500550055005500

def w90 : Nat := 0x55005500ff00ff00

def w91 : Nat := 0x5555000055550000

def w92 : Nat := 0x55550000ffffaaaa

def w93 : Nat := 0x55550055ff00aa00

def w94 : Nat := 0x55550055ffc0aa80

def w95 : Nat := 0x55550055ffc0aac0

def w96 : Nat := 0x55550055ffccaacc

def w97 : Nat := 0x55550055ffffaaaa

def w98 : Nat := 0x55555500ffffffaa

def w99 : Nat := 0x5555555500000000

def w100 : Nat := 0x55555555ff00aa00

def w101 : Nat := 0x55555555ff00ff00

def w102 : Nat := 0x55555555ffc0ffc0

def w103 : Nat := 0x5555ff550000aa00

def w104 : Nat := 0x5555ff550000ff00

def w105 : Nat := 0x55aa55aaaaaaaaaa

def w106 : Nat := 0x55ff00ffff000000

def w107 : Nat := 0x55ff00ffff00aa00

def w108 : Nat := 0x55ff55ff00000000

def w109 : Nat := 0x5f005f005f005f00

def w110 : Nat := 0x5fff5fff00000000

def w111 : Nat := 0x7f2a2a2aff2a2a2a

def w112 : Nat := 0x8888888888888888

def w113 : Nat := 0xa000a000a000a000

def w114 : Nat := 0xa0a0a0a0a0a0a0a0

def w115 : Nat := 0xa0a0a0a0f0f0f0f0

def w116 : Nat := 0xa0f0a0f000000000

def w117 : Nat := 0xa0f0a0f000f000f0

def w118 : Nat := 0xa8a8a8a8a8a8a8a8

def w119 : Nat := 0xa8a8ffa8a8a8ffa8

def w120 : Nat := 0xaa00aa0000000000

def w121 : Nat := 0xaa00aa00aa00aa00

def w122 : Nat := 0xaa00aa00ff00ff00

def w123 : Nat := 0xaa0aaa0aaa0aaa0a

def w124 : Nat := 0xaaaa0000aaaa0000

def w125 : Nat := 0xaaaaaaaa00000000

def w126 : Nat := 0xaaaaaaaa00aa00aa

def w127 : Nat := 0xaaaaaaaaaaaaaaaa

def w128 : Nat := 0xaaaaffaa00000000

def w129 : Nat := 0xaaaaffaa00005500

def w130 : Nat := 0xaaaaffaa0000ff00

def w131 : Nat := 0xaaaaffaa00aa55aa

def w132 : Nat := 0xaaaaffaaaa00ff00

def w133 : Nat := 0xaaaaffaaaaaaffaa

def w134 : Nat := 0xaaaaffea00005540

def w135 : Nat := 0xaaffaaff00000000

def w136 : Nat := 0xaaffffff0000ff00

def w137 : Nat := 0xafffafff00000000

def w138 : Nat := 0xb0b0b0b0b0b0b0b0

def w139 : Nat := 0xbbaabbaa33003300

def w140 : Nat := 0xc000c000c000c000

def w141 : Nat := 0xc000d500c000d500

def w142 : Nat := 0xc0c0c0c0c000c000

def w143 : Nat := 0xc0c0c0c0c0c0c0c0

def w144 : Nat := 0xc0c0c0c0eaeaeaea

def w145 : Nat := 0xc0c0c0c0f0f0f0f0

def w146 : Nat := 0xc0c0c0c0ffc0ffc0

def w147 : Nat := 0xc0c0d5c0c0c0ffc0

def w148 : Nat := 0xc0c0ffc0c0c0ffc0

def w149 : Nat := 0xc0c0ffc0eaeaffea

def w150 : Nat := 0xc0f0c0f0c0f0c0f0

def w151 : Nat := 0xc0ffc0ff00000000

def w152 : Nat := 0xc0ffc0ffc0c0c0c0

def w153 : Nat := 0xcccccccc00000000

def w154 : Nat := 0xccccccccc000c000

def w155 : Nat := 0xcccccccccc008800

def w156 : Nat := 0xcccccccccccccccc

def w157 : Nat := 0xccffccff00000000

def w158 : Nat := 0xd5c0c0c0ffc0c0c0

def w159 : Nat := 0xd5c0d5c0ffc0ffc0

def w160 : Nat := 0xd5d5c0d53f002a00

def w161 : Nat := 0xd5d5d5d500000000

def w162 : Nat := 0xd5d5d5d5c0c0c0c0

def w163 : Nat := 0xdcdcdcdcdcdcdcdc

def w164 : Nat := 0xddccddccffccffcc

def w165 : Nat := 0xe0e0e0e0e0e0e0e0

def w166 : Nat := 0xeac0eac0ffc0ffc0

def w167 : Nat := 0xeaeaeaeac0c0c0c0

def w168 : Nat := 0xeaeaeaeaeaeaeaea

def w169 : Nat := 0xeaeaffeac0c0ffc0

def w170 : Nat := 0xeaffeaffc0c0c0c0

def w171 : Nat := 0xecececececececec

def w172 : Nat := 0xee00ee00ee00ee00

def w173 : Nat := 0xeeeeeeeeeeeeeeee

def w174 : Nat := 0xf000f00000000000

def w175 : Nat := 0xf000f000f000f000

def w176 : Nat := 0xf000f000f0f0f0f0

def w177 : Nat := 0xf000f000faaafaaa

def w178 : Nat := 0xf0f0f0f000000000

def w179 : Nat := 0xf0f0f0f0c0c0c0c0

def w180 : Nat := 0xf0f0f0f0f000a000

def w181 : Nat := 0xf0f0f0f0f0f0f0f0

def w182 : Nat := 0xf0f0f5f00000ff00

def w183 : Nat := 0xf0f0fff00000ff00

def w184 : Nat := 0xf2f2f2f2f2f2f2f2

def w185 : Nat := 0xf300f300f300f300

def w186 : Nat := 0xf333f333f000f000

def w187 : Nat := 0xf3f3f3f3f300f300

def w188 : Nat := 0xf555f55500000000

def w189 : Nat := 0xf555f555f000f000

def w190 : Nat := 0xfaaafaaa00000000

def w191 : Nat := 0xfaaafaaaaaaaaaaa

def w192 : Nat := 0xfaaafaaaf000f000

def w193 : Nat := 0xfaaafaaafaaafaaa

def w194 : Nat := 0xfaf0faf0faf0faf0

def w195 : Nat := 0xfafafafafafafafa

def w196 : Nat := 0xfcccfcccfcccfccc

def w197 : Nat := 0xfcfcfcfcfcfcfcfc

def w198 : Nat := 0xff00000055000000

def w199 : Nat := 0xff000000ff000000

def w200 : Nat := 0xff00aa0000000000

def w201 : Nat := 0xff00aa00ff000000

def w202 : Nat := 0xff00aa00ff00aa00

def w203 : Nat := 0xff00aa00ffffaaaa

def w204 : Nat := 0xff00ff0000000000

def w205 : Nat := 0xff00ff0055005500

def w206 : Nat := 0xff00ff00aa00aa00

def w207 : Nat := 0xff00ff00ff00ff00

def w208 : Nat := 0xff0fff0f00000000

def w209 : Nat := 0xff2a2a2aff2a2a2a

def w210 : Nat := 0xff33aa33ff00aa00

def w211 : Nat := 0xff33bb3300000000

def w212 : Nat := 0xff33bb33ff00aa00

def w213 : Nat := 0xff33ff33ff00ff00

def w214 : Nat := 0xff3faa3fff00aa00

def w215 : Nat := 0xff3fff3fff00ff00

def w216 : Nat := 0xffa0ffa0ffa0ffa0

def w217 : Nat := 0xffaaaaaaff00aa00

def w218 : Nat := 0xffaaaaaaffaaaaaa

def w219 : Nat := 0xffaaffaaaaaaaaaa

def w220 : Nat := 0xffaaffaaff00ff00

def w221 : Nat := 0xffaaffaaffaaffaa

def w222 : Nat := 0xffc0aa80ffc0aa80

def w223 : Nat := 0xffc0c0c0ffc0c0c0

def w224 : Nat := 0xffc0eac0ffc0eac0

def w225 : Nat := 0xffc0ffc000000000

def w226 : Nat := 0xffc0ffc0c0c0c0c0

def w227 : Nat := 0xffc0ffc0ffc0ffc0

def w228 : Nat := 0xffcceeccffcceecc

def w229 : Nat := 0xffccffcc00000000

def w230 : Nat := 0xffccffccffccffcc

def w231 : Nat := 0xfff0aaf0ff00aa00

def w232 : Nat := 0xfff0fff0ff00ff00

def w233 : Nat := 0xffff0000ffff0000

def w234 : Nat := 0xffff00aaffffaaaa

def w235 : Nat := 0xffff00ff00000000

def w236 : Nat := 0xffff5500ffffff00

def w237 : Nat := 0xffffaaaaffffaaaa

def w238 : Nat := 0xffffaaff00000000

def w239 : Nat := 0xffffaaffff00aa00

def w240 : Nat := 0xffffaaffffc0aa80

def w241 : Nat := 0xffffaaffffc0aac0

def w242 : Nat := 0xffffaaffffccaacc

def w243 : Nat := 0xffffaaffffff0000

def w244 : Nat := 0xffffaaffffffaaaa

def w245 : Nat := 0xffffffaaffffffaa

def w246 : Nat := 0xffffffff00000000

def w247 : Nat := 0xffffffff0000ff00

def w248 : Nat := 0xffffffff00cc44cc

def w249 : Nat := 0xffffffff2a2a2a2a

def w250 : Nat := 0xffffffff3f003f00

def w251 : Nat := 0xffffffff50005000

def w252 : Nat := 0xffffffff55005500

def w253 : Nat := 0xffffffffaa00aa00

def w254 : Nat := 0xffffffffaaaaaaaa

def w255 : Nat := 0xffffffffc0c0c0c0

def w256 : Nat := 0xffffffffcccccccc

def w257 : Nat := 0xfffffffff000f000

def w258 : Nat := 0xffffffffff00aa00

def w259 : Nat := 0xffffffffff00ff00

def w260 : Nat := 0xffffffffffc0ffc0

def w261 : Nat := 0xffffffffffccffcc

def n4_T : Nat := 0xd8d8d8d8d8d8d8d8
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,16,64,0x80]
def n4_QM : List Nat := [1,2,4,32]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n8_T : Nat := 0xe2c0e2c0e2c0e2c0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n4_B n4_L (by decide +kernel)
def n8_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[6,7,9,13,14,15],[0,1,2,3,4,5,8,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [64,0x80,0x200,0x2000,0x4000,0x8000]
def n8_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x800,0x1000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0xe4e4e4e4e4e4e4e4
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,32,64,0x80]
def n9_QM : List Nat := [1,2,8,16]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n12_T : Nat := 0xea40ea40ea40ea40
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n12_B n9_B n9_L (by decide +kernel)
def n12_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[6,9,11,13,14,15],[0,1,2,3,4,5,7,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [64,0x200,0x800,0x2000,0x4000,0x8000]
def n12_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x1000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n16_T : Nat := 0xfb40fb40fb40fb40
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n4_B n4_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[6,8,9,11,12,13,14,15],[0,1,2,3,4,5,7,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [64,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_QM : List Nat := [1,2,4,8,16,32,0x80,0x400]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n21_T : Nat := 0xf870f870f870f870
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n9_B n9_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[4,5,6,11,12,13,14,15],[0,1,2,3,7,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_QM : List Nat := [1,2,4,8,0x80,0x100,0x200,0x400]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n24_T : Nat := 0xfc70fc70fc70fc70
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[4,5,6,10,11,12,13,14,15],[0,1,2,3,7,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_QM : List Nat := [1,2,4,8,0x80,0x100,0x200]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0xfc8cfc8cfc8cfc8c
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,7,10,11,12,13,14,15],[0,1,4,5,6,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,2,16,32,64,0x100,0x200]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0xfc8c7000fc8c7000
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n27_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n27_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n27_B n21_B n21_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[12,13,14,18,19,23,26,27,28,29,30,31],[2,3,4,5,6,7,8,9,10,11,15,16,21,22,24,25])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [0x1000,0x2000,0x4000,0x40000,0x80000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_QM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000,0x10000,0x200000,0x400000,0x1000000,0x2000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d5_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xfa44]) n27_cfg (LevelN_nil true n27_T 4) rfl rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)

def n29_T : Nat := 0xa4a4a4a4a4a4a4a4
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1,0,1]],[2,5,7],[0,1,3,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,32,0x80]
def n29_QM : List Nat := [1,2,8,16,64]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 31 3 5 32 0x421 0x7fff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w44,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w127,w173,w181],[w41,w127,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 2 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 4 32 [0x6c]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x7878787878787878
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[3,4,5,6],[0,1,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,16,32,64]
def n30_QM : List Nat := [1,2,4,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 15 4 4 16 0x1111 0xffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w112,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1_0 : LevelN true n30_T 1 n30_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_d1 : List (List Nat) := n30_d1_0
theorem n30_l1 : LevelN true n30_T 1 n30_d1 := n30_l1_0
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 1 = n30_d1.length := by decide +kernel
def n30_d2_0 : List (List Nat) := [[w112,w127,w181],[w112,w181],[w53,w127,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 1) (nx := n30_x1) (hintWords 2 64 [0]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 3 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 3) (nx := n30_x2) (hintWords 8 21 [0x5458]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x8870887088708870
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n29_B n29_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[4,5,6,11,15],[0,1,2,3,7,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [16,32,64,0x800,0x8000]
def n31_QM : List Nat := [1,2,4,8,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0x4e4e4e4e4e4e4e4e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,64]
def n32_QM : List Nat := [1,16,32,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 1 = n32_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 3 :=
  lowSearch n32_B n32_l2 (by decide +kernel)

def n35_T : Nat := 0x40c840c840c840c8
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[3,6,7,14],[0,1,2,4,5,8,9,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,64,0x80,0x4000]
def n35_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0x1818181818181818
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16]
def n36_QM : List Nat := [1,2,4,32,64,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 63 2 6 64 65 0xfff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d2_0 : List (List Nat) := [[w112,w173,w181],[w127,w156,w184],[w127,w138,w156],[w127,w171,w181],[w56,w156,w181],[w118,w156,w181],[w63,w127,w181],[w38,w85,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 8 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w112,w127,w156,w181],[w127,w156,w173,w181],[w53,w127,w156,w181],[w114,w127,w156,w181],[w127,w156,w181,w195],[w38,w127,w156,w181],[w61,w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 8) (nx := n36_x2) (hintWords 16 16 [0xf76dc3a100]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 7 = n36_d3.length := by decide +kernel
def n36_d4_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 7) (nx := n36_x3) (hintWords 16 16 [0x6cbad5439210]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n39_T : Nat := 0x51c851c851c851c8
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n39_B n36_B n36_L (by decide +kernel)
def n39_Z : List SliceD := [(0xf0f,5,[0,1,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[3,6,7,8,12,14],[0,1,2,4,5,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,64,0x80,0x100,0x1000,0x4000]
def n39_QM : List Nat := [1,2,4,16,32,0x200,0x400,0x800,0x2000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d5_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87650000004321,0xcba90000]) n39_cfg (LevelN_nil true n39_T 4) rfl rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 1 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 :=
  lowSearch n39_B n39_l5 (by decide +kernel)

def n43_T : Nat := 0x5404540454045404
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[2,10,12,14],[0,1,3,4,5,6,7,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,0x400,0x1000,0x4000]
def n43_QM : List Nat := [1,2,8,16,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)

def n44_T : Nat := 0x5404f0a05404f0a0
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n44_B n39_B n39_L (by decide +kernel)
def n44_Z : List SliceD := [(0xcccccccc,6,[0,2,3,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[5,7,12,13,14,15,18,26,28,30],[1,2,3,4,6,8,9,10,11,16,19,20,22,24,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [32,0x80,0x1000,0x2000,0x4000,0x8000,0x40000,0x4000000,0x10000000,0x40000000]
def n44_QM : List Nat := [2,4,8,16,64,0x100,0x200,0x400,0x800,0x10000,0x80000,0x100000,0x400000,0x1000000,0x20000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 25 25 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d6_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_0 : LevelN true n44_T 6 n44_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0xa5073140000000,0x7358b10941,0,0xb56939460423c63,0x317]) n44_cfg (LevelN_nil true n44_T 5) rfl rfl (by decide +kernel)
def n44_d6 : List (List Nat) := n44_d6_0
theorem n44_l6 : LevelN true n44_T 6 n44_d6 := n44_l6_0
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 1 = n44_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 7 :=
  lowSearch n44_B n44_l6 (by decide +kernel)

def n45_T : Nat := 0xc2c2c2c2c2c2c2c2
def n45_R : List Nat := [0,1,2]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,64,0x80]
def n45_QM : List Nat := [1,4,8,16,32]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 31 3 5 32 0x421 0x7fff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d1_0 : List (List Nat) := [[w44,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l1_0 : LevelN true n45_T 1 n45_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 0) rfl rfl (by decide +kernel)
def n45_d1 : List (List Nat) := n45_d1_0
theorem n45_l1 : LevelN true n45_T 1 n45_d1 := n45_l1_0
def n45_x1 := toC16 n45_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len1 : 1 = n45_d1.length := by decide +kernel
def n45_d2_0 : List (List Nat) := [[w156,w173,w181],[w38,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 1) (nx := n45_x1) (hintWords 2 64 [0]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 2 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 2) (nx := n45_x2) (hintWords 4 32 [0x6c]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x2c2c2c2c2c2c2c2c
def n46_R : List Nat := [0,1,2]
def n46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,32]
def n46_QM : List Nat := [1,2,16,64,0x80]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 31 3 5 32 0x421 0x7fff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d1_0 : List (List Nat) := [[w156,w165],[w163,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l1_0 : LevelN true n46_T 1 n46_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 0) rfl rfl (by decide +kernel)
def n46_d1 : List (List Nat) := n46_d1_0
theorem n46_l1 : LevelN true n46_T 1 n46_d1 := n46_l1_0
def n46_x1 := toC16 n46_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len1 : 2 = n46_d1.length := by decide +kernel
def n46_d2_0 : List (List Nat) := [[w156,w173,w181],[w53,w156,w181],[w114,w156,w181],[w85,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l2_0 : LevelN true n46_T 2 n46_d2_0 :=
  levelStep_fast (nl := 2) (nx := n46_x1) (hintWords 2 64 [2]) n46_cfg n46_l1 n46_len1 rfl (by decide +kernel)
def n46_d2 : List (List Nat) := n46_d2_0
theorem n46_l2 : LevelN true n46_T 2 n46_d2 := n46_l2_0
def n46_x2 := toC16 n46_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len2 : 4 = n46_d2.length := by decide +kernel
def n46_d3_0 : List (List Nat) := [[w127,w156,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 4) (nx := n46_x2) (hintWords 4 32 [0xe4]) n46_cfg n46_l2 n46_len2 rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)

def n49_T : Nat := 0xdc32dc32dc32dc32
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n49_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],true) :=
  mkSlice (w := 4) n49_B n46_B n46_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],true)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[]),(0,[]),(3,[(1,0,1)]),(3,[]),(3,[(1,0,1),(0,2,3)]),(2,[(1,0,1),(3,2,3)]),(3,[(2,0,1)]),(1,[]),(2,[(1,0,2)]),(3,[(3,0,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,4,5,10,11,12,14,15],[0,2,3,6,7,8,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,16,32,0x400,0x800,0x1000,0x4000,0x8000]
def n49_QM : List Nat := [1,4,8,64,0x80,0x100,0x200,0x2000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 12 12 255 8 8 256 0x101010101010101 0xffffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w127,w156,w172,w181],[w26,w127,w156,w181],[w156,w172,w173,w181],[w26,w156,w173,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 4 = n49_d3.length := by decide +kernel
def n49_d4_0 : List (List Nat) := [[w127,w156,w173,w181,w207],[w156,w173,w181,w207],[w53,w156,w181,w207],[w127,w156,w181,w207,w221],[w89,w127,w156,w181,w207],[w127,w156,w181,w207,w230],[w64,w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 4) (nx := n49_x3) (hintWords 16 16 [0x3fe040431dc25043,0xba18180]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 7 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 7) (nx := n49_x4) (hintWords 32 12 [0x108451092e1b583,0x8a4421144280de3,0x4210a49]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)

def n51_T : Nat := 0xdc30dc30dc30dc30
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n29_B n29_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[4,5,10,11,12,14,15],[0,1,2,3,6,7,8,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [16,32,0x400,0x800,0x1000,0x4000,0x8000]
def n51_QM : List Nat := [1,2,4,8,64,0x80,0x100,0x200,0x2000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 3 3 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x9000]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n54_T : Nat := 0xdccc3020dccc3020
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n49_B n49_L (by decide +kernel)
def n54_Z : List SliceD := [(0xf0f0f0f0,6,[0,1,3,4],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[5,12,13,18,19,22,23,26,27,28,30,31],[1,2,3,4,6,7,8,9,10,11,14,15,20,21,24,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [32,0x1000,0x2000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def n54_QM : List Nat := [2,4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x100000,0x200000,0x1000000,0x20000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 25 25 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d6_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x108421090108007,0x109cd62c8450c69,0x944c6814af10842,0x108421084210a93,0xc5ed5]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n56_T : Nat := 0xcd20cd20cd20cd20
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n56_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n56_B n45_B n45_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,5,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(2,[]),(0,[]),(1,[(0,1,2),(2,0,3)]),(1,[(0,0,2),(2,1,3)]),(0,[(1,1,2)]),(1,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(3,0,3)]),(1,[(1,0,2),(0,1,3)]),(0,[(2,1,2)]),(2,[(2,0,2)]),(1,[(0,1,2),(1,0,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[],[1,0,1]],[5,8,10,11,14,15],[0,1,2,3,4,6,7,9,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [32,0x100,0x400,0x800,0x4000,0x8000]
def n56_QM : List Nat := [1,2,4,8,16,64,0x80,0x200,0x1000,0x2000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 19 19 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w65,w127,w181,w207],[w62,w175,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x20e]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 2 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w113,w127,w156,w181,w207],[w127,w156,w181,w207,w216],[w22,w127,w156,w181,w207],[w109,w127,w156,w181,w207],[w114,w121,w156,w181,w207],[w23,w121,w156,w181,w207],[w121,w127,w156,w194,w207],[w39,w156,w175,w181,w207],[w39,w127,w156,w181,w207],[w39,w156,w181,w207],[w123,w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 2) (nx := n56_x3) (hintWords 32 12 [0x8810d83e606b16a,0xb5294a95971]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 11 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w114,w127,w156,w181,w207],[w121,w127,w156,w181,w207],[w23,w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 11) (nx := n56_x4) (hintWords 64 10 [0x5130c9001040088,0x5c9209249041595,0x104006608881049,0x2679a52082194c0,0x1096092495c4107,0x208540186004604,0x249611246185268,0x6189]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 3 = n56_d5.length := by decide +kernel
def n56_d6_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 3) (nx := n56_x5) (hintWords 32 12 [0x4d1284cc0000000,0x135,0x46117]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n57_T : Nat := 0xdd30dd30dd30dd30
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n29_B n29_L (by decide +kernel)
def n57_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[4,5,8,10,11,12,14,15],[0,1,2,3,6,7,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [16,32,0x100,0x400,0x800,0x1000,0x4000,0x8000]
def n57_QM : List Nat := [1,2,4,8,64,0x80,0x200,0x2000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n59_T : Nat := 0xddcd3020ddcd3020
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xff00ff,7,[0,1,2,4],false) :=
  mkSlice (w := 0) n59_B n56_B n56_L (by decide +kernel)
def n59_Z : List SliceD := [(0xff00ff,7,[0,1,2,4],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[5,12,13,16,18,19,22,23,24,26,27,28,30,31],[0,1,2,3,4,6,7,8,9,14,15,17,20,21,25,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [32,0x1000,0x2000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def n59_QM : List Nat := [1,2,4,8,16,64,0x80,0x100,0x200,0x4000,0x8000,0x20000,0x100000,0x200000,0x2000000,0x20000000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 25 25 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d7_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l7_0 : LevelN true n59_T 7 n59_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x1094941cc108005,0x80c6f7358b10842,0xa4e511084210884,0x10b17b544210842,66]) n59_cfg (LevelN_nil true n59_T 6) rfl rfl (by decide +kernel)
def n59_d7 : List (List Nat) := n59_d7_0
theorem n59_l7 : LevelN true n59_T 7 n59_d7 := n59_l7_0
def n59_x7 := toC16 n59_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len7 : 1 = n59_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 8 :=
  lowSearch n59_B n59_l7 (by decide +kernel)

def n60_T : Nat := 0xd000d000d000d000
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
theorem n60_L : LowN true n60_R n60_T 3 := lowCount n60_B (by decide)

def n63_T : Nat := 0x2ac02ac02ac02ac0
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n63_B n30_B n30_L (by decide +kernel)
def n63_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n63_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3805]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 1 = n63_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 5 :=
  lowSearch n63_B n63_l4 (by decide +kernel)

def n66_T : Nat := 0xd5c03f2ad5c03f2a
def n66_R : List Nat := [0,1,2,3,4]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n66_B n49_B n49_L (by decide +kernel)
def n66_Z : List SliceD := [(0xcccccccc,6,[0,2,3,4],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n66_s0
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,3,5,8,9,10,11,12,13,22,23,24,26,28,30,31],[0,2,4,6,7,14,15,16,17,18,19,20,21,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n66_QM : List Nat := [1,4,16,64,0x80,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x8000000,0x20000000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 25 25 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d6_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_0 : LevelN true n66_T 6 n66_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x404273148300000,0x18b52442,0x680000000000000,0x62f6ad2728c1ee]) n66_cfg (LevelN_nil true n66_T 5) rfl rfl (by decide +kernel)
def n66_d6 : List (List Nat) := n66_d6_0
theorem n66_l6 : LevelN true n66_T 6 n66_d6 := n66_l6_0
def n66_x6 := toC16 n66_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len6 : 1 = n66_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 7 :=
  lowSearch n66_B n66_l6 (by decide +kernel)

def n69_T : Nat := 0xc0d02a00c0d02a00
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,1,9),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n69_B n56_B n56_L (by decide +kernel)
def n69_Z : List SliceD := [(0xf0f0f0f0,7,[0,1,3,4],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n69_s0
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[9,11,13,20,22,23,30,31],[1,3,4,5,6,7,8,10,12,14,15,16,21,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [0x200,0x800,0x2000,0x100000,0x400000,0x800000,0x40000000,0x80000000]
def n69_QM : List Nat := [2,8,16,32,64,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x200000,0x8000000,0x10000000,0x20000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 25 25 65535 8 16 65536 0x10001000100010001000100010001 0xffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d7_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x41cc50000020c41,0x734000000062d49,0x2939460f,0x317b5400]) n69_cfg (LevelN_nil true n69_T 6) rfl rfl (by decide +kernel)
def n69_d7 : List (List Nat) := n69_d7_0
theorem n69_l7 : LevelN true n69_T 7 n69_d7 := n69_l7_0
def n69_x7 := toC16 n69_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len7 : 1 = n69_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 8 :=
  lowSearch n69_B n69_l7 (by decide +kernel)

def n70_T : Nat := 0xd5d0d5d0d5d0d5d0
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[4,6,7,8,10,12,14,15],[0,1,2,3,5,9,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [16,64,0x80,0x100,0x400,0x1000,0x4000,0x8000]
def n70_QM : List Nat := [1,2,4,8,32,0x200,0x800,0x2000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w127,w156,w181,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 4 :=
  lowSearch n70_B n70_l3 (by decide +kernel)

def n71_T : Nat := 0xd5d03f00d5d03f00
def n71_R : List Nat := [0,1,2,3,4]
def n71_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n71_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n71_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s2 : SliceProp true n71_R n71_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n71_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s3 : SliceProp true n71_R n71_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n71_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s4 : SliceProp true n71_R n71_T (0xff00ff00,5,[0,1,2,4],true) :=
  mkSlice (w := 8) n71_B n63_B n63_L (by decide +kernel)
def n71_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],true)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n71_s0
  · exact n71_s1
  · exact n71_s2
  · exact n71_s3
  · exact n71_s4
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[(0,0,3)]),(0,[]),(3,[(0,0,3)]),(2,[(0,0,3)]),(2,[]),(3,[]),(4,[])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[]],[8,9,10,11,12,13,20,22,23,24,26,28,30,31],[0,1,2,3,4,5,6,7,14,15,16,18,21,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n71_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x4000,0x8000,0x10000,0x40000,0x200000,0x2000000,0x8000000,0x20000000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 8 8 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d5_0 : List (List Nat) := [[w124,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6e3011]) n71_cfg (LevelN_nil true n71_T 4) rfl rfl (by decide +kernel)
def n71_d5 : List (List Nat) := n71_d5_0
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := n71_l5_0
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 1 = n71_d5.length := by decide +kernel
def n71_d6_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_0 : LevelN true n71_T 6 n71_d6_0 :=
  levelStep_fast (nl := 1) (nx := n71_x5) (hintWords 16 16 [0x80000000000000,0x5555555555556500,0x777766666666]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6 : List (List Nat) := n71_d6_0
theorem n71_l6 : LevelN true n71_T 6 n71_d6 := n71_l6_0
def n71_x6 := toC16 n71_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len6 : 1 = n71_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 7 :=
  lowSearch n71_B n71_l6 (by decide +kernel)

def n73_T : Nat := 0xd5d0c0d0d5d0c0d0
def n73_R : List Nat := [0,1,2,3,4]
def n73_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n73_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n73_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n73_B n70_B n70_L (by decide +kernel)
def n73_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[4,6,7,14,15,20,22,23,24,26,28,30,31],[0,2,3,5,8,10,11,12,13,16,18,19,21,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [16,64,0x80,0x4000,0x8000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n73_QM : List Nat := [1,4,8,32,0x100,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x80000,0x200000,0x2000000,0x8000000,0x20000000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 3 3 65535 13 16 65536 0x1000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d4_0 : List (List Nat) := [[w61,w127,w181,w207,w233],[w127,w156,w181,w199,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 3) rfl rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 2 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w127,w156,w181,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 2) (nx := n73_x4) (hintWords 8 21 [0x519000]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 1 = n73_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 6 :=
  lowSearch n73_B n73_l5 (by decide +kernel)

def n74_T : Nat := 0xd5d0c0d03f002a00
def n74_R : List Nat := [0,1,2,3,4,5]
def n74_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,1,9),(4,8,24),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x5555555555555555,6,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n74_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0xaaaa0000aaaa,5,[1,2,3,5],false) :=
  mkSlice (w := 1) n74_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0x3333333333333333,7,[0,2,3,4,5],false) :=
  mkSlice (w := 0) n74_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n74_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s4 : SliceProp true n74_R n74_T (0x303030303030303,4,[0,3,4,5],false) :=
  mkSlice (w := 0) n74_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s5 : SliceProp true n74_R n74_T (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false) :=
  mkSlice (w := 4) n74_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s6 : SliceProp true n74_R n74_T (0xff000000ff,3,[0,1,2,5],false) :=
  mkSlice (w := 0) n74_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s7 : SliceProp true n74_R n74_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) :=
  mkSlice (w := 8) n74_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s8 : SliceProp true n74_R n74_T (0xffff0000ffff,8,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n74_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s9 : SliceProp true n74_R n74_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) :=
  mkSlice (w := 16) n74_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s10 : SliceProp true n74_R n74_T (0xffffffff00000000,6,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n74_B n73_B n73_L (by decide +kernel)
def n74_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaa0000aaaa,5,[1,2,3,5],false),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0x303030303030303,4,[0,3,4,5],false),(0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false),(0xff000000ff,3,[0,1,2,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xffff0000ffff,8,[0,1,2,3,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xffffffff00000000,6,[0,1,2,3,4],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
  · exact n74_s4
  · exact n74_s5
  · exact n74_s6
  · exact n74_s7
  · exact n74_s8
  · exact n74_s9
  · exact n74_s10
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(5,[(1,0,3)]),(5,[(3,0,3)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(5,[(2,0,4)]),(5,[(3,0,4)]),(5,[(0,2,4)]),(5,[(1,2,4)]),(5,[(2,2,4)]),(5,[(3,2,4)]),(2,[]),(3,[]),(7,[]),(2,[(0,0,2)]),(3,[(0,0,2)]),(0,[]),(8,[(0,0,3)]),(8,[]),(9,[]),(10,[]),(5,[(0,0,4),(3,2,5)]),(5,[(3,2,4),(2,0,5)]),(5,[(0,0,2),(2,4,5)]),(5,[(3,0,2),(0,4,5)]),(5,[(3,0,4),(2,2,5)]),(8,[(0,0,3),(2,4,5)]),(5,[(0,0,2),(0,4,5)]),(2,[(0,0,2),(2,4,5)]),(8,[(0,1,2)]),(9,[(0,1,2)]),(0,[(0,0,1)]),(7,[(3,0,4),(0,1,2)]),(3,[(0,0,2),(2,4,5)]),(7,[(3,0,4)]),(1,[]),(7,[(1,0,4)]),(5,[(0,0,2),(3,0,4)]),(8,[(0,0,3),(3,0,4)]),(5,[(0,0,2),(0,0,4)]),(5,[(3,0,4),(3,0,2)]),(8,[(3,0,4),(0,0,3)]),(9,[(3,0,4)]),(2,[(3,0,4),(0,0,2)]),(5,[(3,0,4),(0,0,2)]),(1,[(0,0,1)]),(7,[(0,1,2),(1,0,4)]),(2,[(0,0,2),(3,0,4)]),(7,[(0,1,2)]),(9,[(0,0,3),(0,1,2)]),(9,[(3,0,4),(0,1,2)]),(10,[(0,1,2)]),(3,[(3,0,4),(0,0,2)]),(8,[(0,1,2),(0,0,3)]),(8,[(0,0,3),(0,1,2)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(8,[(3,0,3)]),(2,[(3,0,2),(1,4,5)]),(3,[(3,0,2),(1,4,5)]),(5,[(3,0,2),(1,4,5)]),(7,[(2,0,4)]),(8,[(3,0,3),(1,4,5)]),(0,[(1,2,4)]),(7,[(0,1,2),(2,0,4)]),(0,[(0,0,1),(1,2,4)]),(9,[(3,0,3),(1,4,5)]),(0,[(2,2,3),(1,2,4)]),(4,[(2,1,2)]),(10,[(2,3,4)]),(5,[(3,2,4),(1,0,5)]),(5,[(3,0,4),(3,2,5)]),(8,[(3,0,3),(2,4,5)]),(7,[(0,0,4)]),(0,[(3,2,4)]),(5,[(3,0,2),(2,4,5)]),(9,[(0,0,4),(2,3,5)]),(8,[(0,0,4),(2,3,5)]),(7,[(0,0,4),(0,1,2)]),(1,[(2,2,3),(0,0,1)]),(5,[(0,0,4),(2,2,5)]),(7,[(0,0,4),(1,3,5)]),(9,[(0,1,2),(1,3,4)]),(2,[(3,0,2),(2,4,5)]),(0,[(3,2,4),(0,0,1)]),(7,[(0,1,2),(0,0,4)]),(10,[(3,0,3),(0,1,2)]),(3,[(3,0,2),(2,4,5)]),(10,[(3,0,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(3,[(2,2,4)]),(4,[(2,1,3)]),(7,[(0,0,4),(2,3,5)]),(3,[(0,0,4),(2,2,5)]),(1,[(0,0,1),(2,2,3)]),(7,[(0,0,4),(1,0,3)]),(7,[(0,0,4),(3,0,3)]),(0,[(0,0,1),(3,2,4)]),(5,[(0,0,4),(0,0,2)]),(8,[(0,0,4),(3,0,3)]),(9,[(0,0,4)]),(5,[(3,0,2),(0,0,4)]),(8,[(3,0,3),(0,0,4)]),(5,[(3,0,2),(3,0,4)]),(2,[(3,0,2),(0,0,4)]),(2,[(0,0,4),(3,0,2)]),(9,[(0,0,4),(0,1,2)]),(9,[(3,0,3),(0,1,2)]),(3,[(3,0,2),(0,0,4)]),(8,[(0,1,2),(3,0,3)]),(8,[(3,0,3),(0,1,2)]),(10,[(0,1,2),(3,0,3)]),(2,[(3,0,2),(2,2,4)]),(5,[(3,0,2),(1,2,4)]),(5,[(2,2,4),(1,0,2)]),(2,[(2,2,4),(3,0,2)]),(9,[(2,3,4),(0,1,2)]),(9,[(3,0,3)]),(2,[(3,0,2),(2,2,3)]),(3,[(3,0,2),(2,2,3)]),(5,[(3,0,2),(2,2,3)]),(5,[(2,2,3),(1,0,2)]),(2,[(2,2,3),(3,0,2)]),(3,[(2,2,3),(3,0,2)]),(3,[(2,2,3)]),(5,[(2,2,3),(3,0,2)]),(0,[(2,2,3)]),(8,[(3,0,3),(2,3,4)]),(5,[(2,2,4),(3,0,2)]),(8,[(2,3,4),(3,0,3)]),(9,[(2,3,4)]),(3,[(2,2,4),(3,0,2)]),(2,[(1,0,3)]),(3,[(1,0,3)]),(7,[(1,0,3)]),(2,[(1,0,3),(0,0,4)]),(3,[(1,0,3),(0,0,4)]),(5,[(1,0,3),(0,0,4)]),(7,[(1,0,3),(0,0,4)]),(8,[(2,0,4)]),(5,[(1,0,3),(3,0,4)]),(5,[(0,0,4),(1,0,3)]),(2,[(0,0,4),(1,0,3)]),(9,[(0,1,2),(0,0,4)]),(8,[(0,1,2),(2,0,4)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,0,1),(0,2,3)]),(9,[(0,1,2),(3,0,4)]),(1,[(0,0,1),(1,2,3)]),(1,[(0,0,1),(0,2,3)]),(10,[(0,1,2),(1,0,4)]),(10,[(0,1,2),(3,0,4)]),(10,[(1,0,4),(0,1,2)]),(8,[(0,0,4),(0,1,2)]),(3,[(0,0,4),(1,0,3)]),(0,[(0,1,2)]),(8,[(0,2,3),(2,0,4)]),(9,[(0,0,4),(0,2,3)]),(0,[(0,2,3),(0,1,2)]),(0,[(0,1,2),(0,2,3)]),(7,[(1,0,3),(3,0,4)]),(0,[(0,2,3)]),(1,[(1,2,3),(0,0,1)]),(1,[(2,0,1),(2,2,3)]),(1,[(3,0,1),(2,2,3)]),(10,[(3,0,3),(3,4,5)]),(9,[(0,0,4),(1,3,4)]),(8,[(0,3,4),(3,0,4)]),(8,[(0,0,4),(3,3,4)]),(10,[(1,0,4)]),(8,[(0,0,4)]),(2,[(1,0,3),(3,0,4)]),(3,[(1,0,3),(3,0,4)]),(8,[(3,0,4)]),(5,[(3,0,4),(1,0,3)]),(2,[(3,0,4),(1,0,3)]),(8,[(0,1,2),(3,0,4)]),(1,[(0,2,3),(0,0,1)]),(8,[(3,0,4),(0,1,2)]),(3,[(3,0,4),(1,0,3)]),(1,[(0,1,2)]),(8,[(0,2,3)]),(7,[(3,0,4),(1,0,3)]),(9,[(3,0,4),(0,2,3)]),(8,[(0,0,3),(0,0,4)]),(8,[(3,0,4),(3,0,3)]),(9,[(3,0,4),(2,3,4)]),(9,[(3,0,4),(0,3,4)]),(9,[(2,3,4),(3,0,4)]),(1,[(0,2,3)]),(8,[(3,0,4),(2,3,4)]),(8,[(3,0,4),(0,3,4)]),(0,[(1,2,4),(0,0,1)]),(1,[(2,2,3),(2,0,1)]),(1,[(2,2,3),(3,0,1)]),(7,[(0,1,2),(1,0,3)]),(2,[(1,0,3),(0,2,5)]),(5,[(0,2,3),(1,0,5)]),(5,[(3,0,2),(0,3,5)]),(5,[(3,0,2),(3,3,5)]),(9,[(0,1,2),(2,3,4)]),(9,[(0,1,2),(0,3,4)]),(2,[(0,2,4),(1,0,3)]),(5,[(0,2,4),(3,0,3)]),(8,[(0,1,2),(0,3,4)]),(2,[(1,0,3),(0,2,4)]),(5,[(1,0,3),(2,2,4)]),(5,[(1,0,3),(3,2,4)]),(2,[(1,0,3),(2,2,4)]),(5,[(1,0,3),(0,2,4)]),(5,[(1,0,3),(1,2,4)]),(2,[(2,2,4),(1,0,3)]),(5,[(2,2,4),(3,0,3)]),(8,[(2,3,4),(0,1,2)]),(2,[(0,1,2),(1,0,3)]),(3,[(0,1,2),(1,0,3)]),(1,[(0,0,1),(2,2,4)]),(6,[]),(5,[(1,0,3),(2,0,2)]),(5,[(1,0,2),(1,0,3)]),(9,[(0,2,3),(1,0,5)]),(7,[(1,0,2),(1,0,3)]),(7,[(1,0,3),(2,0,2)]),(1,[(3,1,2)]),(5,[(1,0,3),(1,0,2)]),(8,[(0,2,3),(0,0,5)]),(5,[(2,0,2),(1,0,3)]),(7,[(2,0,2),(1,0,3)]),(9,[(0,2,3),(2,0,5)]),(7,[(1,0,3),(1,0,2)]),(2,[(1,0,3),(0,1,2)]),(3,[(1,0,3),(0,1,2)]),(9,[(0,2,3)]),(8,[(0,2,3),(0,0,3)]),(5,[(1,0,3),(0,2,5)]),(3,[(1,0,3),(0,2,5)]),(7,[(1,0,3),(0,4,5)]),(9,[(1,3,4)]),(7,[(1,0,3),(3,4,5)]),(8,[(0,0,3),(3,3,4)]),(9,[(0,3,4)]),(7,[(1,0,3),(0,1,2)]),(8,[(0,3,4)]),(5,[(0,2,4),(1,0,3)]),(3,[(0,2,4),(1,0,3)]),(8,[(2,3,4)]),(5,[(2,2,4),(1,0,3)]),(3,[(2,2,4),(1,0,3)]),(2,[(0,0,4)]),(3,[(0,0,4)]),(5,[(0,0,2),(3,4,5)]),(5,[(2,2,4),(2,0,5)]),(2,[(0,0,4),(2,2,5)]),(0,[(0,0,1),(2,2,3)]),(5,[(2,2,3),(1,2,4)]),(5,[(2,2,3),(2,2,4)]),(0,[(2,2,3),(0,0,1)]),(8,[(0,1,2),(0,0,4)]),(5,[(2,2,3),(1,0,5)]),(2,[(0,0,4),(2,2,3)]),(5,[(0,0,4),(0,2,3)]),(5,[(2,2,3),(2,0,4)]),(2,[(2,2,3)]),(2,[(2,2,3),(0,0,4)]),(5,[(2,2,3),(3,0,4)]),(10,[(2,3,4),(0,1,2)]),(5,[(1,0,2),(0,4,5)]),(5,[(0,2,4),(3,0,4)]),(5,[(0,0,4),(3,2,4)]),(2,[(0,1,2)]),(3,[(0,1,2)]),(5,[(0,0,4),(1,2,5)]),(4,[]),(8,[(0,2,3),(0,0,4)]),(8,[(0,0,4),(0,2,3)]),(10,[(0,2,3)]),(3,[(0,0,4),(0,1,2)]),(10,[(2,3,4),(1,0,5)]),(8,[(0,0,4),(1,3,5)]),(5,[(2,2,3),(0,0,4)]),(3,[(2,2,3),(0,0,4)]),(2,[(1,0,4)]),(3,[(1,0,4)]),(8,[(1,0,4)]),(8,[(0,1,2),(1,0,4)]),(8,[(1,0,4),(0,1,2)]),(9,[(0,1,2),(1,0,4)]),(2,[(1,0,4),(2,2,3)]),(5,[(1,0,4),(0,2,3)]),(2,[(2,2,3),(1,0,4)]),(2,[(0,2,4),(1,0,4)]),(5,[(1,0,4),(2,2,4)]),(2,[(1,0,4),(0,2,5)]),(5,[(0,2,4),(1,0,5)]),(5,[(3,0,2),(3,4,5)]),(5,[(0,0,2),(1,4,5)]),(8,[(0,2,3),(1,0,4)]),(9,[(1,0,4)]),(5,[(2,2,3),(1,0,4)]),(3,[(2,2,3),(1,0,4)]),(8,[(0,3,4),(1,0,4)]),(5,[(0,2,4),(1,0,4)]),(3,[(0,2,4)]),(8,[(1,0,4),(0,3,5)]),(5,[(1,0,4),(0,2,5)]),(3,[(1,0,4),(0,2,5)]),(2,[(2,0,4)]),(3,[(2,0,4)]),(5,[(0,2,4),(2,0,5)]),(8,[(2,0,4),(2,3,5)]),(2,[(2,0,4),(2,2,5)]),(5,[(2,0,4),(2,2,5)]),(10,[(0,1,2),(0,3,4)]),(3,[(2,0,4),(2,2,5)]),(7,[(2,0,4),(3,0,3)]),(7,[(2,0,4),(1,3,5)]),(9,[(2,0,4),(2,3,5)]),(8,[(3,0,3),(3,4,5)]),(7,[(2,0,4),(0,1,2)]),(8,[(2,0,4),(0,1,2)]),(9,[(0,1,2),(2,0,4)]),(2,[(2,2,3),(2,0,4)]),(9,[(2,0,4),(0,1,2)]),(2,[(2,0,4),(2,2,3)]),(5,[(2,0,4),(0,2,3)]),(8,[(2,0,4),(0,2,3)]),(3,[(2,0,4),(0,1,2)]),(9,[(2,0,4)]),(7,[(2,0,4),(2,3,5)]),(7,[(3,0,3),(2,0,4)]),(8,[(1,0,3),(1,0,4)]),(9,[(2,1,2),(0,0,4)]),(9,[(3,1,2),(0,0,4)]),(9,[(3,1,3),(0,0,4)]),(9,[(3,1,4),(0,0,4)]),(9,[(0,2,4),(0,0,4)]),(5,[(2,0,4),(2,2,3)]),(3,[(2,0,4),(2,2,3)]),(2,[(3,0,4)]),(3,[(3,0,4)]),(5,[(2,2,4),(1,0,5)]),(8,[(3,0,4),(2,3,5)]),(2,[(3,0,4),(2,2,5)]),(3,[(3,0,4),(2,2,5)]),(9,[(3,0,4),(2,3,5)]),(8,[(2,3,4),(1,0,5)]),(7,[(0,1,2),(3,0,4)]),(2,[(3,0,4),(2,2,3)]),(5,[(3,0,4),(0,2,3)]),(2,[(2,2,3),(3,0,4)]),(5,[(2,0,2),(2,4,5)]),(2,[(0,2,4),(3,0,4)]),(2,[(3,0,4),(0,2,4)]),(5,[(3,0,4),(2,2,4)]),(5,[(3,0,4),(0,2,4)]),(5,[(2,2,4),(1,0,4)]),(2,[(2,2,4),(3,0,4)]),(5,[(3,0,4),(1,2,5)]),(8,[(0,2,3),(3,0,4)]),(8,[(3,0,4),(0,2,3)]),(3,[(2,2,3),(3,0,4)]),(8,[(2,3,4),(1,0,4)]),(3,[(2,2,4),(2,2,3)]),(7,[(2,1,2),(0,0,4)]),(7,[(3,1,2),(0,0,4)]),(5,[(2,2,4),(3,0,4)]),(8,[(2,3,4),(3,0,4)]),(3,[(2,2,4),(3,0,4)]),(2,[(2,2,3),(1,0,5)]),(7,[(3,0,3),(0,1,2)]),(8,[(1,0,3),(0,1,2)]),(8,[(0,1,2),(1,0,3)]),(5,[(3,0,3),(2,2,5)]),(7,[(0,1,2),(3,0,3)]),(8,[(0,1,2),(2,3,4)]),(2,[(2,2,3),(2,2,4)]),(2,[(2,2,4),(2,2,3)]),(2,[(0,2,4)]),(10,[(0,1,2),(1,0,3)]),(8,[(0,3,4),(0,1,2)]),(2,[(2,2,4)]),(2,[(0,0,2),(0,1,5)]),(7,[(0,0,2)]),(3,[(0,1,2),(1,0,5)]),(7,[(1,0,2)]),(8,[(0,2,3),(1,0,5)]),(2,[(0,1,2),(1,0,5)]),(8,[(0,2,3),(2,0,5)]),(3,[(0,1,2),(2,0,5)]),(7,[(2,0,2)]),(2,[(0,1,2),(2,0,5)]),(8,[(0,2,3),(3,0,5)]),(7,[(3,0,2),(1,4,5)]),(7,[(3,0,2),(2,4,5)]),(2,[(3,0,2),(0,1,5)]),(7,[(3,0,2)]),(7,[(0,2,4),(1,0,5)]),(7,[(0,2,4),(2,0,5)]),(8,[(0,2,3),(0,4,5)]),(2,[(0,1,2),(0,4,5)]),(7,[(0,2,4)]),(8,[(0,2,3),(1,4,5)]),(2,[(0,1,2),(1,4,5)]),(7,[(1,2,4)]),(8,[(0,2,3),(3,4,5)]),(2,[(0,1,2),(3,4,5)]),(7,[(2,2,4)]),(8,[(0,2,3),(2,4,5)]),(2,[(0,1,2),(2,4,5)]),(7,[(3,2,4)]),(3,[(2,2,3),(1,0,5)]),(7,[(3,0,3)]),(8,[(1,0,3)]),(8,[(1,0,3),(1,3,4)]),(3,[(2,2,3),(2,2,4)]),(5,[(2,2,4),(2,2,3)]),(8,[(0,3,4),(1,0,5)]),(10,[(1,0,3)]),(7,[(2,0,4),(0,0,4)]),(8,[(0,3,4),(2,0,5)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[]],[9,11,13,24,26,27,28,29,36,39,46,47,52,55,56,58],[1,4,8,10,12,15,20,30,31,37,42,43,44,45,59,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [0x200,0x800,0x2000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x1000000000,0x8000000000,0x400000000000,0x800000000000,0x10000000000000,0x80000000000000,0x100000000000000,0x400000000000000]
def n74_QM : List Nat := [2,16,0x100,0x400,0x1000,0x8000,0x100000,0x40000000,0x80000000,0x2000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x800000000000000,0x2000000000000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 427 427 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d0_0 : List (List Nat) := [[w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l0_0 : LevelN true n74_T 0 n74_d0_0 :=
  levelZero (by decide +kernel)
def n74_d0 : List (List Nat) := n74_d0_0
theorem n74_l0 : LevelN true n74_T 0 n74_d0 := n74_l0_0
def n74_x0 := toC16 n74_d0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len0 : 1 = n74_d0.length := by decide +kernel
def n74_d1_0 : List (List Nat) := [[w95,w143],[w79,w129],[w79,w134],[w93,w142],[w94,w143],[w96,w143],[w78,w128],[w57,w250],[w75,w129],[w80,w129],[w74,w129]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l1_0 : LevelN true n74_T 1 n74_d1_0 :=
  levelStep_fast (nl := 1) (nx := n74_x0) (hintWords 512 7 [0x1ab]) n74_cfg n74_l0 n74_len0 rfl (by decide +kernel)
def n74_d1 : List (List Nat) := n74_d1_0
theorem n74_l1 : LevelN true n74_T 1 n74_d1 := n74_l1_0
def n74_x1 := toC16 n74_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len1 : 11 = n74_d1.length := by decide +kernel
def n74_d2_0 : List (List Nat) := [[w119,w143,w252],[w125,w143,w214],[w125,w143,w241],[w11,w79,w125],[w31,w93,w143],[w93,w143,w239],[w107,w125,w143],[w79,w92,w245],[w13,w79,w125],[w79,w129,w143],[w79,w92,w220],[w79,w98,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_0 : LevelN true n74_T 2 n74_d2_0 :=
  levelStep_fast (nl := 11) (nx := n74_x1) (hintWords 512 7 [0x6b35bac32eb35665]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2_1 : List (List Nat) := [[w79,w129,w207],[w79,w129,w237],[w11,w79,w129],[w79,w125,w129],[w79,w129],[w93,w143,w259],[w129,w142,w259],[w129,w143,w260],[w79,w129,w259],[w101,w143,w239],[w125,w142,w239],[w11,w101,w142]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_1 : LevelN true n74_T 2 n74_d2_1 :=
  levelStep_fast (nl := 11) (nx := n74_x1) (hintWords 512 7 [0x6b8cbacd5eb35dae,0x1ae]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2_2 : List (List Nat) := [[w11,w102,w143],[w125,w152,w222],[w125,w143,w240],[w125,w143,w210],[w125,w143,w242],[w125,w143,w231],[w78,w133,w246],[w126,w143,w239],[w52,w209,w246],[w52,w73,w246],[w52,w111,w246],[w2,w79,w130]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_2 : LevelN true n74_T 2 n74_d2_2 :=
  levelStep_fast (nl := 11) (nx := n74_x1) (hintWords 512 7 [0x1976265d81975fab,0x1ac]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2_3 : List (List Nat) := [[w57,w72,w246],[w133,w144,w250],[w2,w59,w250],[w2,w79,w133],[w129,w143,w250],[w72,w77,w129],[w129,w143,w215],[w131,w143,w259],[w79,w129,w246],[w2,w79,w129],[w2,w79,w132],[w79,w133,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_3 : LevelN true n74_T 2 n74_d2_3 :=
  levelStep_fast (nl := 11) (nx := n74_x1) (hintWords 512 7 [0x6b359b2d66cb65b2,0x1acd61975865]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2_4 : List (List Nat) := [[w79,w129,w133],[w66,w72,w129],[w2,w75,w133],[w129,w143,w261],[w2,w80,w133],[w129,w143,w213],[w79,w129,w156],[w129,w143,w232],[w2,w74,w133],[w79,w129,w181],[w129,w156,w187],[w41,w69,w129]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_4 : LevelN true n74_T 2 n74_d2_4 :=
  levelStep_fast (nl := 11) (nx := n74_x1) (hintWords 512 7 [0x6cccbb4da6c367b3,0xda6d76a65]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2 : List (List Nat) := ((n74_d2_0 ++ n74_d2_1) ++ (n74_d2_2 ++ (n74_d2_3 ++ n74_d2_4)))
theorem n74_l2 : LevelN true n74_T 2 n74_d2 := (LevelN_append (LevelN_append n74_l2_0 n74_l2_1) (LevelN_append n74_l2_2 (LevelN_append n74_l2_3 n74_l2_4)))
def n74_x2 := toC16 n74_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len2 : 60 = n74_d2.length := by decide +kernel
def n74_d3_0 : List (List Nat) := [[w17,w118,w143,w252],[w90,w127,w136,w143],[w72,w125,w224,w246],[w21,w125,w143,w202],[w125,w143,w151,w202],[w55,w72,w202,w246],[w32,w125,w143,w202],[w100,w143,w202,w207],[w31,w125,w143,w202],[w101,w143,w202,w207],[w79,w125,w202,w207],[w36,w125,w143,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x1553655d6eb0abab,0x1ae]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_1 : List (List Nat) := [[w125,w143,w207,w239],[w125,w143,w239,w246],[w125,w143,w152,w202],[w31,w125,w143,w239],[w125,w143,w202,w239],[w125,w143,w239],[w31,w125,w143,w217],[w31,w87,w125,w143],[w79,w92,w207,w237],[w101,w143,w227,w237],[w72,w101,w143,w237],[w79,w125,w227,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_1 : LevelN true n74_T 3 n74_d3_1 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x197606532ebcca65,0x6ccabb22aec5369b]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_2 : List (List Nat) := [[w11,w79,w125,w143],[w79,w125,w220,w237],[w79,w90,w125,w237],[w79,w125,w237,w245],[w11,w79,w125,w207],[w11,w79,w125,w237],[w11,w79,w125],[w129,w143,w207,w259],[w125,w129,w143,w259],[w129,w143,w259],[w125,w143,w239,w259],[w11,w101,w143,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_2 : LevelN true n74_T 3 n74_d3_2 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x6bb6db2d76bb6bb4,0x6dccbbbdd6e771b7,0x6f4cbbc32ee8ca65,0x70781bcddeff69be,0x70b81bc]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_3 : List (List Nat) := [[w11,w125,w142,w259],[w11,w125,w143,w260],[w11,w79,w125,w259],[w125,w152,w227,w237],[w31,w97,w143,w207],[w30,w31,w92,w143],[w31,w125,w143,w222],[w31,w129,w143,w207],[w49,w125,w156,w202],[w67,w125,w175,w202],[w20,w125,w143,w202],[w33,w125,w143,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_3 : LevelN true n74_T 3 n74_d3_3 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x70f5bbed770b83bd,0x26f8bc44df137fae,0x38fc6]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_4 : List (List Nat) := [[w125,w152,w156,w202],[w125,w143,w156,w239],[w27,w125,w143,w202],[w125,w143,w181,w239],[w43,w125,w156,w202],[w41,w125,w156,w239],[w61,w125,w176,w202],[w61,w125,w181,w239],[w156,w178,w192,w202],[w162,w207,w224,w246],[w72,w162,w202,w246],[w143,w162,w202,w204]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_4 : LevelN true n74_T 3 n74_d3_4 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x2ad52aa549979065]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_5 : List (List Nat) := [[w72,w99,w224,w246],[w99,w143,w202,w225],[w7,w72,w162,w237],[w7,w99,w141,w143],[w99,w143,w202,w229],[w99,w143,w202,w208],[w72,w101,w156,w237],[w101,w143,w230,w237],[w28,w101,w143,w237],[w101,w150,w156,w237],[w11,w78,w127,w246],[w34,w127,w143,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_5 : LevelN true n74_T 3 n74_d3_5 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0xe4954aa55]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_6 : List (List Nat) := [[w31,w126,w143,w202],[w6,w127,w143,w239],[w143,w161,w202,w204],[w37,w90,w127,w143],[w90,w143,w218,w259],[w31,w90,w143,w218],[w90,w106,w127,w143],[w143,w159,w218,w246],[w52,w56,w199,w246],[w52,w143,w218,w246],[w73,w90,w143,w246],[w90,w143,w218,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_6 : LevelN true n74_T 3 n74_d3_6 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x73396552a95795ca,0x1cc]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_7 : List (List Nat) := [[w77,w90,w143,w218],[w17,w52,w56,w246],[w90,w127,w143,w183],[w90,w127,w143,w182],[w52,w127,w147,w246],[w12,w52,w56,w246],[w52,w127,w158,w246],[w52,w56,w86,w246],[w130,w143,w207,w252],[w58,w72,w127,w246],[w56,w72,w130,w246],[w2,w130,w143,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_7 : LevelN true n74_T 3 n74_d3_7 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x1ce4df34aa55]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_8 : List (List Nat) := [[w79,w127,w130,w246],[w72,w127,w149,w246],[w18,w56,w72,w246],[w59,w144,w207,w246],[w57,w143,w207,w246],[w72,w133,w144,w246],[w2,w59,w72,w246],[w129,w143,w227,w246],[w2,w133,w143,w260],[w72,w129,w143,w246],[w2,w133,w143,w250],[w2,w72,w77,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_8 : LevelN true n74_T 3 n74_d3_8 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x6fba3cfe7f439fce,0x743a7d4e7f4fa5be,0xe9753a5d1]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_9 : List (List Nat) := [[w129,w143,w207,w255],[w77,w129,w143,w207],[w2,w133,w143,w215],[w1,w133,w143,w259],[w2,w79,w133,w207],[w129,w143,w246,w259],[w2,w79,w133,w246],[w2,w129,w143,w259],[w2,w132,w143,w259],[w2,w133,w142,w259],[w2,w79,w133,w143],[w2,w79,w133,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_9 : LevelN true n74_T 3 n74_d3_9 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x157add2eaf53abbe,0x26fb065ebf5ccbb7,0x76b7fb4e96f7b2a9,0x1d9]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_10 : List (List Nat) := [[w2,w79,w133],[w7,w129,w143,w246],[w72,w129,w156,w246],[w2,w66,w72,w133],[w129,w143,w230,w246],[w2,w133,w143,w261],[w129,w143,w207,w256],[w66,w129,w143,w207],[w2,w133,w143,w213],[w129,w143,w156,w259],[w2,w79,w133,w156],[w129,w143,w178,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_10 : LevelN true n74_T 3 n74_d3_10 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x777b9dc4deefb7d8,0x783b9e0ef77fbdde,0x3c5e1ef784cbdd]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_11 : List (List Nat) := [[w2,w133,w143,w232],[w129,w143,w181,w259],[w2,w79,w133,w181],[w41,w129,w156,w259],[w2,w133,w156,w187],[w2,w41,w69,w133],[w61,w129,w181,w259],[w14,w17,w101,w143],[w7,w17,w103,w143],[w7,w9,w127,w162],[w7,w15,w99,w143],[w7,w131,w143,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_11 : LevelN true n74_T 3 n74_d3_11 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 512 7 [0x79553e4f2197c7e2,0x2ad53dff3797ccaa,0x758aa55]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3_12 : List (List Nat) := [[w7,w133,w143,w253],[w0,w59,w127,w246],[w7,w133,w143,w249],[w7,w59,w127,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_12 : LevelN true n74_T 3 n74_d3_12 :=
  levelStep_fast (nl := 60) (nx := n74_x2) (hintWords 128 9 [85]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3 : List (List Nat) := (((n74_d3_0 ++ (n74_d3_1 ++ n74_d3_2)) ++ (n74_d3_3 ++ (n74_d3_4 ++ n74_d3_5))) ++ ((n74_d3_6 ++ (n74_d3_7 ++ n74_d3_8)) ++ ((n74_d3_9 ++ n74_d3_10) ++ (n74_d3_11 ++ n74_d3_12))))
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := (LevelN_append (LevelN_append (LevelN_append n74_l3_0 (LevelN_append n74_l3_1 n74_l3_2)) (LevelN_append n74_l3_3 (LevelN_append n74_l3_4 n74_l3_5))) (LevelN_append (LevelN_append n74_l3_6 (LevelN_append n74_l3_7 n74_l3_8)) (LevelN_append (LevelN_append n74_l3_9 n74_l3_10) (LevelN_append n74_l3_11 n74_l3_12))))
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 148 = n74_d3.length := by decide +kernel
def n74_d4_0 : List (List Nat) := [[w17,w127,w143,w197,w252],[w90,w127,w143,w243,w246],[w127,w135,w143,w243,w259],[w12,w90,w127,w135,w143],[w90,w116,w127,w143,w233],[w84,w90,w127,w143,w233],[w90,w127,w135,w143,w243],[w127,w135,w143,w159,w233],[w52,w127,w135,w143,w233],[w90,w127,w143,w170,w233],[w60,w90,w127,w143,w233],[w72,w127,w135,w156,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x359ab]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_1 : List (List Nat) := [[w127,w135,w143,w230,w243],[w127,w135,w143,w227,w243],[w72,w127,w135,w143,w243],[w127,w135,w143,w201,w207],[w12,w127,w135,w143,w207],[w143,w167,w202,w207,w246],[w125,w143,w207,w224,w246],[w70,w125,w143,w207,w246],[w125,w143,w202,w227,w246],[w72,w125,w143,w202,w246],[w125,w143,w202,w207,w255],[w77,w125,w143,w202,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_1 : LevelN true n74_T 4 n74_d4_1 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x6c75bb0d7ebb5a33,0x1ae]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_2 : List (List Nat) := [[w125,w143,w202,w207,w258],[w35,w125,w143,w202,w207],[w125,w143,w202,w204,w246],[w125,w143,w202,w207,w259],[w31,w125,w143,w202,w207],[w31,w125,w143,w202,w246],[w31,w125,w143,w202],[w92,w143,w207,w237,w259],[w101,w143,w207,w237],[w125,w143,w227,w237,w259],[w72,w125,w143,w237,w259],[w79,w125,w143,w207,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_2 : LevelN true n74_T 4 n74_d4_2 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x6d3669cd9ecd37b2,0xcf71b7d9ed937b5,0x6f779bbdd6bb7233,0x2753c6523a6f7fbe,0x154aa552aed383c0,0x387c2e0a6f85c0]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_3 : List (List Nat) := [[w79,w125,w207,w237],[w11,w125,w143,w207,w259],[w11,w125,w143,w259],[w125,w143,w203,w207,w246],[w125,w143,w152,w207,w237],[w21,w125,w143,w207,w237],[w31,w125,w143,w207,w244],[w31,w125,w143,w203,w207],[w31,w92,w143,w207,w237],[w31,w125,w143,w227,w237],[w31,w72,w125,w143,w237],[w31,w125,w143,w202,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_3 : LevelN true n74_T 4 n74_d4_3 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x71f8db5dfa7b8bc4,0x26f8e65dbf2b93c8,0x738cbbce6a6f99cb,0x74b93d1e1f439e65,0x75367b3e9a6f5db9,0x26fabd2]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_4 : List (List Nat) := [[w11,w31,w125,w143,w207],[w30,w31,w125,w143,w237],[w45,w156,w192,w237,w246],[w156,w175,w192,w202,w246],[w49,w125,w156,w207,w237],[w125,w156,w175,w202,w256],[w125,w156,w186,w207,w237],[w66,w125,w156,w175,w202],[w67,w125,w175,w207,w237],[w125,w156,w175,w202,w257],[w47,w125,w156,w175,w202],[w125,w156,w175,w202,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_4 : LevelN true n74_T 4 n74_d4_4 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x75fa9b34decfadb6,0x763b1d7]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_5 : List (List Nat) := [[w35,w125,w156,w175,w202],[w72,w125,w156,w202,w246],[w125,w143,w202,w230,w246],[w125,w143,w202,w207,w256],[w66,w125,w143,w202,w207],[w31,w125,w143,w156,w202],[w28,w125,w143,w202,w246],[w125,w143,w178,w202,w207],[w31,w125,w143,w181,w202],[w125,w156,w185,w202,w246],[w31,w41,w125,w156,w202],[w61,w125,w175,w202,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_5 : LevelN true n74_T 4 n74_d4_5 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x777b9d9edf67b5d9,0x367e0eff7bbbdd]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_6 : List (List Nat) := [[w31,w61,w125,w181,w202],[w139,w156,w181,w202,w246],[w125,w150,w156,w202,w246],[w125,w156,w157,w181,w202],[w125,w156,w179,w202,w207],[w156,w181,w192,w202,w246],[w47,w125,w156,w181,w202],[w125,w156,w175,w178,w202],[w100,w156,w181,w202,w207],[w125,w156,w180,w202,w207],[w143,w162,w202,w207,w246],[w99,w143,w207,w224,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_6 : LevelN true n74_T 4 n74_d4_6 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x2b365e3f1ecfc5e1,0x1e7f279bcbe4]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_7 : List (List Nat) := [[w70,w99,w143,w207,w246],[w99,w143,w202,w227,w246],[w72,w99,w143,w202,w246],[w99,w143,w200,w202,w207],[w6,w99,w143,w202,w207],[w99,w143,w202,w204,w207],[w99,w143,w202,w204,w246],[w99,w143,w202,w204],[w7,w99,w143,w202,w207],[w31,w99,w143,w202,w246],[w143,w162,w204,w207,w237],[w76,w99,w143,w204,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_7 : LevelN true n74_T 4 n74_d4_7 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x15539b232f9fcbe8,0x27136554e6d171e6,0x79939b3]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_8 : List (List Nat) := [[w7,w143,w162,w207,w237],[w7,w99,w143,w227,w237],[w7,w72,w99,w143,w237],[w7,w76,w99,w143,w207],[w99,w143,w203,w207,w246],[w156,w175,w189,w202,w246],[w72,w99,w156,w202,w246],[w99,w143,w202,w230,w246],[w99,w143,w156,w202,w204],[w28,w99,w143,w202,w246],[w99,w143,w181,w202,w204],[w99,w156,w185,w202,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_8 : LevelN true n74_T 4 n74_d4_8 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x1578255e0154abe9,0xf67afd5e9]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_9 : List (List Nat) := [[w41,w99,w156,w202,w204],[w61,w99,w175,w202,w246],[w61,w99,w181,w202,w204],[w99,w150,w156,w202,w246],[w99,w156,w185,w204,w237],[w101,w143,w156,w207,w237],[w7,w72,w99,w156,w237],[w7,w99,w143,w230,w237],[w101,w143,w181,w207,w237],[w7,w28,w99,w143,w237],[w41,w101,w156,w207,w237],[w61,w101,w181,w207,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_9 : LevelN true n74_T 4 n74_d4_9 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x7bbda55f77b570b8,0x2a98e55f7957de55,0x156c7]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_10 : List (List Nat) := [[w7,w99,w150,w156,w237],[w31,w127,w143,w200,w202],[w78,w127,w202,w207,w246],[w127,w143,w202,w204,w258],[w6,w31,w127,w143,w202],[w35,w127,w143,w202,w204],[w143,w168,w202,w204,w246],[w56,w143,w202,w204,w246],[w127,w143,w204,w224,w246],[w70,w127,w143,w204,w246],[w127,w143,w202,w226,w246],[w71,w127,w143,w202,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_10 : LevelN true n74_T 4 n74_d4_10 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x7cfe5f24e7c449f0,0x7d539f4]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_11 : List (List Nat) := [[w127,w143,w202,w204,w255],[w77,w127,w143,w202,w204],[w81,w156,w193,w207,w246],[w42,w156,w193,w202,w246],[w156,w175,w190,w202,w246],[w156,w175,w188,w202,w246],[w127,w154,w175,w202,w246],[w67,w127,w175,w202,w246],[w127,w156,w175,w202,w248],[w127,w156,w175,w202,w211],[w49,w127,w156,w202,w246],[w127,w156,w175,w212,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_11 : LevelN true n74_T 4 n74_d4_11 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x1d7ec37d389c]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_12 : List (List Nat) := [[w127,w155,w175,w202,w246],[w68,w127,w175,w202,w246],[w50,w127,w156,w202,w246],[w127,w156,w180,w202,w204],[w68,w127,w181,w202,w204],[w66,w127,w143,w202,w204],[w29,w127,w143,w202,w246],[w127,w143,w178,w202,w204],[w127,w156,w179,w202,w204],[w12,w90,w127,w143,w259],[w12,w31,w90,w127,w143],[w90,w143,w207,w218,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_12 : LevelN true n74_T 4 n74_d4_12 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x3f1f719fd8aa55]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_13 : List (List Nat) := [[w86,w90,w127,w143,w259],[w31,w86,w90,w127,w143],[w31,w90,w143,w233,w237],[w127,w143,w159,w199,w246],[w52,w127,w143,w199,w246],[w90,w143,w218,w246],[w90,w127,w143,w223,w246],[w90,w127,w143,w199,w255],[w77,w90,w127,w143,w199],[w90,w127,w143,w233,w235],[w90,w127,w143,w148,w246],[w9,w90,w127,w143,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_13 : LevelN true n74_T 4 n74_d4_13 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 512 7 [0x7eff5f8fc95759f7,0x7f4aa65fbff3f5fc,0x7fffc552a957fffe]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_14 : List (List Nat) := [[w17,w90,w127,w143,w247],[w17,w90,w127,w143,w235],[w17,w127,w143,w159,w246],[w17,w52,w127,w143,w246],[w17,w90,w143,w168,w246],[w17,w90,w127,w143,w255],[w17,w77,w90,w127,w143],[w17,w90,w127,w143,w256],[w17,w66,w90,w127,w143],[w17,w90,w127,w143,w178],[w5,w17,w90,w127,w143],[w17,w90,w127,w156,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_14 : LevelN true n74_T 4 n74_d4_14 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x20180055]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_15 : List (List Nat) := [[w17,w90,w127,w145,w156],[w90,w127,w156,w181,w183],[w12,w127,w143,w164,w246],[w12,w90,w127,w143,w256],[w12,w66,w90,w127,w143],[w12,w90,w127,w143,w178],[w5,w12,w90,w127,w143],[w90,w127,w143,w147,w246],[w8,w90,w127,w143,w246],[w12,w90,w127,w143,w247],[w12,w90,w127,w143,w238],[w12,w127,w143,w159,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_15 : LevelN true n74_T 4 n74_d4_15 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x5580e0280460]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_16 : List (List Nat) := [[w12,w52,w127,w143,w246],[w12,w90,w143,w168,w246],[w12,w90,w127,w143,w255],[w12,w77,w90,w127,w143],[w12,w90,w127,w156,w179],[w12,w90,w127,w145,w156],[w90,w127,w156,w181,w182],[w90,w127,w143,w158,w246],[w86,w127,w143,w159,w246],[w52,w86,w127,w143,w246],[w86,w90,w127,w143,w255],[w77,w86,w90,w127,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_16 : LevelN true n74_T 4 n74_d4_16 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x156058086081203,0x7fdfe81a057f1fa]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_17 : List (List Nat) := [[w130,w143,w168,w207,w246],[w89,w130,w143,w207,w246],[w130,w143,w207,w246,w254],[w127,w143,w169,w207,w246],[w58,w127,w143,w207,w246],[w127,w130,w143,w227,w246],[w72,w127,w130,w143,w246],[w127,w130,w143,w246,w259],[w7,w127,w130,w143,w246],[w72,w127,w130,w156,w246],[w127,w130,w143,w230,w246],[w133,w143,w205,w207,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_17 : LevelN true n74_T 4 n74_d4_17 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x82e0a8220982207,51]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_18 : List (List Nat) := [[w127,w143,w149,w207,w246],[w10,w127,w143,w207,w246],[w18,w143,w168,w207,w246],[w18,w127,w143,w227,w246],[w18,w72,w127,w143,w246],[w133,w143,w144,w207,w246],[w2,w59,w143,w207,w246],[w2,w133,w143,w227,w246],[w2,w72,w133,w143,w246],[w2,w133,w143,w207,w255],[w2,w77,w133,w143,w207],[w2,w133,w143,w207,w259]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_18 : LevelN true n74_T 4 n74_d4_18 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x8420f83a0d8320c,0x8521384a1183a0f,0x84e1785a1185610,0xce1a72a1686618,0x86c33]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_19 : List (List Nat) := [[w2,w133,w143,w246,w259],[w2,w133,w143,w259],[w2,w7,w133,w143,w246],[w2,w31,w133,w143,w207],[w18,w72,w127,w156,w246],[w18,w127,w143,w230,w246],[w2,w72,w133,w156,w246],[w2,w133,w143,w230,w246],[w2,w133,w143,w207,w256],[w2,w66,w133,w143,w207],[w2,w133,w143,w156,w259],[w2,w133,w143,w178,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_19 : LevelN true n74_T 4 n74_d4_19 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x869cc26e1e8761c,0x886138809b87c9b,0x2709b1562488e22,0x8a22789a2526dd6,0x8b2268ae2a8a229,0x8be2e8a22d]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_20 : List (List Nat) := [[w2,w5,w133,w143,w207],[w2,w133,w143,w181,w259],[w2,w41,w133,w156,w259],[w2,w61,w133,w181,w259],[w2,w133,w145,w156,w207],[w122,w127,w143,w148,w246],[w9,w122,w127,w143,w246],[w17,w127,w143,w166,w246],[w17,w54,w127,w143,w246],[w17,w56,w122,w143,w246],[w7,w17,w104,w127,w143],[w7,w14,w17,w99,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_20 : LevelN true n74_T 4 n74_d4_20 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x8d2332a6328c630,0x8dc558d9102a635]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_21 : List (List Nat) := [[w7,w99,w127,w143,w148],[w7,w9,w99,w127,w143],[w7,w17,w127,w143,w162],[w7,w17,w56,w99,w143],[w99,w143,w204,w207,w234],[w7,w17,w115,w127,w143],[w1,w7,w133,w143,w246],[w127,w133,w143,w146,w246],[w0,w127,w133,w143,w246],[w7,w56,w133,w143,w246],[w7,w59,w127,w143,w246],[w7,w127,w133,w143,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_21 : LevelN true n74_T 4 n74_d4_21 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 1024 6 [0x156381563815455,0x8f21a8ee3a4fe39,0x1563e154558f23d,0x23e]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4_22 : List (List Nat) := [[w7,w77,w127,w133,w143],[w105,w143,w207,w233,w246],[w7,w127,w133,w143,w256],[w5,w7,w127,w133,w143],[w7,w127,w133,w145,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_22 : LevelN true n74_T 4 n74_d4_22 :=
  levelStep_fast (nl := 148) (nx := n74_x3) (hintWords 128 9 [85]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4 : List (List Nat) := ((((n74_d4_0 ++ n74_d4_1) ++ (n74_d4_2 ++ (n74_d4_3 ++ n74_d4_4))) ++ ((n74_d4_5 ++ (n74_d4_6 ++ n74_d4_7)) ++ (n74_d4_8 ++ (n74_d4_9 ++ n74_d4_10)))) ++ (((n74_d4_11 ++ (n74_d4_12 ++ n74_d4_13)) ++ (n74_d4_14 ++ (n74_d4_15 ++ n74_d4_16))) ++ ((n74_d4_17 ++ (n74_d4_18 ++ n74_d4_19)) ++ (n74_d4_20 ++ (n74_d4_21 ++ n74_d4_22)))))
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n74_l4_0 n74_l4_1) (LevelN_append n74_l4_2 (LevelN_append n74_l4_3 n74_l4_4))) (LevelN_append (LevelN_append n74_l4_5 (LevelN_append n74_l4_6 n74_l4_7)) (LevelN_append n74_l4_8 (LevelN_append n74_l4_9 n74_l4_10)))) (LevelN_append (LevelN_append (LevelN_append n74_l4_11 (LevelN_append n74_l4_12 n74_l4_13)) (LevelN_append n74_l4_14 (LevelN_append n74_l4_15 n74_l4_16))) (LevelN_append (LevelN_append n74_l4_17 (LevelN_append n74_l4_18 n74_l4_19)) (LevelN_append n74_l4_20 (LevelN_append n74_l4_21 n74_l4_22)))))
def n74_x4 := toC16 n74_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len4 : 269 = n74_d4.length := by decide +kernel
def n74_d5_0 : List (List Nat) := [[w108,w143,w207,w233,w237,w246],[w17,w127,w143,w156,w181,w252],[w17,w127,w156,w181,w197,w252],[w17,w41,w127,w156,w181,w252],[w17,w61,w127,w156,w181,w252],[w90,w127,w135,w143,w233,w246],[w127,w135,w143,w207,w243,w246],[w7,w127,w135,w156,w181,w243],[w7,w127,w135,w143,w181,w233],[w7,w61,w127,w135,w181,w233],[w12,w90,w127,w135,w156,w181],[w90,w116,w127,w156,w181,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_0 : LevelN true n74_T 5 n74_d5_0 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 512 7 [0x12c95ab149275623,0x6b447ac2c1575854,0x6bf5c63]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_1 : List (List Nat) := [[w84,w90,w127,w156,w181,w233],[w90,w127,w135,w156,w181,w243],[w90,w127,w135,w143,w156,w233],[w90,w127,w135,w143,w181,w233],[w90,w127,w135,w143,w233],[w41,w90,w127,w135,w156,w233],[w61,w90,w127,w135,w181,w233],[w127,w135,w143,w156,w207,w243],[w127,w135,w143,w181,w207,w243],[w127,w135,w143,w207,w243],[w41,w127,w135,w156,w207,w243],[w61,w127,w135,w181,w207,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_1 : LevelN true n74_T 5 n74_d5_1 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 512 7 [0x6c35e643217763b0,0x1535c65d9ec8b65b,0x15763b5da168b454,0x6b46633dbed8a854,0x6ef75b9dc0cc67b1,0x6633]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_2 : List (List Nat) := [[w64,w127,w135,w156,w181,w243],[w125,w143,w202,w207,w246],[w125,w143,w204,w207,w237,w246],[w125,w143,w207,w237,w259],[w31,w125,w143,w207,w237,w246],[w31,w125,w143,w207,w237],[w156,w175,w192,w207,w237,w246],[w125,w156,w175,w207,w237,w256],[w66,w125,w156,w175,w207,w237],[w125,w156,w175,w207,w237,w257],[w47,w125,w156,w175,w207,w237],[w125,w156,w175,w202,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_2 : LevelN true n74_T 5 n74_d5_2 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 512 7 [0x26532994ca6531bc,0x70b83c0dfefb7a9a,0x71f8dc5e270ce271,0x11c8fc53427393c8,0x73799cb4e91f9447,0x26f8dcf4ff393e9f,0x2753a9d3474537d0,0x74cd0684ef23a471,0x168b5d6ea91d3bd4,0x727b5c7ecf63ae5a,0x787c1dfef777b9db,0x297bde5f278fc495,0x79bcbe4f17814ea6,0x1e7]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_3 : List (List Nat) := [[w125,w143,w156,w202,w207,w246],[w125,w143,w181,w202,w207,w246],[w41,w125,w156,w202,w207,w246],[w61,w125,w181,w202,w207,w246],[w64,w125,w156,w181,w202,w246],[w125,w156,w181,w202,w207,w256],[w66,w125,w156,w181,w202,w207],[w125,w156,w175,w181,w202,w246],[w125,w156,w178,w181,w202,w207],[w5,w125,w156,w181,w202,w207],[w125,w156,w181,w202,w207,w258],[w35,w125,w156,w181,w202,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_3 : LevelN true n74_T 5 n74_d5_3 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 512 7 [0x7bbdbecf5fabd3e8,0x7cfe471f8fc0e3ef,0x19befe0f57dbebf4,0x7ebf3f2fc78bd666,0x79b87fb337e8cdee,0x3cfc4331995bfc]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_4 : List (List Nat) := [[w125,w156,w181,w202,w204,w246],[w99,w143,w202,w207,w246],[w99,w143,w204,w207,w237,w246],[w99,w143,w204,w207,w237],[w7,w99,w143,w207,w237],[w31,w99,w143,w207,w237,w246],[w156,w175,w189,w207,w237,w246],[w99,w156,w175,w202,w246],[w99,w143,w156,w202,w207,w246],[w99,w143,w181,w202,w207,w246],[w41,w99,w156,w202,w207,w246],[w61,w99,w181,w202,w207,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_4 : LevelN true n74_T 5 n74_d5_4 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0xcc337f466714a7,0x801ff7f89626433,0x81203808380e201,0x276058220781a05,0x2709c094252e209,0x2709c2749d828b8,0x2749c2720627204,0x1949d2709d72c65,0x8360c154551560b,0x154551560783855,0x8205a2720f0e055,0x244a62ee108409d,0xe2158521384a11,0x2198603885e16]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_5 : List (List Nat) := [[w64,w99,w156,w181,w202,w246],[w99,w156,w175,w181,w202,w246],[w99,w156,w181,w200,w202,w207],[w6,w99,w156,w181,w202,w207],[w99,w156,w181,w202,w204,w246],[w99,w156,w181,w202,w204],[w99,w143,w156,w204,w207,w237],[w99,w143,w181,w204,w207,w237],[w41,w99,w156,w204,w207,w237],[w61,w99,w181,w204,w207,w237],[w7,w99,w143,w156,w207,w237],[w7,w99,w143,w181,w207,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_5 : LevelN true n74_T 5 n74_d5_5 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x306028602986829,0x84e0530e03309fb,0x856138661781a15,0x872192e21786cb8,0x1562087c5587a1d]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_6 : List (List Nat) := [[w7,w41,w99,w156,w207,w237],[w7,w61,w99,w181,w207,w237],[w7,w64,w99,w156,w181,w237],[w7,w99,w156,w175,w181,w237],[w127,w143,w200,w202,w207,w246],[w127,w143,w202,w207,w246,w258],[w6,w127,w143,w202,w207,w246],[w35,w127,w143,w202,w207,w246],[w127,w143,w202,w204,w246],[w140,w156,w193,w207,w237,w246],[w42,w156,w193,w207,w237,w246],[w156,w175,w190,w207,w237,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_6 : LevelN true n74_T 5 n74_d5_6 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x3249f888c827e21,0x33e021809188c91,0x894cb0ccca70e24,0x2643b3282489858,0x3282489c7b80cd0,0xcc338aa298a1c4,0x8ae068149c271c5,0x92308be2e8b62c,0x37cca32a2889824,0x8ce3238231]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_7 : List (List Nat) := [[w156,w175,w193,w202,w246],[w156,w175,w188,w207,w237,w246],[w39,w156,w175,w202,w246],[w46,w127,w156,w175,w207,w246],[w127,w156,w175,w202,w246,w257],[w47,w127,w156,w175,w202,w246],[w127,w156,w175,w196,w202,w246],[w42,w127,w156,w175,w202,w246],[w127,w156,w175,w202,w228,w246],[w25,w127,w156,w175,w202,w246],[w127,w153,w156,w175,w202,w246],[w127,w156,w175,w202,w246,w256]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_7 : LevelN true n74_T 5 n74_d5_7 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x398e3294e58c8e0,0x298ec296342ee33,0x8d4bb299e438234,0x8c8e0794bb29a36,0x380bb299e08e237,0x239]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_8 : List (List Nat) := [[w3,w127,w156,w175,w202,w246],[w66,w127,w156,w175,w202,w246],[w127,w156,w175,w202,w246,w258],[w35,w127,w156,w175,w202,w246],[w127,w156,w180,w202,w207,w246],[w127,w156,w181,w202,w204,w258],[w35,w127,w156,w181,w202,w204],[w127,w143,w156,w202,w204,w246],[w127,w143,w181,w202,w204,w246],[w41,w127,w156,w202,w204,w246],[w61,w127,w181,w202,w204,w246],[w127,w156,w181,w202,w204,w256]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_8 : LevelN true n74_T 5 n74_d5_8 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x799e23823a298bb,0x8f4ef8f23b2ec8d,0x3123e3bccb7f1e7,0x84e283d63e8fe26,0x3e24290615900f2,0x243312193e217]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_9 : List (List Nat) := [[w66,w127,w156,w181,w202,w204],[w127,w156,w174,w181,w202,w246],[w29,w127,w156,w181,w202,w246],[w127,w156,w178,w181,w202,w204],[w5,w127,w156,w181,w202,w204],[w12,w90,w127,w143,w207,w246],[w86,w90,w127,w143,w207,w246],[w90,w143,w207,w233,w237,w246],[w90,w127,w143,w199,w246],[w17,w90,w127,w143,w233,w246],[w17,w90,w127,w143,w246],[w90,w127,w143,w204,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_9 : LevelN true n74_T 5 n74_d5_9 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x31242904190a640,0x9245911bb26423,0xce4891c3341246,0x909992e4a92455,0x2605516c5b09104,0x264992664c15499,0x1564f9385593499,0x410239405c08c55,0x945044109908c23,0x16e569565494e52,0x41d0795c5b41905,0x150550025996107]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_10 : List (List Nat) := [[w17,w90,w127,w143,w156,w246],[w17,w90,w127,w143,w181,w246],[w17,w41,w90,w127,w156,w246],[w17,w61,w90,w127,w181,w246],[w17,w90,w127,w156,w181,w256],[w17,w66,w90,w127,w156,w181],[w17,w90,w127,w156,w178,w181],[w5,w17,w90,w127,w156,w181],[w12,w127,w156,w164,w181,w246],[w12,w51,w127,w156,w181,w246],[w12,w83,w127,w156,w181,w246],[w12,w117,w127,w156,w181,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_10 : LevelN true n74_T 5 n74_d5_10 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x1525d9725b96883,0x9825b97e5e96854,0x2619765c]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_11 : List (List Nat) := [[w12,w90,w127,w143,w156,w246],[w12,w90,w127,w143,w181,w246],[w12,w90,w127,w143,w246],[w12,w41,w90,w127,w156,w246],[w12,w61,w90,w127,w181,w246],[w12,w90,w127,w156,w181,w256],[w12,w66,w90,w127,w156,w181],[w12,w90,w127,w156,w178,w181],[w5,w12,w90,w127,w156,w181],[w86,w90,w127,w143,w246],[w90,w127,w143,w233,w236,w246],[w12,w90,w127,w143,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_11 : LevelN true n74_T 5 n74_d5_11 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x196659926398a61,0x9a2679990441099,0x33c589126b9aa69,0x9b50741d079b1ae,0x9c26f9890741e6e,0x41065996649c663,0x9c8992664c26455,0x91e749cc5515455,0x9d4982609815465,0x551545c41276]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_12 : List (List Nat) := [[w19,w90,w127,w143,w233,w246],[w127,w130,w143,w207,w246],[w127,w130,w143,w156,w207,w246],[w127,w130,w143,w181,w207,w246],[w41,w127,w130,w156,w207,w246],[w61,w127,w130,w181,w207,w246],[w64,w127,w130,w156,w181,w246],[w127,w130,w156,w175,w181,w246],[w127,w143,w198,w205,w207,w246],[w16,w127,w143,w205,w207,w246],[w17,w127,w143,w205,w233,w246],[w17,w127,w156,w178,w181,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_12 : LevelN true n74_T 5 n74_d5_12 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x41e77258ce42496,0x9ee7a41e799e107,0x9f67c08c9b41023,0x1c471a06809fe7e,0x26423a093f41024,0x10c4608d10]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_13 : List (List Nat) := [[w18,w127,w143,w207,w246],[w2,w133,w143,w207,w246],[w18,w127,w143,w156,w207,w246],[w18,w127,w143,w181,w207,w246],[w18,w41,w127,w156,w207,w246],[w18,w61,w127,w181,w207,w246],[w18,w64,w127,w156,w181,w246],[w2,w133,w143,w156,w207,w246],[w2,w133,w143,w181,w207,w246],[w2,w41,w133,w156,w207,w246],[w2,w61,w133,w181,w207,w246],[w2,w64,w133,w156,w181,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_13 : LevelN true n74_T 5 n74_d5_13 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x8c23a128333909,0x44110a1e8641e85,0x41d07a209625904,0xce890cd2541e82,0xa3a8da328ba2833,0xa5293a4a91a428f,0xa5e96a549652549,0xa729ba6896a6698,0xa794954e9d52552,0x47154]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_14 : List (List Nat) := [[w2,w66,w133,w156,w181,w207],[w2,w133,w156,w178,w181,w207],[w17,w122,w127,w143,w246],[w122,w127,w143,w204,w233,w246],[w17,w122,w127,w143,w156,w246],[w17,w122,w127,w143,w181,w246],[w17,w41,w122,w127,w156,w246],[w17,w61,w122,w127,w181,w246],[w7,w17,w99,w127,w143],[w24,w99,w143,w204,w207,w233],[w7,w17,w115,w127,w156,w181],[w7,w17,w99,w127,w143,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_14 : LevelN true n74_T 5 n74_d5_14 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0xa6956a6141a7d55,0xa80330cc2308d41,0xcd06416a3a8aa1,0x982620c33002a4,0xa95104405b1945b,0x1545515455a9855,0x156a90d110aa2a7,0x1545bab2abaa855,0x171]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_15 : List (List Nat) := [[w7,w17,w99,w127,w143,w181],[w7,w17,w41,w99,w127,w156],[w7,w17,w61,w99,w127,w181],[w7,w127,w133,w143,w246],[w120,w143,w207,w219,w233,w246],[w91,w143,w204,w207,w219,w246],[w24,w88,w143,w207,w233,w246],[w24,w91,w143,w204,w207,w246],[w7,w127,w133,w143,w156,w246],[w7,w127,w133,w143,w181,w246],[w7,w41,w127,w133,w156,w246],[w7,w61,w127,w133,w181,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_15 : LevelN true n74_T 5 n74_d5_15 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0x98c85caac1545b,0xab865ab42632573,0x1547b329785e2af,0x1569115455156b0,0xaceb215455ac455,0xad02519433ad065,0xad455684680cc68,0x3257832178ad855]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5_16 : List (List Nat) := [[w7,w66,w127,w133,w156,w181],[w7,w127,w133,w156,w178,w181],[w105,w156,w181,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_16 : LevelN true n74_T 5 n74_d5_16 :=
  levelStep_fast (nl := 269) (nx := n74_x4) (hintWords 1024 6 [0xad060adc60]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5 : List (List Nat) := ((((n74_d5_0 ++ n74_d5_1) ++ (n74_d5_2 ++ n74_d5_3)) ++ ((n74_d5_4 ++ n74_d5_5) ++ (n74_d5_6 ++ n74_d5_7))) ++ (((n74_d5_8 ++ n74_d5_9) ++ (n74_d5_10 ++ n74_d5_11)) ++ ((n74_d5_12 ++ n74_d5_13) ++ (n74_d5_14 ++ (n74_d5_15 ++ n74_d5_16)))))
theorem n74_l5 : LevelN true n74_T 5 n74_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n74_l5_0 n74_l5_1) (LevelN_append n74_l5_2 n74_l5_3)) (LevelN_append (LevelN_append n74_l5_4 n74_l5_5) (LevelN_append n74_l5_6 n74_l5_7))) (LevelN_append (LevelN_append (LevelN_append n74_l5_8 n74_l5_9) (LevelN_append n74_l5_10 n74_l5_11)) (LevelN_append (LevelN_append n74_l5_12 n74_l5_13) (LevelN_append n74_l5_14 (LevelN_append n74_l5_15 n74_l5_16)))))
def n74_x5 := toC16 n74_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len5 : 195 = n74_d5.length := by decide +kernel
def n74_d6_0 : List (List Nat) := [[w108,w127,w143,w207,w233,w246],[w99,w121,w143,w207,w233,w246],[w127,w143,w207,w233,w252],[w17,w127,w156,w181,w252],[w90,w127,w135,w156,w181,w233,w246],[w127,w135,w156,w181,w207,w243,w246],[w127,w135,w143,w207,w233,w246],[w7,w127,w135,w156,w181,w233],[w90,w127,w135,w156,w181,w233],[w127,w135,w156,w181,w207,w243],[w127,w135,w143,w207,w233],[w89,w125,w143,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_0 : LevelN true n74_T 6 n74_d6_0 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 512 7 [0x8844110e030141b,0x90461f080383c11,0x944422108944624,0x884425128944bab,0xcc4c26130984422,0xdc6e361b0d46a34,0x945c25188c45a25,0x947225128e07038,0x984c31188c46225,0x1008040201004c26,0xcc8e42231188c40,0x1187247198cc8e33,0x1008040201188c46,0x1008040201008040,0x1188c46231008040,0x1188c46230cc8c46,0xe472391c8e47246,0x1209048221209048,0x1209048241209048,0x1245249241209048,0x10c9229248a49229,0x12f5faed6eb08643,0x12c964b2592c964b,0x148afb0299489e4f,0x2c9809d915f6218,0xcc663319964b24d,0x164b211199686654,0x15b60100716c4211,0xcc4824126c44656,0x164b2590f0cc4623,0x150a8592c964b259,0x150b8542a150a854,0x174be28198cc6633,0x184c2603004c265d,0x13f69b3306c8c462,0x13c9fb530174ba4f,0x6e36fb632190a050,0x19b7bbcddeeb7260,0x6ff7c4e276e0ae67,0x15cafc32bf0b83c0,0x164b6682d96cae57,0x144a8542a164b259,0xcc665a198cc665a,0x16cb6592c964b233,0x7006633dd96cb65b,0x164b2592c8cc6633,0x150b2592c964b259,0x948c542a150a854,0xcce23334894e070,0x15072391c8cce271,0x946c361b16cde6f,0x1bcdc25129c8e425,0x150a86f379bcde6f,0x542e150a854]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_1 : List (List Nat) := [[w7,w89,w127,w143,w233,w246],[w125,w143,w207,w237,w246],[w125,w156,w175,w207,w237,w246],[w125,w156,w181,w202,w207,w246],[w125,w156,w181,w204,w207,w237,w246],[w99,w143,w207,w237,w246],[w99,w156,w175,w207,w237,w246],[w99,w156,w181,w202,w207,w246],[w99,w156,w181,w204,w207,w237,w246],[w99,w156,w181,w204,w207,w237],[w7,w99,w156,w181,w207,w237],[w127,w143,w202,w207,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_1 : LevelN true n74_T 6 n74_d6_1 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 512 7 [0x1704a76129584a76,0xd8e4723b9dc4a5c,0x1ecaa7a3d1e46c78,0x1d8aa763b1ecf655,0x154b85c2a954f47a,0x238f47a3d1e8aa5c,0x944a8e472391c8e,0x25c4a96128944a25,0x2552a954aa4c4a25,0x2552a954aa552a95,0x2552a954aa552a95,0x714e271389c78871,0x1c541c8e3a778c9d,0x28946a251724e271,0x25129cbe52552a93,0x198cdce5219b9bcc,0x2a1509154244cc66,0x19ba5d1e27439e2c,0x19b9c66eb757a9d3,0x76bb26a35f63ae66,0x7155c6633198cddb,0x2c964b2592cbb6af,0x8d6e33198cc66b2,0x2404a2511add6e9a,0x2d96cb65b2d96cb6,0x2d96cb65b2d96cb6,0xe07038ee0e16cb6,0x783be9d4ef7bba38,0x78572381c0e07038,0x24144bc5e2ed4ebb,0x7897cbd5aad56cb6,0xa57cbe5eaf57abd,0x797b9e4f1afd50a7,0x2f7c4bdf479d7be6,0x7ad7beaf4b0060bd,0x29d61ebeeaf57bec,0x7bfbdeef6b114e16,0x30984c5582f57bf0,0x18122bd5efb184bd,0x29cc0c160b196091,0x7d57bf4f9f7fe5f1,0x2f57abd5eaf57bf6,0x32d96cb65b2d86c3,0x33476ca660ec76cb,0x26466ca65329943b,0x32d97dc19a6467c4,0x32d96cb65b2d96cb,0x32d96cb65b2d96cb,0x7ebf3f8fbb3848ca,0x194ca6532bf6ca]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_2 : List (List Nat) := [[w127,w143,w204,w207,w237,w246],[w7,w127,w143,w207,w237,w246],[w156,w175,w193,w207,w237,w246],[w39,w156,w175,w207,w237,w246],[w127,w156,w174,w175,w207,w237,w246],[w127,w156,w175,w207,w237,w246,w257],[w4,w127,w156,w175,w207,w237,w246],[w47,w127,w156,w175,w207,w237,w246],[w127,w156,w175,w202,w246],[w127,w156,w181,w200,w202,w207,w246],[w127,w156,w181,w202,w207,w246,w258],[w6,w127,w156,w181,w202,w207,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_2 : LevelN true n74_T 6 n74_d6_2 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0xcc250cc25344d1,0x7749c271c534cd2,0x344d422cd422dde,0x274d1344d1344d1,0x328d009024340d5,0x328ca7ecd0328d6,0x274253289d328ca,0x94252749d0cc33,0x3609d22cd735c8b,0x364ca33c24090cf,0x370db154ca368da,0x369df274552749d,0x328da368da368da,0x3289d1ec7b328ca,0x2ecbb7f5fc328ca,0x38ce3388e2288e1,0x38ce42edfe2f0bc,0x288e7288e4391ff,0x3a8e93a600288e8,0x288bb3a8ea804eb,0x289cc382023bcd5,0x288bb80cde374bb,0x811cd2eca2380d8,0x2eca52eca62eca6,0x3c0f02ee01295ff,0x298bb738a63c08d,0x38206814e0788bb,0x82a093820881ce0,0x3c4ef3c4f18320b,0x834e0810e080ce0,0x224e07dde9838e0,0x32df80b08d764f3,0x840f43c60f834f2,0x7a8f7244173d819,0x3d489381f9]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_3 : List (List Nat) := [[w35,w127,w156,w181,w202,w207,w246],[w127,w156,w181,w202,w204,w246],[w12,w90,w127,w156,w181,w207,w246],[w90,w127,w143,w207,w233,w246],[w17,w90,w127,w156,w181,w246],[w90,w127,w156,w181,w204,w233,w246],[w12,w90,w127,w156,w181,w246],[w90,w127,w143,w233,w246],[w17,w125,w127,w143,w207,w246],[w125,w127,w143,w204,w207,w233,w246],[w127,w156,w175,w192,w207,w233,w246],[w125,w127,w156,w175,w207,w233,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_3 : LevelN true n74_T 6 n74_d6_3 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0x8460e7e9da3d819,0x7acc4311db0a429,0x856147ee13849ec,0x8661885e163c8f2,0x846100641986e1a,0x870572a0183d88d,0x20064045715ce0,0x941140d0304502,0x8702408c2387421,0x385b0782309024,0x40d031445116c0f,0x878250945415025,0x40d030942509425,0x40d0340d0340d03,0x880541521f15454,0x150541522215221,0x6053150541505c,0x148521488514c18,0x1284a20c8321080,0x2148513d064144f,0x89e268962189223,0x888600022a8a628,0x148522145314c4f,0x8b62c8ac7c15c52,0x215b52245715e2e,0x8ce328c6308bc85,0x16c258de368d634,0x40d0340d0309425,0x8ea398e06540d03,0x1d85b16c6519631,0x40d0340d036edb0,0x94250942540d03,0x94250945609425,0x40d0340d0309425,0x40d0340d0340d03,0x8ec5c1705540d03,0x258248f10425824,0x1c4714107125824,0x1c50b2810a42871,0x4390e4350c41c71,0xd8360d85b16d0d,0x4390f41e2116d07,0x41d1041c541510e,0x1510e4390e43907,0x444211511015054,0x34cd0888360781b,0x72513714250cd12,0x11b7311645514]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_4 : List (List Nat) := [[w47,w125,w127,w156,w175,w207,w233],[w127,w130,w156,w181,w207,w246],[w17,w127,w143,w207,w246,w254],[w127,w143,w204,w207,w233,w254],[w127,w143,w206,w207,w233,w246],[w39,w156,w175,w207,w233,w246,w254],[w48,w127,w156,w175,w207,w233,w246],[w127,w143,w205,w207,w233,w246],[w16,w127,w156,w181,w205,w207,w246],[w17,w127,w156,w181,w205,w246],[w2,w17,w127,w143,w207,w246],[w127,w156,w175,w177,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_4 : LevelN true n74_T 6 n74_d6_4 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0x1acce4246b73451,0x2151c18c8518c63,0x8fa3d0611d47418,0x90a4118e408fe3c,0x4951c18c6318c63,0x49926495250cc33,0x494244942449d23,0x44107441074a128,0x4a10d4a1284410f,0x440340d0344a10d,0x430360d0360d110,0x27025095294a507,0x4a5294a4394489c,0x118391192a0e529,0x4ad2b0d8360d034,0xcc34078074b005,0x4ac110e4390cc33,0x4ad2b4ad2b4ac11,0x8c24090234b439,0xcc34041014b80d,0x4f4390d0340d033,0x94084ec060853d,0x94250942509446,0x4f53d0453d04439,0x953d4f53d4f53d,0x9102408c2390d01,0x108460342309024,0x11846040464b442,0x118391184691446,0x50d42910a806141,0x2014350c1806143,0x9184a1288320c84,0x10d441104410c4b,0x51d4791d4741024,0x5210d4790709024,0x118360d84643548,0x52648411494c507,0x5254b5194a52949,0x41d0741d4a52949,0x5154a5294a52910,0x5151051545]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_5 : List (List Nat) := [[w2,w156,w175,w193,w207,w233,w246],[w2,w47,w127,w156,w175,w207,w233],[w18,w127,w156,w181,w207,w246],[w2,w133,w156,w181,w207,w246],[w122,w127,w143,w207,w233,w246],[w122,w127,w156,w175,w233,w246],[w17,w122,w127,w156,w181,w246],[w122,w127,w156,w181,w204,w233,w246],[w17,w99,w127,w143,w207,w246],[w99,w127,w143,w204,w207,w233,w246],[w99,w127,w143,w204,w207,w233],[w7,w99,w127,w143,w207,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_5 : LevelN true n74_T 6 n74_d6_5 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0x92418060ce424e3,0x9354f9324b91e4a,0x1ac8512d4f53d4f,0x47151215505406b,0x946509224f93829,0x5054194d1c94941,0x471415054147254,0x44074b55b01541,0x8c1e0cc115755d,0x3c0e0842309024,0xcc330995d5741d,0x5755d574330cc33,0x95433098260995d,0x2ecbb0000009a56,0x57c29060182ecbb,0x1284a20c8351160,0x966559625741905,0x26824958290025a,0xe0380cc3826824,0x441632e56258838,0x5850d5916443531,0x584330d8360d961,0x99645911e41e55,0x5911041d1041c26,0x96d100982609964,0x958360844d5941e,0xe4390e5dd09433,0xd961599664d039,0xd836584250d965,0x949c0956759c9c,0x7789c2702609a5c,0x5a03959d672709c,0xe45b1945b09826,0xe5690e4250e425,0x584361556b5ad6a,0x154260996b5ac36,0x155df1545515426,0x996b5ad6b5ac55,0x96c5509826]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_6 : List (List Nat) := [[w127,w156,w175,w189,w207,w233,w246],[w7,w17,w99,w127,w156,w181],[w24,w99,w156,w181,w204,w207,w233],[w127,w133,w143,w207,w246],[w7,w17,w127,w143,w246],[w120,w127,w143,w204,w207,w233,w246],[w127,w143,w204,w207,w219,w233,w246],[w24,w127,w143,w204,w207,w233,w246],[w88,w127,w143,w204,w207,w233,w246],[w110,w127,w156,w175,w207,w233,w246],[w127,w156,w175,w190,w207,w233,w246],[w127,w156,w175,w188,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_6 : LevelN true n74_T 6 n74_d6_6 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0x13c6013c005b1e1,0x180c330cc312c4b,0x5c57012cc330cc3,0x96e5f97a5d18171,0x33824970c298660,0x5dd775dd775dc24,0x5e1785e5785e177,0x921070cc3341d78,0x5dd775dd775dc33,0x5e97c5e97b5e977,0x5dc330cc330cccd,0x5dd775dd775dd77,0x5e1785e1775dd77,0x8d7d5f57898978,0x44110440cf08d7d,0x5f97e5f97e5f910,0x1ec7b414360d97e,0x5fd7f1ec7b1ee62,0x1ec7b5fd7f5fd7f,0x5fd7f1ec7b3707b,0x441105fd7f5fd7f,0x5fd7f96d1044110,0x8881e5fd7f5fd7f,0x1502598d6134cd0,0x4ed81272640ce63,0x4d0d33412c0d934,0x5165c99a6509436,0x172650cc5b95821,0x8013b2f0ef7f92c,0x3d6c]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6_7 : List (List Nat) := [[w127,w156,w175,w207,w233,w251],[w127,w137,w156,w175,w207,w233,w246],[w127,w137,w156,w175,w207,w233],[w156,w175,w191,w207,w233,w246],[w40,w156,w175,w207,w233,w246],[w7,w127,w133,w156,w181,w246],[w120,w156,w181,w207,w219,w233,w246],[w24,w88,w156,w181,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_7 : LevelN true n74_T 6 n74_d6_7 :=
  levelStep_fast (nl := 195) (nx := n74_x5) (hintWords 1024 6 [0x1084245d172ecbb,0x45d172ecbb63d8f,0x45d176419014451,0x64d932ecbb4b12c,0x651944ed3b288a2,0x691a2685a14711c,0x4711c4711c22488,0x98a6899c6047060,0x4726c9ad1c9aa69,0x6a66d98da79b460,0x265]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6 : List (List Nat) := (((n74_d6_0 ++ n74_d6_1) ++ (n74_d6_2 ++ n74_d6_3)) ++ ((n74_d6_4 ++ n74_d6_5) ++ (n74_d6_6 ++ n74_d6_7)))
theorem n74_l6 : LevelN true n74_T 6 n74_d6 := (LevelN_append (LevelN_append (LevelN_append n74_l6_0 n74_l6_1) (LevelN_append n74_l6_2 n74_l6_3)) (LevelN_append (LevelN_append n74_l6_4 n74_l6_5) (LevelN_append n74_l6_6 n74_l6_7)))
def n74_x6 := toC16 n74_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len6 : 92 = n74_d6.length := by decide +kernel
def n74_d7_0 : List (List Nat) := [[w108,w127,w156,w181,w207,w233,w246],[w99,w121,w156,w181,w207,w233,w246],[w121,w127,w143,w207,w233,w246],[w127,w156,w181,w207,w233,w252],[w127,w135,w156,w181,w207,w233,w246],[w127,w135,w156,w181,w207,w233],[w89,w125,w156,w181,w207,w233,w246],[w89,w127,w143,w207,w233,w246],[w17,w89,w127,w156,w181,w246],[w7,w89,w127,w156,w181,w233,w246],[w125,w156,w181,w207,w237,w246],[w99,w156,w181,w207,w237,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_0 : LevelN true n74_T 7 n74_d7_0 :=
  levelStep_fast (nl := 92) (nx := n74_x6) (hintWords 512 7 [0x4824110e030141b,0x383c1d000003a11,0x583020100603e10,0x582c20100802c21,0x9c4e1d0eeac3a22,0xa45028140803a28,0x4c262b158542a2a,0x585c1616858582c,0x583416178bc602f,0xe86432d60c86216,0xa05e32190a0643a,0x4428071b0d85028,0xd822140a0502814,0xec4a3b118ec1025,0x8c463b1d8ec7624,0x944a251c8944a25,0x5028140a05029ab,0xd86c361b0d86c36,0xf0783c128f07825,0x944a2512894783c,0x5028140a05029ac,0x50783c1e050783c,0xf0783c1e0502814,0xf06c361b0d87836,0x1008241200f0783c,0x10c8643211088442,0x1108844149108842,0x10886432190c3445,0x1088442216b48440,0x1048240209048042,0x1008240221108844,0x10884422110c8441,0x1088442211088442,0x10c8844221108842,0x10c8643219135c44,0x243444221108844,0x1389c4e14934164c,0x48241114940524f,0x13c425100000a211,0x6c030562b6bc200e,0xa4301827138324e,0x174a251d8944b21e,0x1449e5d2c974b25d,0x13c9e4e28944a251,0x13f645e2793c9e4f,0x1409e4f271389c4e,0x144a2592e974b24f,0x138a24f2793ca251,0x1389c4e27138524e,0x144a2512c974ba59,0x6cc9e4f2793c9e51,0x1449c4e276d09c4e,0x144a25128ed4a259,0x174ba592e974b251,0x1449e51271389c4e,0x144a25128944a251,0x10c9c4f271389c4e,0x1a8526a351a42c16,0xf89e1a0d068526b,0x4c2613279b0d83e,0x1b82c6d369b42c16,0x1cce66c366d8d86f,0x1b4d86c3613ce673,0xd89e5e2793c9e4f,0xf47a3d088f40c36,0x1d00a251b0447a3d,0xcce8743a08c4674,0xcc6633119d04874,0xcc663919eb47233,0xf47a3d1e8f76bb1,0xd86c361b0946c3d,0x1d4ea75199d4ea36,0xcc4a33db094ea75,0xf47a3d1e8f47a33,0xf4ea753a8f4ea75,0x1d4ea753a8f47a3d,0xd86c363a9d46c75,0x1d4ea753a8db6e36,0x1f0303f3e0607e3f,0x1f8fa7c3e0fcf87c,0x1f0fe7f3f9fcfa7e,0x2050013099f0f87c,0x211088141a090682,0xa45229422110884,0x2045229258a75c4b,0x2110881412090482,0x2145285422110884,0x2090284422110829,0x1790884422110481,0x178bc162f058ac16,0x2190c08040f87c16,0x21cc2613c84cf013,0x1791288302211087,0x21d148ad9178c05e,0x178c05e2f220c087,0x2290e87dba1cf460,0x2391e8f4721d0e8a,0x592216482412090,0x592416358582c91,0x25370944aa512616,0x28542954a2512894,0x2852aa14aa854295,0x25142a14aa854295,0x25128944a25129b9,0x25128944a2512894,0x198d66b336e8d694,0x2c4cc6658198cdbb,0x2c966b3591acd66b,0x29d4e2949a4d2693,0x6168b4180616829,0x6f16ab65aa402c16,0x2e96cb55aad56ab5,0x2d974b65d2e96cba,0x6f56aba5b2e96cba,0x2d56ab55aad56ab5,0x6f860b55aad56ab5,0x2f781bf5e8c060bd,0xc06030182f782b0,0x16830]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7_1 : List (List Nat) := [[w127,w143,w207,w237,w246],[w127,w156,w175,w207,w237,w246],[w127,w156,w181,w202,w207,w246],[w127,w156,w181,w204,w207,w237,w246],[w7,w127,w156,w181,w207,w237,w246],[w90,w127,w156,w181,w207,w233,w246],[w90,w127,w156,w181,w233,w246],[w125,w127,w143,w207,w233,w246],[w125,w127,w156,w175,w207,w233,w246],[w17,w125,w127,w156,w181,w207,w246],[w125,w127,w156,w181,w204,w207,w233,w246],[w127,w143,w207,w233,w246,w254]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_1 : LevelN true n74_T 7 n74_d7_1 :=
  levelStep_fast (nl := 92) (nx := n74_x6) (hintWords 512 7 [0x95168b45a2d168b,0x944602118cd94ca,0x22d17bc1989467b8,0x22d168b45a2d168b,0x22d168b45a2d168b,0x70d94241232b8424,0x9048241232b88ca,0x71576a26eb79bcdd,0x2351a8d46aef8ca2,0x28977b9512f004bc,0x22ddaee45bb77abb,0x379bade6eb79baee,0x5bcdd6f375bcdd,0x71ddeef77bbc0201,0x72dde8d46f2b93c8,0x2351a8d46a351a8d,0x32ddeef77bbd1a8d,0x3c5e2f178b2de4f2,0x5d9a1746b302e17,0x6e9502946a351a8d,0x3c596f1df0a55029,0x32de2f178bc5e3c2,0x32de4f265bc996f2,0x3c5e4cb7932de4f2,0x72d1af178bc5e2f1,0x3c5e2f178bc5e2f1,0x73798ce0ca35e2f1,0x2351a8de82379fce,0x3e5a4290b0a42c8d,0x3e9a3c0dfb1189bb,0x231168c45be9f5c3,0x36002d87dbedf6fb,0x35560fa7d3e91a01,0x235ac8d7b86432f7,0x2c11a8d46a37a0f7,0x2c1602914ac02c8d,0x355168c4622c2c16,0x6512d8583540201,0x36cc08d6ca351219,0x36b82b0302c160fc,0x3f9fcfe7ebf788fd,0x3f5fafd7ea35fafe,0x235608944a351a8d,0x408100680a351a8d,0x56088482411,0x14c3018298842c56,0x389e1e0c064a7d1,0x13c9e16289449e0f,0x582c532994c2c16,0x19206562b748ad03,0x1589e5632190c903,0x14cac562b158ac56,0x14fa6532794ca653,0x13c9e5e2793c9fd4,0x19206160b13c2c4f,0x158ac5681848c812,0x14faa532994ca656,0x40f67af2f13c9e60,0x158ac562b40cc864,0x158a65329858a653,0x40cac160b0582c16,0x158ac562b15bac56,0x190c9032994ca653,0x158ac562b190c903,0x14cac562b158ac56,0x3fc16251294ca653,0x45feff7fbfdfe11,0x16c6c361296c4a25,0x8e11d6e90944a36,0x4221108124204b08,0x3fc18251288c4708,0x944aff7fbfdfeff,0x9540a0db094a854,0x9540a05028370a0,0x3fc4a25128947225,0x28140ff7fbfdfeff,0x3fdfeff5028140ff,0x28140a0503fdfeff,0x15072542a76141d7,0x2d44a0502814054,0x28bb2a28a4562b14,0x289784f0984c9f17,0x28978bc8c461df18,0x46773195113c9e0c,0x3fdfea2514694519,0x467b7da04826371b,0x7710a6b0c93c9e4f,0x1ad0a6b35864d619,0x214d66b85ac4d66b,0x123d0d41a0e1b0c,0x4c26132793e3c04,0x13c9f0f42f4c9e85,0x4390a8525a149e85,0x47e3f1f8f47baf1e,0x47a3d1e8f13e3d1f,0x444424f2593c9e4f,0x449f2f7ea04c3c1b,0x48227d80d6ec2c29,0xd04b20904824120,0x48e463391c8c6634,0xe44a251c8944b23,0x48241201c8307239,0x4924124924824120,0x4824120904824924,0x4824011904824011,0xe647dd91c8e4723,0x77c72341c8e469de,0x48c6c341c8e46c34,0x48e462391c8e4723,0x94162591c8c4723]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7_2 : List (List Nat) := [[w127,w156,w175,w207,w233,w246,w254],[w17,w127,w156,w181,w207,w246,w254],[w127,w156,w181,w204,w207,w233,w254],[w127,w156,w181,w206,w207,w233,w246],[w127,w156,w181,w205,w207,w233,w246],[w2,w127,w143,w207,w233,w246],[w2,w127,w156,w175,w207,w233,w246],[w2,w17,w127,w156,w181,w207,w246],[w122,w127,w156,w181,w207,w233,w246],[w99,w127,w143,w207,w233,w246],[w99,w127,w156,w175,w207,w233,w246],[w17,w99,w127,w156,w181,w207,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_2 : LevelN true n74_T 7 n74_d7_2 :=
  levelStep_fast (nl := 92) (nx := n74_x6) (hintWords 512 7 [0x28a34a297aefc0bb,0x456292090468191a,0x46a35170502a2b14,0x4c542a150aa5fe1,0x2e5ebc97af0262a,0x48a6130148a660a2,0xa455300ccc03327,0x4a0970f25a149685,0x436653298cc7bb31,0x4c6622a98a0e1a83,0xa8542a024c40931,0xa8262a098a8964b,0x582c858604c964b,0x77a69290d44a66c4,0x4d2682a9acd66934,0x4cc861a21ca83534,0x780f2c0284c262a,0x4ac341a9b0a4522a,0x4424119bcdfbf37,0x26e009bce27012,0x625a1a9bcdc5537,0x42032e068626d36,0x685536154da6d36,0x588616044ec0c21,0x4fa7a1a0b0582d3c,0x48221208cfa7de2,0x4f8013ea05028140,0x4fa7d3e9f4f88600,0x78e78180c4f20216,0x108844306860333c,0x4f0873c9e040872d,0x944a430d10c87e4,0x4e673399c8467209,0x1186c46128942339,0x952e234bf884a36,0x8d2e974ba5c4897,0x4e67339050944a23,0x968b4512ce67339,0x968d46a30968d46,0x4e47225128944a25,0x51a8d399cce67339,0x4e67339a351a8d39,0x51a8d46a34e67339,0x5147345a28e68de5,0x254546a351a8d45,0x28bcca28a4562b14,0x28978430984c8717,0x28978bc51a8ddea3,0x289454c5128bce0a,0x2e9b4d9cce634a2,0x10c8643a67a2340b,0x669d4ef4d390a19,0x435068386c790a19,0x4c864386010090c,0x4c50be421a142613,0x52d254ea77a90b4e,0x2150a854290e9d4e,0x562af57f2d5e944b,0x55eae43abd62b158,0x10c96432190eaf57,0x48241103cb6b605,0x78521f000003e11,0x3c1c210c572b818,0x572b95c148a4501d,0x57abc1f0ffac3f5d,0x572b81f0ffb0501f,0xe47228f77b6b828,0x566b359ac846b20a,0x5846d61198cc2359,0x2dd6e235bfac6636,0x244a2511add6eb7,0x96b359acd66b359,0x2e57233198984dac,0x2e572b95cef17233,0xe44a251c8e44a25,0x2e6b359acd66b359,0x566b2b95cae6b2b9,0x7bd72b95cae6b359,0x9be439137c7e0b9,0x450151a5cae572b9,0x45d77f35dc522b15,0xa176130984c5028,0x2544bcb6db579ec,0x5baddbdb72ec5028,0x32b3598d28a34a2,0xc03228140a2dc0c,0xc06030148c06019,0x20d070d9892ec6b4,0xa0510f020121f0d,0x217da281484c2613,0x12d0a28148a0511e,0x43e1fef87d909685,0xa21f0f1443edf6f,0xfa12c5028]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7_3 : List (List Nat) := [[w99,w127,w156,w181,w204,w207,w233,w246],[w99,w127,w156,w181,w204,w207,w233],[w7,w99,w127,w156,w181,w207,w233],[w17,w127,w143,w207,w246],[w127,w143,w204,w207,w233,w246],[w7,w127,w143,w207,w233,w246],[w113,w127,w156,w175,w207,w233,w246],[w127,w156,w175,w193,w207,w233,w246],[w39,w127,w156,w175,w207,w233,w246],[w82,w127,w156,w175,w207,w233,w246],[w127,w156,w174,w175,w207,w233,w246],[w127,w156,w175,w207,w233,w246,w257]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_3 : LevelN true n74_T 7 n74_d7_3 :=
  levelStep_fast (nl := 92) (nx := n74_x6) (hintWords 1024 6 [0x7b8130844d5941e,0x7c01a069bf05829,0x449354d5340681a,0x5813594130a112,0x310163101304c28,0x318c40a0287d416,0x7c56959cc6319c0,0x5a01a5a4285a569,0x684f1804f0a0c6,0x69690681606816,0x181745d0611856a,0xa02804c130a013,0x70575180600a060,0x5d1f25d16b5d575,0x5d0285d1765d974,0x7d1750a1755d574,0x9024091f609024,0x4350d4350d4350d,0x90240900308c23,0x4350d4350d43424,0x75c360d8360d90d,0x4350d435ef795dd,0x4350d4350d4350d,0x7dc360d8360d90d,0x601806018060036,0x7e8337e4257e180,0xd8360d8337ec25,0x34cd370cd334c36,0x7c03977839760d3,0x6018060011601f1,0x601806018060011,0x601826098060180,0x601806018260982,0x3c390d98060180,0x34cd334cd308cd3,0x34c100d83608cd3,0xd8d30d8d334cd3,0xd8360e4360d836,0x943934cd334cd3,0x94390e4390cc39,0x60d8360d8304583,0x5f40d0e43604583,0x5f57d5f57d5f423,0x60d83038360d823,0xd83660d8360d83,0x370dc6dc360d836,0xe439370dc371c4,0x60d837c8390e439,0x370dc60d8360d83,0x60d83370dc37183,0x370dc60d8360d83,0x7dcdc0d8dc370dc,0xd8360d8390d8dc,0x370dc370dc0d836,0x451154551401ca2,0x2f008020a2020a2,0x2f0e83a0ef3a0a2,0x289fc2891a288bc,0x610e8288a228917,0x619853a00501584,0x20bb2891728986,0x715882ed8761cbb,0x6258979cbb62188,0x45514455142ed14,0x180628807454bb,0x620bc0000701800,0x2ed1a469fd2f188,0x45514014a261d88,0x1800018a245115,0x3bd8a288bc00007,0x468a22f0bc6298a,0x288a262d8b7f8a2,0x628a26318c45ca2,0x634a27818a629c6,0x2ed8c6280701d8d,0x289144551545006,0x638bc014052ec05,0x7fd1a2ecbb2f18e,0x2eca2806002ed1a,0x64591638bb45ca2,0x2eca26498e02008,0x2ee0345ca280917,0x4551445514655c7,0x3d1703d1a65996,0x654ef655172f00f,0x341045cbc2f195,0x655174691a45c0d,0x2891a7699872197,0x45199664bb2891a,0x46915451154511a,0x45d986600e03915,0x6611a0411a4691a,0xe0019a6699a,0x3d982f1982f010,0x11a]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7_4 : List (List Nat) := [[w4,w127,w156,w175,w207,w233,w246],[w47,w127,w156,w175,w207,w233,w246],[w127,w133,w156,w181,w207,w246],[w7,w17,w127,w156,w181,w246],[w120,w127,w156,w181,w204,w207,w233,w246],[w127,w156,w181,w204,w207,w219,w233,w246],[w24,w127,w156,w181,w204,w207,w233,w246],[w88,w127,w156,w181,w204,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_4 : LevelN true n74_T 7 n74_d7_4 :=
  levelStep_fast (nl := 92) (nx := n74_x6) (hintWords 1024 6 [0x455142891a2eca2,0x351a0351a45115,0x468bc66d9b2f00d,0x3d9c6719b7240e,0x45d1a4699b66c0f,0x2ecbb2899d66d1a,0x4691445515450a2,0x2f0000400e0000e,0x7280d45cbc6799e,0x419f67de876d9e,0x6791a45d1a45c10,0x64ce065a0681a0,0x425095dda168577,0x689a3689a242509,0x214290a485689a2,0x5dda1685770a5ea,0x5eda34250942509,0xa429335a3689a3,0x7d9095dd090a429,0x5dd094250942509,0x5dda168577685a1,0x425a2425a15dda1,0x425094250942509,0x811a2689a268909,0x60fc060fc3f1a2,0x12c4b0a44b12c89,0x20da520da55f84b,0x41906419064197e,0x224894141304d06,0x5c57f2248922604,0x699a6699a65fd71,0x224893f08922489,0x699a65fd715c57f,0x12c4b12c4b699a6,0x7dda65fda67d04b,0x5fda6699a6699a6,0x699715c57f5c571,0x79a6699a6699a6,0x5a050a0f93ddd4,0x311a70a60513df8,0x4b0134d13b6a1f9,0x8181604d343e4f7,0x7b82110dfa7d5aa,0x5e7ee060a44f]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7 : List (List Nat) := ((n74_d7_0 ++ n74_d7_1) ++ (n74_d7_2 ++ (n74_d7_3 ++ n74_d7_4)))
theorem n74_l7 : LevelN true n74_T 7 n74_d7 := (LevelN_append (LevelN_append n74_l7_0 n74_l7_1) (LevelN_append n74_l7_2 (LevelN_append n74_l7_3 n74_l7_4)))
def n74_x7 := toC16 n74_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len7 : 56 = n74_d7.length := by decide +kernel
def n74_d8_0 : List (List Nat) := [[w121,w127,w156,w181,w207,w233,w246],[w89,w127,w156,w181,w207,w233,w246],[w127,w156,w181,w207,w237,w246],[w125,w127,w156,w181,w207,w233,w246],[w127,w156,w181,w207,w233,w246,w254],[w2,w127,w156,w181,w207,w233,w246],[w99,w127,w156,w181,w207,w233,w246],[w127,w143,w207,w233,w246],[w127,w156,w175,w207,w233,w246],[w17,w127,w156,w181,w207,w246],[w127,w156,w181,w204,w207,w233,w246],[w7,w127,w156,w181,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l8_0 : LevelN true n74_T 8 n74_d8_0 :=
  levelStep_fast (nl := 56) (nx := n74_x7) (hintWords 512 7 [0x482a110a01c2613,0x140a05088502415,0x582605028000a00,0x642e160b8602e08,0x5830180b85c2e17,0x6ac2c160b0682c16,0x1428150a8542a14,0x4c2605028140a05,0x5c2c130984c2613,0x5c2e170b85c2c17,0x1758160b0582c16,0x140a0502eb40a14,0x542a140a8542805,0x502a140b85c2e17,0x140a05098140a15,0x140a05028140a05,0x5c2e170b8140a05,0x5c26130984c2e13,0xf40c130985c2e17,0x447a121f0487c11,0x200008000201008,0x607e3f028582608,0x647e291f8fc7e18,0x685229148a4303f,0x6c35e291486853ae,0x207a3e1f0f87c3d,0x582608040201008,0xfc7e130984c2613,0x587e3f1f8fc7e29,0xf410291485853b1,0x201008040236408,0xfc7c3e1e8f87c3d,0xf87a3e1e8fc7e3f,0x201008040202608,0x201008040201008,0xfc7e3f1f8fc1008,0x4c26131fecc7e13,0xfc7e3f1f84f6813,0x4020145a31188b,0x8302946a342c01,0x6d8521614ed42c18,0x40201db8051601,0x231168c4622c0201,0x231168c45a31168c,0x40201dc005188b,0x40201008040201,0x64328ddc8640201,0x64328ddda37748d,0x45fe0b0b0583219,0x2422ff094002500,0x241200048001209,0x13c26130b13c2c16,0x6163bdde0582c13,0x2c562b10cac42cb1,0x3fc18160b06030b1,0x24120904bfe0100,0x2c762162793c2c16,0x2c562b1daac42cb1,0x582c160d0582cb1,0x2413be04bfc1216,0x3fe01007f8241209,0x3fd62b158ac60100,0x6fc1300803fe0100,0x241209048241209,0x241209048241209,0x70563c058ac562b1,0x2c5624f278689e4f,0x2a412190c8162b1,0xa4542a0b028140a,0x5a4522910a64522,0x68341a0b0583416,0x2b840a90028340c,0x486432005028140a,0x48a4522914864320,0x484232090c824320,0x70c1412908464012,0x28140a05028140a,0x28140a05028140a,0x488000a05028000a,0x7143522e248a4522,0xab8c1a15068342a,0x48a4413150683413,0x48a45220c48a4522,0x582c0b0b48a4418,0x4e8253a08ce41216,0x160b058467212,0x10c2c160582c000b,0x6125c70b04c8613,0x24924920ca482c92,0x4e414160b0603092,0x2c160b05ce6753a,0x5924920b10c8616,0x582c160b2492492,0x7201739058682c16,0x4ea720b0582c160b,0x24924929d4ea733a,0x4ea75399d4ea7292,0x2c160b0582f920b,0x2c160b0582c160b,0x729249249248160b,0x10c861a2190c3492,0x28341a492492492,0x564255a095682359,0x1800060301811,0xa02628148a4180c,0x2d168185a72c5213,0x242c160c2d168b4,0x30180cacd6ab559,0xa45228146b02c0c,0x2d169b65a0a568b4,0x58341a0b05968b4,0x33980cac8303416,0x56ab55906030180c,0x2d168b45a56ab559,0x339a0cad566b559,0x30180c06030180c,0x2d168b406030180c,0x6851d0e7ad39cb4,0x4568b45a2d051d1,0xdb5a11088442211,0x8c47b71188f6436,0x4423cce470b7c23,0x444623088442211,0x4422110888c4623,0x74c47d21188c4623,0x8c4623118dba836,0x75fadd58a4562b14,0x2f178130984c27d8,0x72787bf5e2f179b8,0x45423148a84629cd,0x2f178bc8ac522b14,0x1158a45628bc,0x76bb2bc5e2f17800,0x4d78bc5e2f3b9db,0x2f178130984c26bc,0x6433dd0c86578bc,0x10090d41a0e1a19,0x6432030c0600804,0x121a8341c343219,0x4c2613098100804,0x139dcae27036613,0x10080402748090d,0x20d070d41a0e1a04,0x4c080441c35070d,0x100804020100804,0x77826130984c0804,0x341b809acd70013,0x78453e00b77c1a0d,0x4c2613098a7c416,0x705f2f97cee9f2f9,0x6001bd0e786b8a1a,0x341a0d06837a60d,0x4d42380094d42380,0x4d66b809acd70012,0x4d66b807cbe5f2f9,0x1a0d06cd66b80,0x34260d000341a0d,0x341a0d068341a0d,0x4c1a0d068341a0d,0x3e5f2f90c3e41e1a,0x3e4201309861f2f9,0x4c26f909be5f2f9,0x3e5f213098682613,0x68521a0b069f2f9,0x48c211c1858341a,0x3c1e0f08e0c2461,0x68260f078001e00,0x3f1f8fc7e061f80d,0x187060e0984c30fc,0x4c1e0f0783f0661,0x3f1f9b40984c2613,0x68341a7e3f1f9bb,0x7501f8307f44341a,0x187060f0783c1e0f,0x3f1f8fc309870661,0x184c3833098706fc,0x3c1e0f0784c1e0f,0x3c1e0f0783c1e0f,0x3f1f8fc0783c1e0f,0x4df9de7e04df8fc,0x4c26130984c261a,0x7e3f1f8fc]) n74_cfg n74_l7 n74_len7 rfl (by decide +kernel)
def n74_d8 : List (List Nat) := n74_d8_0
theorem n74_l8 : LevelN true n74_T 8 n74_d8 := n74_l8_0
def n74_x8 := toC16 n74_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len8 : 12 = n74_d8.length := by decide +kernel
def n74_d9_0 : List (List Nat) := [[w127,w156,w181,w207,w233,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l9_0 : LevelN true n74_T 9 n74_d9_0 :=
  levelStep_fast (nl := 12) (nx := n74_x8) (hintWords 512 7 [0x88482411,0x6031ac0984f5600,0x6c35fae0c06031ad,0x1b20004401b1,0x442412088000000,0x4430180c0602412,0x1b3000482212,0,0x6030180c0000000,0x6027b609ed431b4,0x603018]) n74_cfg n74_l8 n74_len8 rfl (by decide +kernel)
def n74_d9 : List (List Nat) := n74_d9_0
theorem n74_l9 : LevelN true n74_T 9 n74_d9 := n74_l9_0
def n74_x9 := toC16 n74_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len9 : 1 = n74_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 10 :=
  lowSearch n74_B n74_l9 (by decide +kernel)


def raw : Nat := 15407026325877172736
def wit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n74_T) (V := 12) (p0 := 36) (p1 := 44) (p2 := 60) (p3 := 61)
    (by decide +kernel) (by decide +kernel) n74_B n74_L h hlt

end PEqualNP.Outside.V_meta_127587__k12

theorem PEqualNP.Outside.V_meta_127587__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407026325877172736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407026325877172736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127587__k12.upper, PEqualNP.Outside.V_meta_127587__k12.lower⟩
