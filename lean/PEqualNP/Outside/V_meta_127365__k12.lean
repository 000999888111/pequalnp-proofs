import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127365__k12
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

def w0 : Nat := 0x5050f0f0

def w1 : Nat := 0xaaaaaaaa

def w2 : Nat := 0xcccccccc

def w3 : Nat := 0xdddddd00

def w4 : Nat := 0xf0f0f0f0

def w5 : Nat := 0xf3f3f300

def w6 : Nat := 0xfcfcfc00

def w7 : Nat := 0xff00ff00

def w8 : Nat := 0xffff0000

def w9 : Nat := 0xffffff00

def w10 : Nat := 0x22220000f2f2

def w11 : Nat := 0xaaaa0000aaaa

def w12 : Nat := 0xcccc0000cccc

def w13 : Nat := 0xf0f00000f0f0

def w14 : Nat := 0xff000000ff00

def w15 : Nat := 0xf0000f0fff000

def w16 : Nat := 0x22002200f200f2

def w17 : Nat := 0xa8fcfc00a8fcfc

def w18 : Nat := 0xaa00aa00aa00aa

def w19 : Nat := 0xaa00aaf0faf0fa

def w20 : Nat := 0xaaaaaa00aaaaaa

def w21 : Nat := 0xaaf0fa00aaf0fa

def w22 : Nat := 0xcccccc00cccccc

def w23 : Nat := 0xf000f000f000f0

def w24 : Nat := 0xf0aafa00f0aafa

def w25 : Nat := 0xf0f0f000f0f0f0

def w26 : Nat := 0xfafafa00fafafa

def w27 : Nat := 0xfca8fc00fca8fc

def w28 : Nat := 0xfcfcfc00fcfcfc

def w29 : Nat := 0xff000000ff0000

def w30 : Nat := 0xffffff00000000

def w31 : Nat := 0x303030033333300

def w32 : Nat := 0x5000f005500ff00

def w33 : Nat := 0x500ff000500ff00

def w34 : Nat := 0xa00aaaa0a00aaaa

def w35 : Nat := 0xa0a0a0a0a0a0a0a

def w36 : Nat := 0xa0aff0a0a0aff0a

def w37 : Nat := 0xaff0a0a0aff0a0a

def w38 : Nat := 0xc0c0c00cccccc00

def w39 : Nat := 0xc0c0c0c0c0c0c0c

def w40 : Nat := 0xd00dd000d00dd00

def w41 : Nat := 0xf000f000f000f00

def w42 : Nat := 0xf00afaa0f00afaa

def w43 : Nat := 0xf00ff000f00ff00

def w44 : Nat := 0xf0affaa0f0affaa

def w45 : Nat := 0xf0f00000f0f0000

def w46 : Nat := 0xf0f0f000f0f0f00

def w47 : Nat := 0xf0f0f00ffffff00

def w48 : Nat := 0xfaf00aa0faf00aa

def w49 : Nat := 0xfff00000fff0000

def w50 : Nat := 0xfff0aaa0fff0aaa

def w51 : Nat := 0x22002200f200f200

def w52 : Nat := 0x22220000f2f20000

def w53 : Nat := 0x22222200f2f2f200

def w54 : Nat := 0x2222222222222222

def w55 : Nat := 0x22222222f2f2f2f2

def w56 : Nat := 0x2222f2f22222f2f2

def w57 : Nat := 0x22f222f222f222f2

def w58 : Nat := 0x3030303030303030

def w59 : Nat := 0x30f030f030f030f0

def w60 : Nat := 0x3333330003030300

def w61 : Nat := 0x5000f0f05000f0f0

def w62 : Nat := 0x5050505050505050

def w63 : Nat := 0x5050f0f05050f0f0

def w64 : Nat := 0x5050ff505050ff50

def w65 : Nat := 0x50ff505050ff5050

def w66 : Nat := 0x5500550055005500

def w67 : Nat := 0x5500f5f05500f5f0

def w68 : Nat := 0x5500ff005500ff00

def w69 : Nat := 0x5550fff05550fff0

def w70 : Nat := 0x5555000055550000

def w71 : Nat := 0x5555550055555500

def w72 : Nat := 0x55f500f055f500f0

def w73 : Nat := 0x55ff000055ff0000

def w74 : Nat := 0x55ff50f055ff50f0

def w75 : Nat := 0x5757570057575700

def w76 : Nat := 0x5d0c5d0c5d0c5d0c

def w77 : Nat := 0x5d5d0c0c5d5d0c0c

def w78 : Nat := 0x5d5d5d005d5d5d00

def w79 : Nat := 0x5f005f005f005f00

def w80 : Nat := 0x5f0f55005f0f5500

def w81 : Nat := 0x5f550f005f550f00

def w82 : Nat := 0x5f5f00005f5f0000

def w83 : Nat := 0x5f5f5f005f5f5f00

def w84 : Nat := 0x7777770077777700

def w85 : Nat := 0x8888888888888888

def w86 : Nat := 0x88888888d8d8f8f8

def w87 : Nat := 0x8888cccc8888cccc

def w88 : Nat := 0x8888f8f88888f8f8

def w89 : Nat := 0x88f888f888f888f8

def w90 : Nat := 0xa0a0a0a0a0a0a0a0

def w91 : Nat := 0xa0a0ffa0a0a0ffa0

def w92 : Nat := 0xa0aa00aaa0aa00aa

def w93 : Nat := 0xa0f000f0a0f000f0

def w94 : Nat := 0xa0ff0000a0ff0000

def w95 : Nat := 0xa0ffa0a0a0ffa0a0

def w96 : Nat := 0xa2a2a2a2a2a2a2a2

def w97 : Nat := 0xa8a8a8a8a8a8a8a8

def w98 : Nat := 0xa8a8fcfca8a8fcfc

def w99 : Nat := 0xa8fca8fca8fca8fc

def w100 : Nat := 0xaa00aa00aa00aa00

def w101 : Nat := 0xaa00faf0aa00faf0

def w102 : Nat := 0xaa00ff00aa00ff00

def w103 : Nat := 0xaa222222aa222222

def w104 : Nat := 0xaa888888aa888888

def w105 : Nat := 0xaaa0fff0aaa0fff0

def w106 : Nat := 0xaaaa0000aaaa0000

def w107 : Nat := 0xaaaa0000fafaf0f0

def w108 : Nat := 0xaaaa0a0aaaaa0a0a

def w109 : Nat := 0xaaaaaa00aaaaaa00

def w110 : Nat := 0xaaaaaaaaaaaaaaaa

def w111 : Nat := 0xaaaafafaaaaafafa

def w112 : Nat := 0xaafa00f0aafa00f0

def w113 : Nat := 0xaaff0000aaff0000

def w114 : Nat := 0xaaffa0f0aaffa0f0

def w115 : Nat := 0xaf00af00af00af00

def w116 : Nat := 0xaf0faa00af0faa00

def w117 : Nat := 0xafaa0f00afaa0f00

def w118 : Nat := 0xafaaffaaafaaffaa

def w119 : Nat := 0xafaf0000afaf0000

def w120 : Nat := 0xafafaf00afafaf00

def w121 : Nat := 0xc0c0c0c0c0c0c0c0

def w122 : Nat := 0xcc00cc00cc00cc00

def w123 : Nat := 0xcc88cc88cc88cc88

def w124 : Nat := 0xcccc0000cccc0000

def w125 : Nat := 0xcccccc000c0c0c00

def w126 : Nat := 0xcccccccccccccccc

def w127 : Nat := 0xdd00dd000d000d00

def w128 : Nat := 0xdd00ff000d00ff00

def w129 : Nat := 0xdddd00000d0d0000

def w130 : Nat := 0xdddddd0000000000

def w131 : Nat := 0xdddddd000d0d0d00

def w132 : Nat := 0xdddddd00dddddd00

def w133 : Nat := 0xf0000000f0f0f0f0

def w134 : Nat := 0xf000f000f000f000

def w135 : Nat := 0xf000faaaf000faaa

def w136 : Nat := 0xf000ff00f000ff00

def w137 : Nat := 0xf050f050f050f050

def w138 : Nat := 0xf0a0ffaaf0a0ffaa

def w139 : Nat := 0xf0f00000f0f00000

def w140 : Nat := 0xf0f0f000f0f0f000

def w141 : Nat := 0xf0f0f0f000000000

def w142 : Nat := 0xf0f0f0f0f0000000

def w143 : Nat := 0xf0f0f0f0f0f0f0f0

def w144 : Nat := 0xf0fa00aaf0fa00aa

def w145 : Nat := 0xf0faf0fa00aa00aa

def w146 : Nat := 0xf0faf0faf0faf0fa

def w147 : Nat := 0xf0ff0000f0ff0000

def w148 : Nat := 0xf0ffa0aaf0ffa0aa

def w149 : Nat := 0xf222f222f222f222

def w150 : Nat := 0xf2f22222f2f22222

def w151 : Nat := 0xf3a2f3a2f3a2f3a2

def w152 : Nat := 0xf3f3a2a2f3f3a2a2

def w153 : Nat := 0xf3f3f30000000000

def w154 : Nat := 0xf3f3f300f3f3f300

def w155 : Nat := 0xf500f500f500f500

def w156 : Nat := 0xf555f000f555f000

def w157 : Nat := 0xf5f05500f5f05500

def w158 : Nat := 0xf5f0fff0f5f0fff0

def w159 : Nat := 0xf5f50000f5f50000

def w160 : Nat := 0xf5f5f500f5f5f500

def w161 : Nat := 0xf888f888f888f888

def w162 : Nat := 0xf8f88888f8f88888

def w163 : Nat := 0xfa00fa00fa00fa00

def w164 : Nat := 0xfa00fafafa00fafa

def w165 : Nat := 0xfaaaf000faaaf000

def w166 : Nat := 0xfaf0aa00faf0aa00

def w167 : Nat := 0xfafa0000fafa0000

def w168 : Nat := 0xfafa00fafafa00fa

def w169 : Nat := 0xfafaf0f0aaaa0000

def w170 : Nat := 0xfafaf0f0fafaf0f0

def w171 : Nat := 0xfafafa00fafafa00

def w172 : Nat := 0xfafafafafafafafa

def w173 : Nat := 0xfaffaaaafaffaaaa

def w174 : Nat := 0xfafff0f0fafff0f0

def w175 : Nat := 0xfca8fca8fca8fca8

def w176 : Nat := 0xfcf0fcf0fcf0fcf0

def w177 : Nat := 0xfcfca8a8fcfca8a8

def w178 : Nat := 0xfcfcfc0000000000

def w179 : Nat := 0xfcfcfc00fcfcfc00

def w180 : Nat := 0xfcfcfcfca8a8a8a8

def w181 : Nat := 0xfcfcfcfcfcfcfcfc

def w182 : Nat := 0xff000000ff000000

def w183 : Nat := 0xff000000fff0f0f0

def w184 : Nat := 0xff000f00ff000f00

def w185 : Nat := 0xff005500ff005500

def w186 : Nat := 0xff00aa00ff00aa00

def w187 : Nat := 0xff00f000ff00f000

def w188 : Nat := 0xff00ff00ff00ff00

def w189 : Nat := 0xff0a0a0aff0a0a0a

def w190 : Nat := 0xff0c0c0cff0c0c0c

def w191 : Nat := 0xff0f0000ff0f0000

def w192 : Nat := 0xff0faa0aff0faa0a

def w193 : Nat := 0xff222222ff222222

def w194 : Nat := 0xff22f222ff22f222

def w195 : Nat := 0xff22ff00fff2ff00

def w196 : Nat := 0xff22ff22fff2fff2

def w197 : Nat := 0xff505050ff505050

def w198 : Nat := 0xff550000ff550000

def w199 : Nat := 0xff55f050ff55f050

def w200 : Nat := 0xff888888ff888888

def w201 : Nat := 0xff88f888ff88f888

def w202 : Nat := 0xffa0a0a0ffa0a0a0

def w203 : Nat := 0xffa2a2a2ffa2a2a2

def w204 : Nat := 0xffa8a8a8ffa8a8a8

def w205 : Nat := 0xffaa0000ffaa0000

def w206 : Nat := 0xffaa0000fffaf0f0

def w207 : Nat := 0xffaa0f0affaa0f0a

def w208 : Nat := 0xffaaaaaaffaaaaaa

def w209 : Nat := 0xffaaf0a0ffaaf0a0

def w210 : Nat := 0xffaaff00ffaaff00

def w211 : Nat := 0xffaaffaaffaaffaa

def w212 : Nat := 0xffccccccffcccccc

def w213 : Nat := 0xfff00000fff00000

def w214 : Nat := 0xfff05550fff05550

def w215 : Nat := 0xfff0aaa0fff0aaa0

def w216 : Nat := 0xfff0f0f0ff000000

def w217 : Nat := 0xfff0f0f0fff0f0f0

def w218 : Nat := 0xfff0ff00fff0ff00

def w219 : Nat := 0xfff0fff0fff0fff0

def w220 : Nat := 0xfff22222fff22222

def w221 : Nat := 0xfff2ff22fff2ff22

def w222 : Nat := 0xfff88888fff88888

def w223 : Nat := 0xfffaf0f0ffaa0000

def w224 : Nat := 0xfffafff0ffaaff00

def w225 : Nat := 0xffff0000aaaa0000

def w226 : Nat := 0xffff0000ffff0000

def w227 : Nat := 0xffff0f00ffff0f00

def w228 : Nat := 0xffff2222fffff2f2

def w229 : Nat := 0xffff5500ffff5500

def w230 : Nat := 0xffffaaaaffffaaaa

def w231 : Nat := 0xfffff0f0fffff0f0

def w232 : Nat := 0xffffff000f0f0f00

def w233 : Nat := 0xffffff00ffffff00

def w234 : Nat := 0xffffffff00000000

def w235 : Nat := 0xffffffff0c0c0c0c

def w236 : Nat := 0xffffffffaaaaaaaa

def w237 : Nat := 0xffffffffcccccccc

def w238 : Nat := 0xffffffffff000000

def w239 : Nat := 0xffffffffff00ff00

def w240 : Nat := 0xffffffffffff0000

def n7_T : Nat := 0xe4e4e4e4e4e4e4e4
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,32,64,0x80]
def n7_QM : List Nat := [1,2,8,16]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d2_0 : List (List Nat) := [[w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0xb8b8b8b8b8b8b8b8
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,16,32,0x80]
def n8_QM : List Nat := [1,2,4,64]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d2_0 : List (List Nat) := [[w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 1 = n8_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 :=
  lowSearch n8_B n8_l2 (by decide +kernel)

def n10_T : Nat := 0x10b810b810b810b8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xf0f0,3,[0,1,3],true) :=
  mkSlice (w := 4) n10_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n10_B n8_B n8_L (by decide +kernel)
def n10_Z : List SliceD := [(0xf0f0,3,[0,1,3],true),(0xff,3,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n10_s0
  · exact n10_s1
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[3,4,5,7,12],[0,1,2,6,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,16,32,0x80,0x1000]
def n10_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d3_0 : List (List Nat) := [[w18,w110,w126,w143],[w58,w110,w126,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 2 = n10_d3.length := by decide +kernel
def n10_d4_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 :=
  levelStep_fast (nl := 2) (nx := n10_x3) (hintWords 4 32 [0xd8]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)

def n18_T : Nat := 0x7474747474747474
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,16,32,64]
def n18_QM : List Nat := [1,2,8,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d2_0 : List (List Nat) := [[w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 1) rfl rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 1 = n18_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 3 :=
  lowSearch n18_B n18_l2 (by decide +kernel)

def n19_T : Nat := 0xacacacacacacacac
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,32,0x80]
def n19_QM : List Nat := [1,2,16,64]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 15 4 4 16 0x1111 0xffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d2_0 : List (List Nat) := [[w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 1) rfl rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 1 = n19_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 3 :=
  lowSearch n19_B n19_l2 (by decide +kernel)

def n20_T : Nat := 0xa0aca0aca0aca0ac
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xcccc,3,[0,2,3],true) :=
  mkSlice (w := 2) n20_B n18_B n18_L (by decide +kernel)
def n20_Z : List SliceD := [(0xcccc,3,[0,2,3],true)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,5,7,13,15],[0,1,4,6,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,32,0x80,0x2000,0x8000]
def n20_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n24_T : Nat := 0xa2aea2aea2aea2ae
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xcccc,3,[0,2,3],true) :=
  mkSlice (w := 2) n24_B n18_B n18_L (by decide +kernel)
def n24_Z : List SliceD := [(0xcccc,3,[0,2,3],true)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5,7,9,13,15],[0,4,6,8,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32,0x80,0x200,0x2000,0x8000]
def n24_QM : List Nat := [1,16,64,0x100,0x400,0x800,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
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

def n26_T : Nat := 0x20e020e020e020e0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[5,6,7,13],[0,1,2,3,4,8,9,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [32,64,0x80,0x2000]
def n26_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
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

def n27_T : Nat := 0xaae0aae0aae0aae0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[5,6,7,9,11,13,15],[0,1,2,3,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [32,64,0x80,0x200,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)

def n29_T : Nat := 0xaa20aae0aa20aae0
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n29_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n29_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n29_B n26_B n26_L (by decide +kernel)
def n29_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[5,6,7,9,11,13,15,21,25,27,29,31],[1,2,3,4,8,10,12,14,17,19,20,22,23,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [32,64,0x80,0x200,0x800,0x2000,0x8000,0x200000,0x2000000,0x8000000,0x20000000,0x80000000]
def n29_QM : List Nat := [2,4,8,16,0x100,0x400,0x1000,0x4000,0x20000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x10000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 3 3 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xa08594]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n32_T : Nat := 0x5c5c5c5c5c5c5c5c
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,16,64]
def n32_QM : List Nat := [1,2,32,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w110,w126,w143]]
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

def n33_T : Nat := 0x5c005c005c005c
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,4,6],[0,1,5,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,16,64]
def n33_QM : List Nat := [1,2,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n39_T : Nat := 0xfebafebafebafeba
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,4,5,7,9,10,11,12,13,14,15],[0,2,6,8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_QM : List Nat := [1,4,64,0x100]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x45c045c045c045c0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n32_B n32_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[6,7,8,10,14],[0,1,2,3,4,5,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [64,0x80,0x100,0x400,0x4000]
def n40_QM : List Nat := [1,2,4,8,16,32,0x200,0x800,0x1000,0x2000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w66,w126,w143,w188],[w110,w121,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 2 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 2) (nx := n40_x3) (hintWords 4 32 [0x78]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n42_T : Nat := 0x10045c0010045c0
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n42_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n42_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,3)]),(0,[(2,0,3)]),(2,[]),(3,[(3,0,3)]),(3,[(0,1,2)]),(1,[]),(3,[]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[6,7,8,10,14,24],[0,2,3,4,5,9,11,12,15,16,22,23,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [64,0x80,0x100,0x400,0x4000,0x1000000]
def n42_QM : List Nat := [1,4,8,16,32,0x200,0x800,0x1000,0x8000,0x10000,0x400000,0x800000,0x2000000,0x4000000,0x10000000,0x40000000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 9 9 65535 6 16 65536 0x100010001000100010001 0xffffffffffffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w59,w66,w126,w226],[w12,w66,w122,w143],[w12,w110,w176,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 3 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w66,w122,w126,w143,w226],[w12,w66,w126,w143,w188],[w66,w126,w134,w143,w226],[w12,w39,w110,w143,w188],[w110,w126,w176,w188,w226],[w59,w110,w126,w188,w226],[w12,w110,w122,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 3) (nx := n42_x3) (hintWords 16 16 [0xba9baa9]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 7 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w66,w126,w143,w188,w226],[w110,w121,w126,w143,w188,w226],[w39,w110,w126,w143,w188,w226],[w110,w122,w126,w143,w188,w226],[w12,w110,w126,w143,w188],[w110,w126,w134,w143,w188,w226],[w41,w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 7) (nx := n42_x4) (hintWords 16 16 [0xfed9c5443ba43900,0x8b6fc6a22217]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 7 = n42_d5.length := by decide +kernel
def n42_d6_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 7) (nx := n42_x5) (hintWords 16 16 [0x90000000000000,0x7d7777636c6b6a00,0x77777777f33e]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6 : List (List Nat) := n42_d6_0
theorem n42_l6 : LevelN true n42_T 6 n42_d6 := n42_l6_0
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)

def n45_T : Nat := 0xa0fca0fca0fca0fc
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[2,3,4,5,6,7,13,15],[0,1,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [4,8,16,32,64,0x80,0x2000,0x8000]
def n45_QM : List Nat := [1,2,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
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

def n49_T : Nat := 0xa2eea2eea2eea2ee
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,5,6,7,9,13,15],[0,4,8,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x2000,0x8000]
def n49_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x4000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)

def n51_T : Nat := 0x5410541054105410
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[4,10,12,14],[0,1,2,3,5,6,7,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [16,0x400,0x1000,0x4000]
def n51_QM : List Nat := [1,2,4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0xefe0efe0efe0efe0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n52_B n8_B n8_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[5,6,7,8,9,10,11,13,14,15],[0,1,2,3,4,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n52_QM : List Nat := [1,2,4,8,16,0x1000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)

def n53_T : Nat := 0xab20ab20ab20ab20
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n8_B n8_L (by decide +kernel)
def n53_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[5,8,9,11,13,15],[0,1,2,3,4,6,7,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [32,0x100,0x200,0x800,0x2000,0x8000]
def n53_QM : List Nat := [1,2,4,8,16,64,0x80,0x400,0x1000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0xab20efe0ab20efe0
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n54_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n54_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n54_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n54_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n54_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s6 : SliceProp true n54_R n54_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n54_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s7 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n53_B n53_L (by decide +kernel)
def n54_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x3333,3,[0,2,3],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,4,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
  · exact n54_s5
  · exact n54_s6
  · exact n54_s7
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(7,[]),(6,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,21,24,25,27,29,31],[0,1,2,3,4,12,16,17,18,19,20,22,23,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def n54_QM : List Nat := [1,2,4,8,16,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x4000000,0x10000000,0x40000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 10 10 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d5_0 : List (List Nat) := [[w110,w124,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x43991800]) n54_cfg (LevelN_nil true n54_T 4) rfl rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 1) (nx := n54_x5) (hintWords 16 16 [0x2222222222222222,0x568888a847464543,0x8888888857]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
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

def n57_T : Nat := 0x7272727272727272
def n57_R : List Nat := [0,1,2]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
def n57_Z : List SliceD := []
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by simp [n57_Z]
def n57_C : List (Nat × List (Nat × Nat × Nat)) := []
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,16,32,64]
def n57_QM : List Nat := [1,4,8,0x80]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 0 0 15 4 4 16 0x1111 0xffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d2_0 : List (List Nat) := [[w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l2_0 : LevelN true n57_T 2 n57_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n57_cfg (LevelN_nil true n57_T 1) rfl rfl (by decide +kernel)
def n57_d2 : List (List Nat) := n57_d2_0
theorem n57_l2 : LevelN true n57_T 2 n57_d2 := n57_l2_0
def n57_x2 := toC16 n57_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len2 : 1 = n57_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 3 :=
  lowSearch n57_B n57_l2 (by decide +kernel)

def n58_T : Nat := 0x8d808d808d808d80
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xff00,3,[0,1,2],true) :=
  mkSlice (w := 8) n58_B n57_B n57_L (by decide +kernel)
def n58_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xff00,3,[0,1,2],true)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[[]],[7,8,10,11,15],[0,1,2,3,4,5,6,9,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [0x80,0x100,0x400,0x800,0x8000]
def n58_QM : List Nat := [1,2,4,8,16,32,64,0x200,0x1000,0x2000,0x4000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d3_0 : List (List Nat) := [[w85,w110,w143,w188],[w41,w110,w126,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n58_cfg (LevelN_nil true n58_T 2) rfl rfl (by decide +kernel)
def n58_d3 : List (List Nat) := n58_d3_0
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := n58_l3_0
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 2 = n58_d3.length := by decide +kernel
def n58_d4_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 2) (nx := n58_x3) (hintWords 4 32 [0xd2]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n59_T : Nat := 0x80d080d080d080d0
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[4,6,7,15],[0,1,2,3,5,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [16,64,0x80,0x8000]
def n59_QM : List Nat := [1,2,4,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n60_T : Nat := 0x7f207f207f207f20
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n60_B n18_B n18_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[5,8,9,10,11,12,13,14],[0,1,2,3,4,6,7,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n60_QM : List Nat := [1,2,4,8,16,64,0x80,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 :=
  lowSearch n60_B n60_l3 (by decide +kernel)

def n61_T : Nat := 0xddf0ddf0ddf0ddf0
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n19_B n19_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n61_s0
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[4,5,6,7,8,10,11,12,14,15],[0,1,2,3,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [16,32,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000]
def n61_QM : List Nat := [1,2,4,8,0x200,0x2000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 1 = n61_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 4 :=
  lowSearch n61_B n61_l3 (by decide +kernel)

def n62_T : Nat := 0x8800ddf08800ddf0
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n62_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n62_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n62_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xf0f0f0f0,4,[0,1,3,4],true) :=
  mkSlice (w := 4) n62_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0xf000f00,3,[0,1,4],true) :=
  mkSlice (w := 8) n62_B n57_B n57_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true),(0xf000f00,3,[0,1,4],true)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(1,[]),(2,[]),(4,[]),(3,[])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[4,5,6,7,8,10,11,12,14,15,27,31],[0,1,2,3,9,13,19,20,21,22,23,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [16,32,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x8000000,0x80000000]
def n62_QM : List Nat := [1,2,4,8,0x200,0x2000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 6 6 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2cb1a040]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n63_T : Nat := 0x7222722272227222
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n63_B n57_B n57_L (by decide +kernel)
def n63_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,5,9,12,13,14],[0,2,3,4,6,7,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,32,0x200,0x1000,0x2000,0x4000]
def n63_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x400,0x800,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n63_cfg (LevelN_nil true n63_T 2) rfl rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 1 = n63_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 4 :=
  lowSearch n63_B n63_l3 (by decide +kernel)

def n64_T : Nat := 0x8d008d008d008d00
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[8,10,11,15],[0,1,2,3,4,5,6,7,9,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [0x100,0x400,0x800,0x8000]
def n64_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x200,0x1000,0x2000,0x4000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 :=
  lowSearch n64_B n64_l3 (by decide +kernel)

def n65_T : Nat := 0x8d00dd008d00dd00
def n65_R : List Nat := [0,1,2,3,4]
def n65_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,24,28),(3,0,8),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n65_B n59_B n59_L (by decide +kernel)
def n65_Z : List SliceD := [(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n65_s0
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[8,10,11,12,14,15,24,26,27,31],[0,2,3,4,6,7,9,13,16,18,19,23,25,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [0x100,0x400,0x800,0x1000,0x4000,0x8000,0x1000000,0x4000000,0x8000000,0x80000000]
def n65_QM : List Nat := [1,4,8,16,64,0x80,0x200,0x2000,0x10000,0x40000,0x80000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 1 1 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d4_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n65_cfg (LevelN_nil true n65_T 3) rfl rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 1 = n65_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 5 :=
  lowSearch n65_B n65_l4 (by decide +kernel)

def n68_T : Nat := 0x88d888d888d888d8
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0xf0f0,3,[0,1,3],true) :=
  mkSlice (w := 4) n68_B n57_B n57_L (by decide +kernel)
def n68_Z : List SliceD := [(0xf0f0,3,[0,1,3],true)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n68_s0
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[3,4,6,7,11,15],[0,1,2,5,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [8,16,64,0x80,0x800,0x8000]
def n68_QM : List Nat := [1,2,4,32,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n68_cfg (LevelN_nil true n68_T 2) rfl rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 1 = n68_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 4 :=
  lowSearch n68_B n68_l3 (by decide +kernel)

def n69_T : Nat := 0xd8f8d8f8d8f8d8f8
def n69_R : List Nat := [0,1,2,3]
def n69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
def n69_Z : List SliceD := []
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by simp [n69_Z]
def n69_C : List (Nat × List (Nat × Nat × Nat)) := []
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[3,4,5,6,7,11,12,14,15],[0,1,2,8,9,10,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x4000,0x8000]
def n69_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_0 : LevelN true n69_T 3 n69_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n69_cfg (LevelN_nil true n69_T 2) rfl rfl (by decide +kernel)
def n69_d3 : List (List Nat) := n69_d3_0
theorem n69_l3 : LevelN true n69_T 3 n69_d3 := n69_l3_0
def n69_x3 := toC16 n69_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len3 : 1 = n69_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 4 :=
  lowSearch n69_B n69_l3 (by decide +kernel)

def n71_T : Nat := 0x8808d8f88808d8f8
def n71_R : List Nat := [0,1,2,3,4]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n71_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xf0f0f0f0,4,[0,1,3,4],true) :=
  mkSlice (w := 4) n71_B n60_B n60_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n71_s0
  · exact n71_s1
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[3,4,5,6,7,11,12,14,15,19,27,31],[0,1,2,8,9,10,13,17,18,20,21,22,23,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x4000,0x8000,0x80000,0x8000000,0x80000000]
def n71_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x40000000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 2 2 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d5_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0xf0]) n71_cfg (LevelN_nil true n71_T 4) rfl rfl (by decide +kernel)
def n71_d5 : List (List Nat) := n71_d5_0
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := n71_l5_0
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 1 = n71_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 6 :=
  lowSearch n71_B n71_l5 (by decide +kernel)

def n74_T : Nat := 0x800f8000800f800
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n74_B n26_B n26_L (by decide +kernel)
def n74_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n74_s0
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[11,12,13,14,15,27],[0,3,4,5,6,7,8,9,10,19,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [0x800,0x1000,0x2000,0x4000,0x8000,0x8000000]
def n74_QM : List Nat := [1,8,16,32,64,0x80,0x100,0x200,0x400,0x80000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 1 1 65535 6 16 65536 0x100010001000100010001 0xffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d4_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n74_cfg (LevelN_nil true n74_T 3) rfl rfl (by decide +kernel)
def n74_d4 : List (List Nat) := n74_d4_0
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := n74_l4_0
def n74_x4 := toC16 n74_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len4 : 1 = n74_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 5 :=
  lowSearch n74_B n74_l4 (by decide +kernel)

def n75_T : Nat := 0x2722272227222722
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n75_B n57_B n57_L (by decide +kernel)
def n75_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n75_s0
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[1,5,8,9,10,13],[0,2,3,4,6,7,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [2,32,0x100,0x200,0x400,0x2000]
def n75_QM : List Nat := [1,4,8,16,64,0x80,0x800,0x1000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l3_0 : LevelN true n75_T 3 n75_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n75_cfg (LevelN_nil true n75_T 2) rfl rfl (by decide +kernel)
def n75_d3 : List (List Nat) := n75_d3_0
theorem n75_l3 : LevelN true n75_T 3 n75_d3 := n75_l3_0
def n75_x3 := toC16 n75_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len3 : 1 = n75_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 4 :=
  lowSearch n75_B n75_l3 (by decide +kernel)

def n76_T : Nat := 0x7772777277727772
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n76_B n57_B n57_L (by decide +kernel)
def n76_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n76_s0
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[1,4,5,6,8,9,10,12,13,14],[0,2,3,7,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [2,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n76_QM : List Nat := [1,4,8,0x80,0x800,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d3_0 : List (List Nat) := [[w110,w126,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len3 : 1 = n76_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 4 :=
  lowSearch n76_B n76_l3 (by decide +kernel)

def n77_T : Nat := 0x7772272277722722
def n77_R : List Nat := [0,1,2,3,4]
def n77_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0x11111111,3,[2,3,4],false) :=
  mkSlice (w := 0) n77_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s1 : SliceProp true n77_R n77_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n77_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s2 : SliceProp true n77_R n77_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n77_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s3 : SliceProp true n77_R n77_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n77_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s4 : SliceProp true n77_R n77_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n77_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s5 : SliceProp true n77_R n77_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n77_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s6 : SliceProp true n77_R n77_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n77_B n76_B n76_L (by decide +kernel)
def n77_Z : List SliceD := [(0x11111111,3,[2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n77_s0
  · exact n77_s1
  · exact n77_s2
  · exact n77_s3
  · exact n77_s4
  · exact n77_s5
  · exact n77_s6
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(4,[]),(3,[]),(6,[]),(5,[])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[1,5,8,9,10,13,17,20,21,22,24,25,26,28,29,30],[0,2,3,4,6,7,11,12,14,15,16,18,19,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [2,32,0x100,0x200,0x400,0x2000,0x20000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n77_QM : List Nat := [1,4,8,16,64,0x80,0x800,0x1000,0x4000,0x8000,0x10000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d5_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5_0 : LevelN true n77_T 5 n77_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xba3d63488]) n77_cfg (LevelN_nil true n77_T 4) rfl rfl (by decide +kernel)
def n77_d5 : List (List Nat) := n77_d5_0
theorem n77_l5 : LevelN true n77_T 5 n77_d5 := n77_l5_0
def n77_x5 := toC16 n77_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len5 : 1 = n77_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 6 :=
  lowSearch n77_B n77_l5 (by decide +kernel)

def n78_T : Nat := 0xd8ddf800d8ddf800
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x11111111,3,[2,3,4],false) :=
  mkSlice (w := 0) n78_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s1 : SliceProp true n78_R n78_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n78_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s2 : SliceProp true n78_R n78_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n78_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s3 : SliceProp true n78_R n78_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n78_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s4 : SliceProp true n78_R n78_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n78_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s5 : SliceProp true n78_R n78_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n78_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s6 : SliceProp true n78_R n78_T (0xffff0000,4,[0,1,2,3],true) :=
  mkSlice (w := 16) n78_B n75_B n75_L (by decide +kernel)
def n78_Z : List SliceD := [(0x11111111,3,[2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],true)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n78_s0
  · exact n78_s1
  · exact n78_s2
  · exact n78_s3
  · exact n78_s4
  · exact n78_s5
  · exact n78_s6
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,1,2)]),(2,[(3,1,2)]),(3,[(2,0,1)]),(0,[]),(1,[]),(3,[]),(5,[]),(6,[]),(4,[]),(6,[(3,2,3)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[[]],[11,12,13,14,15,16,18,19,20,22,23,27,28,30,31],[0,2,3,4,5,6,7,8,9,10,17,21,24,25,26,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x800000,0x8000000,0x10000000,0x40000000,0x80000000]
def n78_QM : List Nat := [1,4,8,16,32,64,0x80,0x100,0x200,0x400,0x20000,0x200000,0x1000000,0x2000000,0x4000000,0x20000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 11 11 65535 15 16 65536 0x100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d4_0 : List (List Nat) := [[w41,w54,w110,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_0 : LevelN true n78_T 4 n78_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n78_cfg (LevelN_nil true n78_T 3) rfl rfl (by decide +kernel)
def n78_d4 : List (List Nat) := n78_d4_0
theorem n78_l4 : LevelN true n78_T 4 n78_d4 := n78_l4_0
def n78_x4 := toC16 n78_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len4 : 1 = n78_d4.length := by decide +kernel
def n78_d5_0 : List (List Nat) := [[w54,w110,w143,w188,w226],[w41,w110,w126,w188,w226],[w110,w126,w143,w182,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 :=
  levelStep_fast (nl := 1) (nx := n78_x4) (hintWords 16 16 [0xa7b29916b3543300]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5 : List (List Nat) := n78_d5_0
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := n78_l5_0
def n78_x5 := toC16 n78_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len5 : 3 = n78_d5.length := by decide +kernel
def n78_d6_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_0 : LevelN true n78_T 6 n78_d6_0 :=
  levelStep_fast (nl := 3) (nx := n78_x5) (hintWords 16 16 [0x54575466660b0000,0x6600000000000058,0x787d6666c666]) n78_cfg n78_l5 n78_len5 rfl (by decide +kernel)
def n78_d6 : List (List Nat) := n78_d6_0
theorem n78_l6 : LevelN true n78_T 6 n78_d6 := n78_l6_0
def n78_x6 := toC16 n78_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len6 : 1 = n78_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 7 :=
  lowSearch n78_B n78_l6 (by decide +kernel)

def n79_T : Nat := 0x888d0800888d0800
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,11,15),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n79_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n79_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s2 : SliceProp true n79_R n79_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n79_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s3 : SliceProp true n79_R n79_T (0xffff0000,4,[0,1,2,3],true) :=
  mkSlice (w := 16) n79_B n76_B n76_L (by decide +kernel)
def n79_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],true)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n79_s0
  · exact n79_s1
  · exact n79_s2
  · exact n79_s3
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(1,[]),(2,[]),(3,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[[]],[11,16,18,19,23,27,31],[0,2,3,7,9,10,15,17,20,21,22,24,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [0x800,0x10000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n79_QM : List Nat := [1,4,8,0x80,0x200,0x400,0x8000,0x20000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 5 5 65535 7 16 65536 0x1000100010001000100010001 0xffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d3_0 : List (List Nat) := [[w85,w146,w188,w226],[w85,w170,w188,w226],[w85,w143,w210,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l3_0 : LevelN true n79_T 3 n79_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n79_cfg (LevelN_nil true n79_T 2) rfl rfl (by decide +kernel)
def n79_d3 : List (List Nat) := n79_d3_0
theorem n79_l3 : LevelN true n79_T 3 n79_d3 := n79_l3_0
def n79_x3 := toC16 n79_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len3 : 3 = n79_d3.length := by decide +kernel
def n79_d4_0 : List (List Nat) := [[w85,w143,w188,w211,w226],[w18,w85,w143,w188,w226],[w85,w106,w143,w188,w226],[w70,w85,w143,w188,w226],[w110,w123,w143,w188,w226],[w110,w126,w146,w188,w226],[w110,w126,w170,w188,w226],[w110,w126,w143,w210,w226],[w87,w110,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 3) (nx := n79_x3) (hintWords 8 21 [0x3ebf5]) n79_cfg n79_l3 n79_len3 rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 9 = n79_d4.length := by decide +kernel
def n79_d5_0 : List (List Nat) := [[w85,w110,w143,w188,w226],[w110,w126,w143,w188,w211,w226],[w18,w110,w126,w143,w188,w226],[w106,w110,w126,w143,w188,w226],[w70,w110,w126,w143,w188,w226],[w29,w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 :=
  levelStep_fast (nl := 9) (nx := n79_x4) (hintWords 16 16 [0x62a0951187651100,0x8d073c2b]) n79_cfg n79_l4 n79_len4 rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len5 : 6 = n79_d5.length := by decide +kernel
def n79_d6_0 : List (List Nat) := [[w110,w126,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 :=
  levelStep_fast (nl := 6) (nx := n79_x5) (hintWords 16 16 [0x4837632222000050,0x2200000000000094,0xa34322222222]) n79_cfg n79_l5 n79_len5 rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
def n79_x6 := toC16 n79_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len6 : 1 = n79_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 7 :=
  lowSearch n79_B n79_l6 (by decide +kernel)

def n80_T : Nat := 0x888d0800d8ddf800
def n80_R : List Nat := [0,1,2,3,4,5]
def n80_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,0,16),(5,12,44)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0x1111111111111111,5,[2,3,4,5],false) :=
  mkSlice (w := 0) n80_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n80_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s2 : SliceProp true n80_R n80_T (0x3333333333333333,7,[0,2,3,4,5],false) :=
  mkSlice (w := 0) n80_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s3 : SliceProp true n80_R n80_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n80_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s4 : SliceProp true n80_R n80_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n80_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s5 : SliceProp true n80_R n80_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false) :=
  mkSlice (w := 4) n80_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s6 : SliceProp true n80_R n80_T (0xff00ff00ff00ff,5,[0,1,2,4,5],false) :=
  mkSlice (w := 0) n80_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s7 : SliceProp true n80_R n80_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],false) :=
  mkSlice (w := 8) n80_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s8 : SliceProp true n80_R n80_T (0xffff0000ffff,5,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n80_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s9 : SliceProp true n80_R n80_T (0xffff0000ffff0000,6,[0,1,2,3,5],true) :=
  mkSlice (w := 16) n80_B n77_B n77_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s10 : SliceProp true n80_R n80_T (0xffffffff,7,[0,1,2,3,4],false) :=
  mkSlice (w := 0) n80_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s11 : SliceProp true n80_R n80_T (0xffffffff00000000,7,[0,1,2,3,4],false) :=
  mkSlice (w := 32) n80_B n79_B n79_L (by decide +kernel)
def n80_Z : List SliceD := [(0x1111111111111111,5,[2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],false),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],false),(0xffff0000ffff,5,[0,1,2,3,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],true),(0xffffffff,7,[0,1,2,3,4],false),(0xffffffff00000000,7,[0,1,2,3,4],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n80_s0
  · exact n80_s1
  · exact n80_s2
  · exact n80_s3
  · exact n80_s4
  · exact n80_s5
  · exact n80_s6
  · exact n80_s7
  · exact n80_s8
  · exact n80_s9
  · exact n80_s10
  · exact n80_s11
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,1,4)]),(2,[(2,1,4)]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(3,[]),(0,[]),(1,[]),(5,[]),(7,[]),(9,[]),(10,[]),(4,[]),(11,[]),(3,[(0,2,3)]),(10,[(0,3,4)]),(11,[(0,3,4)]),(5,[(0,0,3)]),(11,[(0,0,4)]),(10,[(0,0,1),(0,0,4)]),(11,[(0,0,1),(0,0,4)]),(11,[(0,0,1)]),(9,[(0,0,1)]),(8,[(0,0,1)]),(7,[(0,0,1),(0,0,3)]),(2,[(0,1,4),(0,0,3)]),(10,[(0,0,4),(0,0,1)]),(2,[(0,0,3),(0,1,4)]),(0,[(0,0,3)]),(1,[(0,1,4)]),(2,[(0,1,4),(3,0,3)]),(2,[(0,0,3),(2,1,4)]),(11,[(0,0,4),(0,0,1)]),(0,[(2,0,3)]),(2,[(2,1,4),(0,0,3)]),(1,[(2,1,4)]),(2,[(2,1,4),(3,0,3)]),(5,[(0,0,3),(1,2,3)]),(2,[(0,0,3),(1,2,3)]),(7,[(0,0,3),(0,0,1)]),(0,[(1,1,2)]),(11,[(0,0,4),(1,3,4)]),(2,[(0,0,3),(3,2,3)]),(5,[(3,2,3),(0,0,3)]),(2,[(3,2,3),(0,0,3)]),(11,[(3,3,4),(0,0,4)]),(0,[(3,1,2)]),(10,[(0,0,1),(3,0,4)]),(11,[(0,0,1),(3,0,4)]),(5,[(3,0,3)]),(11,[(3,0,4)]),(10,[(3,0,4),(0,0,1)]),(11,[(3,0,4),(0,0,1)]),(2,[(3,0,3),(0,1,4)]),(2,[(3,0,3),(2,1,4)]),(10,[(0,0,1)]),(3,[(0,1,2)]),(4,[(0,0,1)]),(11,[(0,0,1),(1,2,5)]),(11,[(0,0,1),(3,2,5)]),(11,[(0,2,3)]),(1,[(0,1,2)]),(11,[(0,0,1),(0,2,3)]),(7,[(0,0,1)]),(5,[(0,0,1)]),(10,[(0,0,1),(0,2,3)]),(2,[(0,1,2),(0,1,4)]),(3,[(0,1,2),(0,1,4)]),(2,[(0,1,4),(0,1,2)]),(10,[(0,2,3),(0,0,1)]),(2,[(0,1,4),(3,1,2)]),(3,[(1,1,2)]),(11,[(1,2,3)]),(11,[(0,0,1),(1,2,3)]),(11,[(2,3,4),(0,0,1)]),(2,[(0,1,3),(1,2,5)]),(3,[(2,1,2)]),(11,[(2,2,3)]),(11,[(2,2,3),(0,0,1)]),(2,[(3,1,2),(1,3,5)]),(3,[(3,1,2),(1,3,5)]),(11,[(3,2,3),(1,4,5)]),(1,[(3,1,2),(1,3,5)]),(2,[(0,1,3),(2,2,5)]),(2,[(3,1,2),(2,3,5)]),(3,[(3,1,2),(2,3,5)]),(11,[(3,2,3),(2,4,5)]),(3,[(3,1,2)]),(11,[(3,2,3)]),(1,[(3,1,2)]),(11,[(3,2,3),(0,0,1)]),(10,[(3,2,3),(0,0,1)]),(10,[(0,0,1),(3,2,3)]),(2,[(3,1,2),(0,1,4)]),(3,[(3,1,2),(0,1,4)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(3,[(0,1,3)]),(11,[(0,2,4)]),(11,[(0,0,1),(0,2,4)]),(3,[(0,1,3),(1,2,5)]),(5,[(1,2,3)]),(11,[(0,2,4),(1,3,5)]),(3,[(0,1,3),(2,2,5)]),(5,[(2,2,3)]),(11,[(0,2,4),(2,3,5)]),(3,[(1,1,3)]),(11,[(1,2,4)]),(1,[(1,1,3)]),(11,[(0,0,1),(1,2,4)]),(3,[(2,1,3),(1,0,5)]),(3,[(2,1,3)]),(11,[(2,2,4)]),(1,[(2,1,3)]),(11,[(2,2,4),(0,0,1)]),(3,[(3,1,3)]),(11,[(3,2,4)]),(11,[(3,2,4),(0,0,1)]),(3,[(0,1,4)]),(3,[(2,1,4)]),(5,[(0,2,3)]),(9,[(0,0,1),(1,3,5)]),(11,[(0,0,1),(0,3,4)]),(2,[(0,2,3),(2,4,5)]),(2,[(0,2,3),(1,4,5)]),(3,[(1,2,3)]),(3,[(1,2,3),(3,0,5)]),(11,[(1,3,4)]),(11,[(0,0,1),(1,3,4)]),(2,[(1,2,3),(0,1,5)]),(3,[(1,2,3),(0,1,5)]),(11,[(1,3,4),(0,2,5)]),(2,[(1,2,3),(3,1,5)]),(3,[(1,2,3),(3,1,5)]),(11,[(1,3,4),(3,2,5)]),(3,[(2,2,3)]),(11,[(2,3,4)]),(3,[(3,2,3)]),(5,[(3,2,3)]),(11,[(3,3,4)]),(11,[(3,3,4),(0,0,1)]),(10,[(2,0,1)]),(11,[(2,0,1)]),(4,[(2,0,1)]),(5,[(2,0,1),(1,2,5)]),(7,[(2,0,1)]),(5,[(2,0,1)]),(9,[(2,0,1)]),(10,[(2,0,1),(0,2,3)]),(3,[(0,1,4),(0,1,2)]),(10,[(0,2,3),(2,0,1)]),(3,[(0,1,4),(3,1,2)]),(11,[(2,0,1),(0,2,3)]),(11,[(2,3,4),(2,0,1)]),(11,[(2,0,1),(1,2,3)]),(11,[(2,2,3),(2,0,1)]),(5,[(1,2,4)]),(5,[(2,2,4)]),(9,[(2,0,1),(1,2,5)]),(10,[(3,2,3),(2,0,1)]),(10,[(2,0,1),(3,2,3)]),(11,[(3,2,3),(2,0,1)]),(11,[(2,0,1),(0,2,4)]),(11,[(2,0,1),(1,2,4)]),(2,[(2,1,3),(1,0,5)]),(11,[(2,2,4),(2,0,1)]),(11,[(3,2,4),(2,0,1)]),(2,[(2,1,4),(1,0,5)]),(10,[(2,0,1),(1,2,5)]),(1,[(2,1,4),(2,0,5)]),(5,[(2,0,1),(2,4,5)]),(9,[(2,0,1),(1,3,5)]),(3,[(0,2,3),(2,0,5)]),(3,[(0,2,3),(1,0,5)]),(3,[(0,2,3),(2,4,5)]),(3,[(0,2,3),(1,4,5)]),(11,[(2,0,1),(0,3,4)]),(2,[(1,2,3),(3,0,5)]),(11,[(2,0,1),(1,3,4)]),(11,[(3,3,4),(2,0,1)]),(3,[(0,0,1)]),(6,[]),(8,[]),(5,[(3,0,2),(2,3,5)]),(4,[(3,2,3)]),(5,[(3,0,2)]),(2,[(0,0,1),(2,2,5)]),(11,[(0,0,2),(2,3,5)]),(11,[(0,0,2),(2,4,5)]),(10,[(0,0,2)]),(11,[(0,0,2)]),(3,[(1,0,1)]),(11,[(0,0,4),(1,0,2)]),(2,[(0,0,3),(0,1,2)]),(9,[(1,0,2)]),(4,[(1,2,3)]),(10,[(1,0,2)]),(11,[(1,0,2)]),(11,[(0,2,3),(1,0,2)]),(10,[(0,2,3)]),(11,[(2,2,4),(1,0,2)]),(11,[(1,0,2),(0,3,5)]),(3,[(1,0,1),(0,3,5)]),(11,[(1,0,2),(0,4,5)]),(2,[(1,2,3),(0,0,5)]),(10,[(1,3,4)]),(10,[(2,3,4)]),(10,[(3,3,4)]),(3,[(2,0,1)]),(2,[(2,0,1),(2,2,5)]),(11,[(2,0,2),(2,3,5)]),(2,[(2,0,1),(2,3,5)]),(11,[(2,0,2),(2,4,5)]),(10,[(2,0,2)]),(11,[(2,0,2)]),(11,[(2,0,2),(3,0,4)]),(3,[(3,0,1)]),(5,[(0,0,2)]),(11,[(3,0,2),(2,3,5)]),(11,[(3,0,2),(2,4,5)]),(9,[(3,0,2)]),(10,[(3,2,3)]),(7,[(0,0,3),(2,2,5)]),(10,[(3,0,2)]),(11,[(3,0,2)]),(11,[(3,2,3),(3,0,2)]),(11,[(3,0,2),(1,2,4)]),(3,[(0,0,2)]),(11,[(0,0,3),(2,4,5)]),(10,[(0,0,3)]),(11,[(0,0,3)]),(11,[(3,0,4),(0,0,3)]),(7,[(1,1,2)]),(3,[(2,0,2)]),(1,[(1,0,1)]),(3,[(3,0,2)]),(9,[(1,1,2)]),(10,[(1,1,2)]),(11,[(1,1,2)]),(11,[(0,0,3),(1,1,2)]),(7,[(0,2,4)]),(10,[(2,0,3)]),(10,[(3,0,3)]),(9,[(0,2,4)]),(6,[(0,2,4)]),(7,[(2,2,4)]),(11,[(2,0,3)]),(11,[(3,0,3)]),(9,[(2,2,4)]),(2,[(2,1,4),(0,0,2)]),(3,[(1,0,2)]),(10,[(1,0,3)]),(11,[(1,0,3)]),(7,[(1,1,2),(0,0,5)]),(5,[(1,0,2)]),(3,[(0,0,3),(1,2,5)]),(11,[(1,1,2),(0,0,5)]),(11,[(1,1,2),(1,0,3)]),(1,[(2,0,1)]),(7,[(2,1,2)]),(11,[(2,1,2),(1,0,3)]),(11,[(2,3,4),(1,0,3)]),(11,[(1,0,3),(0,4,5)]),(2,[(0,0,3),(1,2,5)]),(9,[(2,1,2)]),(10,[(2,1,2)]),(11,[(2,1,2)]),(7,[(0,2,3)]),(2,[(2,1,3),(2,0,5)]),(7,[(2,2,3)]),(2,[(0,1,4),(1,0,2)]),(10,[(0,0,4),(1,3,5)]),(2,[(2,1,4),(1,0,2)]),(11,[(0,0,4),(1,3,5)]),(9,[(1,0,3)]),(2,[(2,0,2),(1,1,5)]),(3,[(2,0,2),(1,1,5)]),(10,[(2,0,3),(1,2,5)]),(11,[(2,0,3),(1,2,5)]),(2,[(2,0,2),(2,1,5)]),(3,[(2,0,2),(2,1,5)]),(10,[(2,0,3),(2,2,5)]),(11,[(2,0,3),(2,2,5)]),(11,[(2,0,3),(2,4,5)]),(2,[(2,0,2),(2,3,5)]),(5,[(2,0,2)]),(11,[(2,0,3),(1,1,2)]),(10,[(0,2,4)]),(10,[(0,2,4),(2,3,5)]),(10,[(1,2,4)]),(10,[(2,2,4)]),(10,[(3,2,4)]),(1,[(0,1,4),(2,2,5)]),(2,[(2,1,4),(2,0,2)]),(2,[(3,0,2),(1,3,5)]),(3,[(3,0,2),(1,3,5)]),(10,[(3,0,3),(1,4,5)]),(11,[(3,0,3),(1,4,5)]),(5,[(3,0,2),(1,3,5)]),(7,[(2,0,3)]),(0,[(2,0,3),(1,1,2)]),(9,[(3,0,3)]),(3,[(0,0,3),(2,2,5)]),(11,[(3,0,3),(2,4,5)]),(2,[(0,0,3),(2,2,5)]),(2,[(3,0,2),(2,3,5)]),(3,[(3,0,2),(2,3,5)]),(10,[(3,0,3),(2,4,5)]),(10,[(0,0,4),(2,3,5)]),(11,[(0,0,4),(2,3,5)]),(7,[(0,0,3)]),(0,[(2,0,3),(3,1,2)]),(11,[(3,0,3),(0,0,4)]),(11,[(3,0,3),(1,1,2)]),(9,[(2,1,2),(2,0,5)]),(11,[(2,1,2),(2,0,5)]),(11,[(3,0,3),(1,3,4)]),(11,[(2,3,4),(3,0,3)]),(11,[(2,1,2),(3,0,3)]),(2,[(3,0,2),(0,1,4)]),(2,[(2,1,4),(3,0,2)]),(3,[(0,0,3)]),(2,[(0,0,3),(1,1,5)]),(3,[(0,0,3),(1,1,5)]),(10,[(0,0,4),(1,2,5)]),(11,[(0,0,4),(1,2,5)]),(2,[(0,0,3),(2,1,5)]),(3,[(0,0,3),(2,1,5)]),(10,[(0,0,4),(2,2,5)]),(11,[(0,0,4),(2,2,5)]),(1,[(2,1,3),(1,2,3)]),(5,[(0,0,3),(1,2,5)]),(5,[(0,0,3),(2,2,5)]),(10,[(0,0,4)]),(3,[(2,0,3)]),(3,[(3,0,3)]),(11,[(0,0,4),(1,1,2)]),(10,[(1,2,3)]),(10,[(2,2,3)]),(10,[(2,0,4)]),(10,[(3,0,4)]),(11,[(2,0,4)]),(3,[(1,0,3)]),(10,[(1,0,4)]),(11,[(1,0,4)]),(5,[(1,0,3)]),(11,[(1,1,2),(1,0,4)]),(2,[(1,2,4),(3,0,3)]),(2,[(2,2,4),(3,0,3)]),(11,[(1,0,4),(0,3,5)]),(11,[(2,1,2),(1,0,4)]),(2,[(2,1,4),(1,0,3)]),(2,[(2,0,3),(2,2,5)]),(11,[(2,0,4),(2,3,5)]),(5,[(2,0,3)]),(11,[(2,0,4),(1,1,2)]),(9,[(3,2,3)]),(9,[(3,2,3),(0,2,4)]),(2,[(2,1,4),(2,0,3)]),(11,[(2,0,4),(3,3,4)]),(11,[(3,0,4),(2,3,5)]),(11,[(3,0,4),(1,1,2)]),(11,[(2,1,2),(3,0,4)]),(10,[(1,1,2),(0,0,5)]),(7,[(1,1,2),(3,3,5)]),(11,[(1,1,2),(0,3,4)]),(3,[(1,2,3),(0,0,5)]),(5,[(1,2,3),(0,0,5)]),(11,[(1,3,4),(0,0,5)]),(5,[(1,2,3),(3,0,5)]),(11,[(1,3,4),(3,0,5)]),(11,[(1,1,2),(1,3,4)]),(11,[(2,3,4),(1,1,2)]),(11,[(3,3,4),(1,1,2)]),(10,[(2,1,2),(2,0,5)]),(7,[(2,1,2),(1,3,5)]),(11,[(2,1,2),(0,3,4)]),(2,[(1,2,3),(3,4,5)]),(11,[(2,1,2),(1,3,4)]),(11,[(2,3,4),(2,1,2)]),(11,[(3,3,4),(2,1,2)]),(11,[(0,2,3),(2,4,5)]),(11,[(3,2,4),(0,2,3)]),(9,[(1,2,3)]),(11,[(2,3,4),(1,2,3)]),(11,[(1,2,3),(0,4,5)]),(11,[(2,2,3),(2,4,5)]),(10,[(3,2,3),(1,4,5)]),(10,[(3,2,3),(2,4,5)]),(11,[(3,2,3),(0,2,4)]),(10,[(1,3,4),(3,2,3)]),(10,[(3,2,3),(1,3,4)]),(5,[(1,2,3),(3,4,5)]),(10,[(3,2,3),(2,3,4)]),(10,[(2,3,4),(3,2,3)]),(2,[(3,1,2),(1,2,3)]),(11,[(3,2,3),(1,3,4)]),(2,[(2,2,3),(3,1,2)]),(11,[(2,3,4),(3,2,3)]),(10,[(0,2,4),(1,3,5)]),(5,[(2,2,3),(1,2,3)]),(11,[(0,2,4),(1,3,4)]),(11,[(3,3,4),(0,2,4)]),(2,[(1,1,3),(0,2,5)]),(11,[(1,2,4),(0,3,5)]),(10,[(2,2,4),(1,0,5)]),(11,[(2,2,4),(1,0,5)]),(3,[(2,1,3),(2,0,5)]),(10,[(2,2,4),(2,0,5)]),(11,[(2,2,4),(2,0,5)]),(7,[(2,2,3),(2,0,5)]),(11,[(2,2,4),(2,3,5)]),(11,[(2,2,4),(3,3,4)]),(11,[(3,2,4),(2,3,5)]),(9,[(0,2,4),(1,3,5)]),(10,[(1,3,4),(0,0,5)]),(10,[(1,3,4),(3,0,5)]),(9,[(2,2,4),(1,3,5)]),(2,[(2,1,4),(0,2,3)]),(11,[(0,3,4),(2,2,5)]),(11,[(0,3,4),(1,2,5)]),(7,[(2,2,4),(2,2,3)]),(5,[(1,2,3),(0,4,5)]),(10,[(1,3,4),(3,2,5)]),(2,[(2,1,4),(1,2,3)]),(2,[(2,1,4),(2,2,3)]),(2,[(2,1,4),(3,2,3)]),(10,[(0,3,4),(1,1,5)]),(11,[(0,3,4),(1,1,5)]),(9,[(1,1,3)]),(7,[(1,1,3)]),(10,[(0,3,4),(2,1,5)]),(11,[(0,3,4),(2,1,5)]),(9,[(2,1,3)]),(7,[(2,1,3)]),(9,[(1,3,4)]),(7,[(1,3,4)]),(9,[(3,3,4)]),(7,[(3,3,4)]),(10,[(1,3,4),(0,2,5)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[[]],[11,12,13,14,15,16,18,19,20,22,28,43,48,50,55,63],[0,3,4,6,7,8,9,10,17,21,24,26,29,44,47,54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x10000000,0x80000000000,0x1000000000000,0x4000000000000,0x80000000000000,0x8000000000000000]
def n80_QM : List Nat := [1,8,16,64,0x80,0x100,0x200,0x400,0x20000,0x200000,0x1000000,0x4000000,0x20000000,0x100000000000,0x800000000000,0x40000000000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 462 462 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d2_0 : List (List Nat) := [[w47,w85,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l2_0 : LevelN true n80_T 2 n80_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n80_cfg (LevelN_nil true n80_T 1) rfl rfl (by decide +kernel)
def n80_d2 : List (List Nat) := n80_d2_0
theorem n80_l2 : LevelN true n80_T 2 n80_d2 := n80_l2_0
def n80_x2 := toC16 n80_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len2 : 1 = n80_d2.length := by decide +kernel
def n80_d3_0 : List (List Nat) := [[w85,w117,w141,w233],[w41,w47,w85,w106],[w86,w169,w188,w226],[w47,w110,w117,w126],[w15,w38,w110,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_0 : LevelN true n80_T 3 n80_d3_0 :=
  levelStep_fast (nl := 1) (nx := n80_x2) (hintWords 512 7 [0x73b9dce]) n80_cfg n80_l2 n80_len2 rfl (by decide +kernel)
def n80_d3 : List (List Nat) := n80_d3_0
theorem n80_l3 : LevelN true n80_T 3 n80_d3 := n80_l3_0
def n80_x3 := toC16 n80_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len3 : 5 = n80_d3.length := by decide +kernel
def n80_d4_0 : List (List Nat) := [[w106,w141,w161,w188,w226],[w85,w134,w169,w188,w226],[w85,w117,w141,w188,w226],[w85,w117,w143,w233,w234],[w41,w85,w169,w188,w226],[w41,w85,w106,w141,w233],[w0,w85,w169,w188,w226],[w85,w143,w169,w224,w226],[w32,w85,w143,w169,w226],[w84,w106,w141,w143,w188],[w47,w85,w106,w143,w188],[w4,w84,w106,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_0 : LevelN true n80_T 4 n80_d4_0 :=
  levelStep_fast (nl := 5) (nx := n80_x3) (hintWords 512 7 [0x39fd0e7f3b9dce]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_1 : List (List Nat) := [[w7,w84,w106,w143,w234],[w70,w141,w161,w188,w226],[w41,w47,w85,w110,w226],[w84,w143,w188,w225,w234],[w41,w47,w54,w110,w226],[w43,w110,w132,w143,w234],[w55,w110,w143,w195,w226],[w55,w110,w128,w143,w226],[w53,w110,w143,w188,w226],[w110,w131,w143,w188,w226],[w9,w41,w110,w119,w126],[w96,w143,w229,w234,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_1 : LevelN true n80_T 4 n80_d4_1 :=
  levelStep_fast (nl := 5) (nx := n80_x3) (hintWords 512 7 [0x1cf]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_2 : List (List Nat) := [[w7,w96,w143,w229,w234],[w110,w113,w143,w179,w234],[w110,w113,w143,w233,w235],[w47,w110,w113,w126,w143],[w143,w180,w210,w226,w234],[w110,w117,w126,w141,w233],[w41,w47,w106,w110,w126],[w15,w47,w110,w126,w226],[w38,w41,w47,w110,w226],[w31,w41,w47,w110,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_2 : LevelN true n80_T 4 n80_d4_2 :=
  levelStep_fast (nl := 5) (nx := n80_x3) (hintWords 512 7 [0x3a5d2e7f47a3ce]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4 : List (List Nat) := (n80_d4_0 ++ (n80_d4_1 ++ n80_d4_2))
theorem n80_l4 : LevelN true n80_T 4 n80_d4 := (LevelN_append n80_l4_0 (LevelN_append n80_l4_1 n80_l4_2))
def n80_x4 := toC16 n80_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len4 : 34 = n80_d4.length := by decide +kernel
def n80_d5_0 : List (List Nat) := [[w106,w143,w161,w188,w226,w234],[w85,w106,w134,w141,w188,w226],[w89,w106,w143,w188,w226,w234],[w85,w117,w143,w188,w226,w234],[w41,w85,w106,w141,w188,w226],[w41,w85,w106,w143,w233,w234],[w85,w143,w169,w188,w226],[w85,w106,w141,w143,w188,w233],[w29,w85,w106,w141,w143,w188],[w4,w85,w106,w143,w188,w233],[w4,w29,w85,w106,w143,w188],[w84,w106,w143,w188,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_0 : LevelN true n80_T 5 n80_d5_0 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x74ba1d1e873f9dce,0x75064321974fa3d3,0x74fb1d7eb757a5cf,0xf85c3e1f0a051d9,0x3b42eecf5c7c3e]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_1 : List (List Nat) := [[w7,w85,w106,w143,w233,w234],[w7,w29,w85,w106,w143,w234],[w70,w143,w161,w188,w226,w234],[w70,w85,w134,w141,w188,w226],[w70,w89,w143,w188,w226,w234],[w81,w85,w143,w188,w226,w234],[w41,w70,w85,w141,w188,w226],[w110,w141,w161,w188,w226],[w110,w143,w188,w222,w226,w234],[w85,w143,w188,w227,w234,w236],[w1,w85,w143,w188,w227,w234],[w85,w110,w143,w227,w234,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_1 : LevelN true n80_T 5 n80_d5_1 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x7389e4fedf6c7fda,0x4f27944a1db]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_2 : List (List Nat) := [[w7,w85,w110,w143,w227,w234],[w85,w110,w143,w147,w233,w234],[w14,w85,w110,w143,w147,w234],[w85,w143,w147,w188,w234,w236],[w1,w85,w143,w147,w188,w234],[w43,w85,w110,w143,w147,w234],[w85,w110,w143,w147,w234,w239],[w7,w85,w110,w143,w147,w234],[w41,w85,w110,w141,w226,w233],[w14,w41,w85,w110,w141,w226],[w43,w85,w110,w143,w233,w234],[w43,w85,w118,w143,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_2 : LevelN true n80_T 5 n80_d5_2 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x773a667]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_3 : List (List Nat) := [[w43,w85,w92,w143,w226,w234],[w110,w143,w188,w201,w226,w234],[w110,w141,w143,w188,w200,w226],[w85,w110,w143,w188,w216,w226],[w84,w110,w141,w143,w188,w226],[w47,w85,w110,w143,w188,w226],[w85,w110,w143,w183,w188,w226],[w4,w110,w143,w188,w200,w226],[w85,w110,w143,w188,w226,w232],[w4,w84,w110,w143,w188,w226],[w143,w188,w200,w226,w234,w236],[w1,w143,w188,w200,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_3 : LevelN true n80_T 5 n80_d5_3 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0xecf73b1d7]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_4 : List (List Nat) := [[w110,w143,w200,w226,w234,w239],[w7,w110,w143,w200,w226,w234],[w84,w143,w188,w226,w234,w236],[w1,w84,w143,w188,w226,w234],[w7,w84,w110,w143,w226,w234],[w46,w85,w188,w226,w234,w236],[w1,w46,w85,w188,w226,w234],[w7,w46,w85,w110,w226,w234],[w110,w143,w188,w220,w226,w234],[w54,w110,w143,w227,w234,w239],[w7,w54,w110,w143,w227,w234],[w54,w110,w143,w147,w233,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_4 : LevelN true n80_T 5 n80_d5_4 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0xb359273b5dd]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_5 : List (List Nat) := [[w14,w54,w110,w143,w147,w234],[w43,w54,w110,w143,w147,w234],[w54,w110,w143,w147,w234,w239],[w7,w54,w110,w143,w147,w234],[w41,w110,w150,w188,w226,w234],[w41,w54,w110,w141,w226,w233],[w14,w41,w54,w110,w141,w226],[w110,w143,w150,w221,w226,w234],[w40,w110,w143,w150,w226,w234],[w43,w54,w110,w143,w233,w234],[w110,w132,w139,w143,w188,w234],[w110,w143,w188,w194,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_5 : LevelN true n80_T 5 n80_d5_5 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0xeff7fbcb4]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_6 : List (List Nat) := [[w110,w141,w143,w188,w193,w226],[w54,w110,w143,w188,w216,w226],[w110,w132,w141,w143,w188,w226],[w47,w54,w110,w143,w188,w226],[w51,w55,w110,w143,w188,w226],[w55,w110,w143,w188,w196,w226],[w16,w55,w110,w143,w188,w226],[w55,w110,w127,w143,w188,w226],[w52,w55,w110,w143,w188,w226],[w55,w110,w143,w188,w226,w228],[w10,w55,w110,w143,w188,w226],[w55,w110,w129,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_6 : LevelN true n80_T 5 n80_d5_6 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x787c0a546a951bde,0x6ea4]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_7 : List (List Nat) := [[w55,w110,w143,w182,w188,w226],[w55,w110,w143,w188,w226,w233],[w14,w55,w110,w143,w188,w226],[w29,w55,w110,w143,w188,w226],[w54,w110,w143,w183,w188,w226],[w4,w110,w143,w188,w193,w226],[w54,w110,w143,w188,w226,w232],[w4,w110,w132,w143,w188,w226],[w110,w143,w193,w226,w234,w239],[w7,w110,w143,w193,w226,w234],[w110,w143,w188,w193,w234,w240],[w8,w110,w143,w188,w193,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_7 : LevelN true n80_T 5 n80_d5_7 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x2957e37f1f894ac0,0x78fc6c0]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_8 : List (List Nat) := [[w54,w143,w188,w208,w226,w238],[w30,w54,w143,w188,w208,w226],[w20,w54,w143,w188,w226,w238],[w20,w30,w54,w143,w188,w226],[w110,w130,w132,w143,w188,w226],[w3,w110,w132,w143,w188,w226],[w7,w110,w132,w143,w226,w234],[w7,w46,w54,w110,w226,w234],[w29,w106,w126,w143,w163,w234],[w33,w110,w143,w226,w234,w237],[w2,w33,w110,w143,w226,w234],[w33,w110,w126,w143,w234,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_8 : LevelN true n80_T 5 n80_d5_8 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 2 64 []) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_9 : List (List Nat) := [[w41,w110,w119,w126,w233,w234],[w14,w97,w143,w211,w226,w234],[w7,w97,w143,w211,w226,w234],[w97,w143,w188,w205,w226,w234],[w1,w143,w175,w188,w226,w234],[w7,w110,w143,w175,w226,w234],[w7,w110,w143,w151,w226,w234],[w110,w126,w143,w188,w223,w226],[w110,w126,w143,w188,w206,w226],[w17,w110,w143,w188,w226,w234],[w110,w143,w181,w229,w234,w239],[w7,w110,w143,w181,w229,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_9 : LevelN true n80_T 5 n80_d5_9 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x4fe2be4]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_10 : List (List Nat) := [[w96,w143,w188,w229,w234],[w39,w110,w143,w229,w234,w239],[w7,w39,w110,w143,w229,w234],[w110,w113,w143,w181,w233,w234],[w39,w110,w113,w143,w233,w234],[w110,w113,w126,w141,w143,w233],[w4,w110,w113,w126,w143,w233],[w110,w113,w143,w233,w234,w237],[w2,w110,w113,w143,w233,w234],[w110,w113,w126,w141,w174,w188],[w61,w110,w113,w126,w141,w188],[w68,w110,w113,w143,w181,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_10 : LevelN true n80_T 5 n80_d5_10 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x79fcde5f37968140,0x517d3e8]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_11 : List (List Nat) := [[w68,w110,w113,w143,w234,w237],[w68,w110,w113,w126,w141,w143],[w4,w68,w110,w113,w126,w143],[w110,w113,w143,w181,w234,w239],[w7,w110,w113,w143,w181,w234],[w39,w110,w113,w143,w234,w239],[w7,w39,w110,w113,w143,w234],[w99,w106,w143,w188,w226,w234],[w99,w110,w143,w226,w234,w239],[w7,w99,w110,w143,w226,w234],[w66,w110,w143,w179,w226,w234],[w76,w110,w143,w226,w234,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_11 : LevelN true n80_T 5 n80_d5_11 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x1e711c4e8b45]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_12 : List (List Nat) := [[w7,w76,w110,w143,w226,w234],[w66,w96,w143,w226,w233,w234],[w14,w66,w96,w143,w226,w234],[w66,w96,w143,w226,w234,w239],[w7,w66,w96,w143,w226,w234],[w110,w126,w143,w157,w233,w234],[w47,w66,w110,w126,w143,w226],[w143,w181,w210,w226,w234,w236],[w68,w110,w143,w181,w233,w234],[w29,w68,w110,w143,w181,w234],[w68,w110,w126,w141,w143,w233],[w29,w68,w110,w126,w141,w143]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_12 : LevelN true n80_T 5 n80_d5_12 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x1eaf4d47cde5]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_13 : List (List Nat) := [[w4,w68,w110,w126,w143,w233],[w4,w29,w68,w110,w126,w143],[w68,w110,w143,w233,w234,w237],[w29,w68,w110,w143,w234,w237],[w68,w110,w143,w181,w234,w240],[w8,w68,w110,w143,w181,w234],[w110,w126,w141,w165,w188,w226],[w110,w126,w134,w169,w188,w226],[w110,w117,w126,w141,w188,w226],[w110,w117,w126,w143,w233,w234],[w41,w110,w126,w169,w188,w226],[w41,w106,w110,w126,w141,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_13 : LevelN true n80_T 5 n80_d5_13 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x7ac77d1f5f439f4b,0xf674fd7d2]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_14 : List (List Nat) := [[w110,w126,w143,w169,w224,w226],[w32,w110,w126,w143,w169,w226],[w47,w106,w110,w126,w143,w188],[w110,w143,w177,w226,w234,w239],[w7,w110,w143,w177,w226,w234],[w96,w143,w186,w188,w226,w234],[w96,w143,w226,w230,w234,w239],[w7,w96,w143,w226,w230,w234],[w110,w143,w152,w226,w234,w239],[w7,w110,w143,w152,w226,w234],[w27,w110,w143,w188,w226,w234],[w1,w98,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_14 : LevelN true n80_T 5 n80_d5_14 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x5cae223f6763add5]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_15 : List (List Nat) := [[w98,w110,w143,w226,w234,w239],[w7,w98,w110,w143,w226,w234],[w70,w97,w143,w226,w234,w239],[w7,w70,w97,w143,w226,w234],[w77,w110,w143,w226,w234,w239],[w7,w77,w110,w143,w226,w234],[w110,w143,w188,w204,w226,w234],[w75,w110,w143,w188,w226,w234],[w28,w110,w143,w226,w234,w239],[w7,w28,w110,w143,w226,w234],[w28,w110,w143,w188,w234,w240],[w8,w28,w110,w143,w188,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_15 : LevelN true n80_T 5 n80_d5_15 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 64 10 [0x8fe]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_16 : List (List Nat) := [[w7,w109,w143,w181,w226,w234],[w7,w71,w143,w181,w226,w234],[w110,w143,w178,w179,w188,w226],[w6,w110,w143,w179,w188,w226],[w7,w110,w143,w179,w226,w234],[w110,w143,w188,w203,w226,w234],[w78,w110,w143,w188,w226,w234],[w110,w143,w190,w226,w234,w239],[w7,w110,w143,w190,w226,w234],[w110,w143,w188,w190,w234,w240],[w8,w110,w143,w188,w190,w234],[w110,w143,w153,w154,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_16 : LevelN true n80_T 5 n80_d5_16 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x63ea186]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_17 : List (List Nat) := [[w5,w110,w143,w154,w188,w226],[w7,w110,w143,w154,w226,w234],[w7,w39,w71,w143,w226,w234],[w110,w143,w147,w233,w234,w237],[w2,w110,w143,w147,w233,w234],[w14,w110,w143,w147,w234,w237],[w2,w14,w110,w143,w147,w234],[w41,w47,w110,w126,w226],[w38,w47,w110,w143,w188,w226],[w31,w47,w110,w143,w188,w226],[w4,w110,w188,w212,w217,w226],[w4,w25,w110,w188,w212,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_17 : LevelN true n80_T 5 n80_d5_17 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 512 7 [0x7bb3d9ef6e78d899,0x7bfdd7bf677bb9ef]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5_18 : List (List Nat) := [[w4,w22,w110,w188,w217,w226],[w4,w22,w25,w110,w188,w226],[w110,w121,w126,w188,w226,w232],[w39,w110,w126,w188,w226,w232],[w110,w125,w143,w188,w226,w232],[w60,w110,w143,w188,w226,w232],[w4,w71,w121,w126,w188,w226],[w4,w39,w71,w126,w188,w226],[w104,w143,w188,w208,w226,w234],[w103,w143,w188,w208,w226,w234],[w110,w126,w142,w188,w217,w226],[w110,w126,w133,w188,w217,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_18 : LevelN true n80_T 5 n80_d5_18 :=
  levelStep_fast (nl := 34) (nx := n80_x4) (hintWords 2 64 []) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5 : List (List Nat) := ((((n80_d5_0 ++ n80_d5_1) ++ (n80_d5_2 ++ n80_d5_3)) ++ ((n80_d5_4 ++ n80_d5_5) ++ (n80_d5_6 ++ (n80_d5_7 ++ n80_d5_8)))) ++ (((n80_d5_9 ++ n80_d5_10) ++ (n80_d5_11 ++ (n80_d5_12 ++ n80_d5_13))) ++ ((n80_d5_14 ++ n80_d5_15) ++ (n80_d5_16 ++ (n80_d5_17 ++ n80_d5_18)))))
theorem n80_l5 : LevelN true n80_T 5 n80_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n80_l5_0 n80_l5_1) (LevelN_append n80_l5_2 n80_l5_3)) (LevelN_append (LevelN_append n80_l5_4 n80_l5_5) (LevelN_append n80_l5_6 (LevelN_append n80_l5_7 n80_l5_8)))) (LevelN_append (LevelN_append (LevelN_append n80_l5_9 n80_l5_10) (LevelN_append n80_l5_11 (LevelN_append n80_l5_12 n80_l5_13))) (LevelN_append (LevelN_append n80_l5_14 n80_l5_15) (LevelN_append n80_l5_16 (LevelN_append n80_l5_17 n80_l5_18)))))
def n80_x5 := toC16 n80_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len5 : 228 = n80_d5.length := by decide +kernel
def n80_d6_0 : List (List Nat) := [[w85,w106,w134,w143,w188,w226,w234],[w85,w106,w143,w188,w219,w226,w234],[w23,w85,w106,w143,w188,w226,w234],[w41,w85,w106,w143,w188,w226,w234],[w85,w106,w141,w143,w188,w226],[w4,w85,w106,w143,w188,w226],[w85,w106,w143,w188,w233,w234],[w29,w85,w106,w143,w188,w234],[w70,w85,w134,w143,w188,w226,w234],[w70,w85,w143,w188,w219,w226,w234],[w23,w70,w85,w143,w188,w226,w234],[w41,w70,w85,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_0 : LevelN true n80_T 6 n80_d6_0 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 512 7 [0xa45dcf168b017ce,0xb4581ce882fa02a,0xc05e2fe9f48522a,0xc462311889c6231,0xc8642914f505232,0xa46a291a0cc6432,0x75babd2e78a45229,0xe06229150dc6a36,0xdc6e381c0e04e38,0xefb1d71d0e46e37,0xf4783c1e0f0783c,0xf85c3e1f0f07fd9,0xbba62e1f0f85c3e,0x7685c2e2075faa2e,0x748040150b8542e,0x108822a150f05c1d,0x110882e221108443,0x3bb9db17763ac44,0xb4580eef12893dd,0x780924a168b03bdf]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_1 : List (List Nat) := [[w70,w85,w141,w143,w188,w226],[w4,w70,w85,w143,w188,w226],[w110,w143,w161,w188,w226,w234],[w49,w85,w110,w143,w188,w226,w234],[w45,w85,w110,w134,w188,w226,w234],[w85,w110,w134,w141,w188,w226],[w14,w85,w110,w143,w219,w226,w234],[w85,w110,w143,w188,w213,w226,w234],[w89,w110,w143,w188,w226,w234],[w85,w110,w143,w188,w191,w226,w234],[w85,w110,w143,w188,w227,w234],[w85,w110,w143,w147,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_1 : LevelN true n80_T 6 n80_d6_1 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 512 7 [0x1245e33229146833,0x130924b2591c964b,0x124984af07749249,0xe88e381c8e8724b,0x9e4fee738361b,0x8c9e4ff093c9e00,0x164b0571693c9e23,0x160b65a2d7849e5a,0x158ae57eef3cae57,0x18401e23015cae5c,0x740462300000361b,0xac5a4f2a93c9fde,0x194ca1e32998ca4d,0xb0d0683299c5865,0x158ac5616793c62c,0x1a45a2d0e873cde5,0x3d1e7]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_2 : List (List Nat) := [[w85,w110,w143,w147,w188,w234],[w41,w85,w110,w139,w188,w226,w234],[w41,w85,w110,w141,w188,w226],[w41,w85,w110,w143,w226,w233,w234],[w14,w41,w85,w110,w143,w226,w234],[w110,w143,w162,w188,w226,w234],[w85,w110,w143,w218,w226,w234],[w43,w85,w110,w143,w188,w226,w234],[w43,w85,w110,w143,w226,w234],[w85,w110,w139,w143,w188,w233,w234],[w29,w85,w110,w139,w143,w188,w234],[w85,w110,w143,w187,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_2 : LevelN true n80_T 6 n80_d6_2 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 512 7 [0xb4d46c35078d66a,0x7afce562b7abd22d,0x158b85c2a8b3dbec,0x158ac5a2b1c8ac56,0x748e271399c4e873,0x79cebeff71c4e3e0,0x7a0ec69387b89fd3,0x2d1686c37ef,0x1849e4f1188c9e4f,0xb45a613e184f67a,0x1549e4f2a9549e4f,0x7c0d41c0e8acaa2b,0x1a4562bf5fc3e5f1,0xb45a693f9a4fc7d,0x7c09e4f2793c9e4f,0x7ccd456]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_3 : List (List Nat) := [[w88,w110,w143,w188,w226,w234],[w85,w110,w143,w184,w188,w226,w234],[w13,w29,w85,w110,w143,w188,w234],[w85,w110,w136,w143,w188,w226,w234],[w85,w110,w141,w143,w182,w188,w226],[w85,w110,w141,w143,w188,w226,w233],[w14,w85,w110,w141,w143,w188,w226],[w29,w85,w110,w141,w143,w188,w226],[w4,w85,w110,w143,w182,w188,w226],[w4,w85,w110,w143,w188,w226,w233],[w4,w14,w85,w110,w143,w188,w226],[w4,w29,w85,w110,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_3 : LevelN true n80_T 6 n80_d6_3 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 512 7 [0x8c00000da10581b,0x13c9e4f278b05823,0x7d0884d159949e4f,0xcbabf600937ea01,0xccac4ff77dc9a33,0xaff1d62795bde32,0xbf42b2795805f9,0xe4ac4f1c8dfaffb,0x3b037]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_4 : List (List Nat) := [[w110,w143,w182,w188,w200,w226,w234],[w110,w143,w188,w200,w226,w234],[w85,w110,w143,w182,w188,w226,w238],[w30,w85,w110,w143,w182,w188,w226],[w84,w110,w143,w188,w226,w234],[w85,w110,w140,w188,w226,w234],[w46,w85,w110,w188,w226,w234],[w110,w143,w149,w188,w226,w234],[w49,w54,w110,w143,w188,w226,w234],[w45,w54,w110,w134,w188,w226,w234],[w54,w110,w134,w141,w188,w226],[w14,w54,w110,w143,w219,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_4 : LevelN true n80_T 6 n80_d6_4 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0xb42d06c1b0008f,0x7e5f40781e7f5fc,0x8c237fdfe23c8f,0x6c5506c9424891,0xb03e08c230781e,0x7da018002c0b1d9,0x13c9825e02155fb,0x13c2c0b09726497,0x1544f13c4f1544f,0x158561581e2684f,0xb09a2709b26856,0x2051560480c2c,0x294a62980501000,0x2942308ca6138a5,0x29458160aa14ca5,0x16459164ac164ab,0x2a0aa2a8a529459,0xaf1d8aa2a8ad]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_5 : List (List Nat) := [[w54,w110,w143,w188,w213,w226,w234],[w57,w110,w143,w188,w226,w234],[w54,w110,w143,w188,w191,w226,w234],[w54,w110,w143,w188,w227,w234],[w54,w110,w143,w147,w188,w226,w234],[w54,w110,w143,w147,w188,w234],[w41,w54,w110,w139,w188,w226,w234],[w41,w54,w110,w141,w188,w226],[w41,w54,w110,w143,w226,w233,w234],[w14,w41,w54,w110,w143,w226,w234],[w110,w143,w150,w188,w226,w234],[w54,w110,w143,w218,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_5 : LevelN true n80_T 6 n80_d6_5 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x10000007a06e06,0x294a729c2308c05,0x2901c074a529ca5,0x781e19865194a3,0x2a4661986619866,0x1a0681986619c66,0x2a0a82a0a92a4a9,0x1aa0a8247d82207,0x1ac6b1ac6b0786a,0x824a82a06b1ac6c,0x29e0e2a60d8320b,0x2a0a82aca82d8a8,0x1d0742d4741cc73,0x8420f2d4b51d074,0x1f4b783ca51ee09,0x1000002101fa0a,0x294b42d20e29405,0x2942308e12844a5,0x1ec61184a5294a5,0x1e87c1e87a1e87a,0x294a729ca729c7a,0xa429ca429ca5]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_6 : List (List Nat) := [[w43,w54,w110,w143,w188,w226,w234],[w43,w54,w110,w143,w226,w234],[w54,w110,w139,w143,w188,w233,w234],[w29,w54,w110,w139,w143,w188,w234],[w54,w110,w143,w187,w188,w226,w234],[w56,w110,w143,w188,w226,w234],[w54,w110,w143,w184,w188,w226,w234],[w13,w29,w54,w110,w143,w188,w234],[w54,w110,w136,w143,w188,w226,w234],[w54,w110,w141,w143,w182,w188,w226],[w54,w110,w141,w143,w188,w226,w233],[w14,w54,w110,w141,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_6 : LevelN true n80_T 6 n80_d6_6 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x82e131f47d84c6b,0x1f47e1a469290a4,0x1f47d1fc7d1f47d,0x84e14294a5294a5,0x741b8541e1aca8,0x10002e8a90001c,0x294a52942308c05,0x29066238a52a4a5,0xcc8c858a0110a3,0xca18230a385c32,0x2a0a583e1928c33,0x210]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_7 : List (List Nat) := [[w29,w54,w110,w141,w143,w188,w226],[w55,w110,w143,w188,w226],[w4,w54,w110,w143,w182,w188,w226],[w4,w54,w110,w143,w188,w226,w233],[w4,w14,w54,w110,w143,w188,w226],[w4,w29,w54,w110,w143,w188,w226],[w110,w143,w182,w188,w193,w226,w234],[w110,w143,w188,w193,w226,w234],[w54,w143,w182,w188,w208,w226,w234],[w20,w54,w143,w182,w188,w226,w234],[w54,w110,w143,w182,w188,w226,w238],[w30,w54,w110,w143,w182,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_7 : LevelN true n80_T 6 n80_d6_7 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x2f4a4290a4294a8,0x86e1a2f88d2348d,0x8862087e1e8761c,0x2fc372fcc02fc37,0x2fc372fc372fc37,0x300a5300a5300a5,0x8962488e22300a5,0xe48d89ca489a22,0x8a0a488ca52a037,0x2a0a50e4378a48d,0x6cc189624,0x3042489e160781e,0x8c238ae2a304c1,0x30e2f8b8c28b62c,0x314c48c22e8c630,0x8c62f]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_8 : List (List Nat) := [[w110,w132,w143,w188,w226,w234],[w54,w110,w140,w188,w226,w234],[w46,w54,w110,w188,w226,w234],[w94,w110,w126,w143,w188,w234],[w79,w110,w126,w143,w226,w233,w234],[w14,w82,w110,w126,w143,w188,w234],[w110,w126,w143,w188,w202,w226,w234],[w83,w110,w126,w143,w188,w226,w234],[w91,w110,w126,w143,w188,w226,w234],[w95,w110,w126,w143,w188,w226,w234],[w106,w126,w134,w172,w188,w226,w234],[w106,w126,w143,w163,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_8 : LevelN true n80_T 6 n80_d6_8 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x2a43e29c0031c00,0x8e3308e320781e,0x29ca78a6182a614,0x260a525c978d0a7,0x260982649826098,0x294a7294a5294a7,0x2a0a82a0a80789b,0x2709b26c9b2689a,0x110cc8d4a726c9b,0x110ce334cd11044,0x70cc338ce338ce,0x31c0006c3e34422,0x35c440809a06c00,0x8d8d8]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_9 : List (List Nat) := [[w106,w126,w143,w172,w188,w233,w234],[w29,w106,w126,w143,w172,w188,w234],[w110,w126,w134,w167,w188,w226,w234],[w110,w126,w172,w184,w188,w226,w234],[w13,w29,w110,w126,w172,w188,w234],[w29,w110,w126,w143,w163,w226,w234],[w33,w110,w126,w143,w226,w234],[w110,w126,w143,w167,w188,w233,w234],[w26,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w171,w188,w226,w234],[w110,w126,w143,w168,w188,w226,w234],[w110,w126,w143,w164,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_9 : LevelN true n80_T 6 n80_d6_9 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x8d8423383b0f0d9,0x32e361d4441a0d8,0x1f8761d82308c76,0x8e47e1fa388dc7e,0x6c0032c1e074cc,0x25c1b000e208c21,0x1d81e08c211d47b]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_10 : List (List Nat) := [[w70,w126,w143,w155,w188,w226,w234],[w110,w126,w143,w155,w226,w233,w234],[w110,w126,w143,w159,w188,w233,w234],[w110,w126,w143,w188,w189,w226,w234],[w110,w126,w143,w160,w188,w226,w234],[w36,w110,w126,w143,w188,w226,w234],[w37,w110,w126,w143,w188,w226,w234],[w110,w115,w126,w143,w226,w233,w234],[w41,w110,w119,w126,w188,w226,w234],[w110,w119,w126,w143,w188,w233,w234],[w62,w110,w126,w188,w227,w234],[w41,w62,w110,w126,w226,w233,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_10 : LevelN true n80_T 6 n80_d6_10 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x3a41c078e70700e,0x842306c003a81e,0x84970001b0f8c7,0x741b0001b00023,0x8e8f307cf23c022,0x1a0f108a3a3d01d,0x1a0f21a0681a068,0x3c8d91a0683c868,0x8e8d9364d9364f2,0xf7]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_11 : List (List Nat) := [[w14,w41,w62,w110,w126,w226,w234],[w62,w110,w126,w187,w188,w226,w234],[w110,w126,w143,w188,w197,w226,w234],[w110,w120,w126,w143,w188,w226,w234],[w64,w110,w126,w143,w188,w226,w234],[w65,w110,w126,w143,w188,w226,w234],[w73,w110,w143,w181,w188,w226,w234],[w13,w73,w110,w126,w143,w188,w234],[w73,w110,w126,w141,w143,w188,w226],[w4,w73,w110,w126,w143,w188,w226],[w70,w100,w143,w181,w188,w226,w234],[w70,w100,w126,w141,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_11 : LevelN true n80_T 6 n80_d6_11 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 256 8 [0x21f29a1b00e2001b,0x1c23]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_12 : List (List Nat) := [[w4,w70,w100,w126,w143,w188,w226],[w110,w126,w143,w166,w188,w226,w234],[w74,w110,w126,w143,w188,w226,w234],[w101,w110,w126,w143,w188,w226,w234],[w110,w116,w126,w143,w188,w226,w234],[w97,w143,w188,w211,w226,w234],[w110,w143,w175,w188,w226,w234],[w14,w110,w143,w181,w211,w226,w234],[w110,w143,w181,w188,w205,w226,w234],[w110,w143,w151,w188,w226,w234],[w14,w39,w110,w143,w211,w226,w234],[w39,w110,w143,w188,w205,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_12 : LevelN true n80_T 6 n80_d6_12 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x44c1c06c002e861,0x79004491240101,0x8ed13400ff45114,0x459164023d8f113,0x8f90001403,0x8fcfe08c2345114,0x46400001158f63b,0x4501b06c1c46118,0x46e404642308d14,0x4751c]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_13 : List (List Nat) := [[w43,w110,w126,w143,w211,w226,w234],[w44,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w188,w209,w226,w234],[w110,w126,w143,w188,w207,w226,w234],[w110,w126,w136,w143,w211,w226,w234],[w110,w126,w138,w143,w188,w226,w234],[w14,w110,w126,w141,w143,w211,w226],[w110,w126,w141,w143,w188,w205,w226],[w4,w14,w110,w126,w143,w211,w226],[w4,w110,w126,w143,w188,w205,w226],[w110,w143,w181,w188,w198,w226,w234],[w110,w126,w143,w188,w198,w231,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_13 : LevelN true n80_T 6 n80_d6_13 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x4846906c001f469,0x842348c1b00122,0x8e42494219047e,0x90c1b071270881e,0x131]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_14 : List (List Nat) := [[w110,w126,w141,w143,w188,w198,w226],[w4,w110,w126,w143,w188,w198,w226],[w110,w126,w143,w144,w188,w226,w234],[w18,w43,w110,w126,w143,w226,w234],[w110,w126,w143,w188,w199,w226,w234],[w18,w110,w126,w143,w187,w226,w234],[w21,w110,w126,w143,w188,w226,w234],[w48,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w145,w188,w226],[w19,w110,w126,w143,w188,w226],[w110,w143,w181,w188,w229,w234],[w39,w110,w143,w188,w229,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_14 : LevelN true n80_T 6 n80_d6_14 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x1a5290088d0048c,0x1b4d87f0887e,0x4a4ba078230852d,0x4e8320c82108d2d,0x4192c08d0608d3a,0x4ad0b085074e906,0x400370dc370dc21,0x5013c4f1004093d,0x9113f4f53d4f540,0x919184f13c4f245,0x4f13f4fd3c4f53c,0x91d40501184793c,0x248]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_15 : List (List Nat) := [[w110,w126,w141,w143,w188,w229],[w4,w110,w126,w143,w188,w229],[w110,w113,w143,w181,w188,w226,w234],[w39,w110,w113,w143,w188,w226,w234],[w110,w113,w126,w143,w188,w231,w234],[w13,w110,w113,w126,w143,w188,w234],[w110,w113,w126,w141,w143,w188,w226],[w4,w110,w113,w126,w143,w188,w226],[w110,w113,w126,w143,w233,w234],[w110,w113,w126,w143,w174,w188,w234],[w61,w110,w113,w126,w143,w188,w234],[w68,w110,w113,w126,w143,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_15 : LevelN true n80_T 6 n80_d6_15 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x4f93e0cd090cc33,0x4f93e4fd3e50140,0x4f93e4fd3f4290a,0x501420e50e0e439,0x519459254450142,0x52044075455264a,0x52e4b5282207947,0x1d875530751d64c,0x9354c5324a9254c,0x5324c92d4c5324e,0x5154993d4553145,0x5325051d481101d,0x52c761d94551475,0x94c44948449454b,0x254]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_16 : List (List Nat) := [[w110,w113,w143,w181,w188,w234],[w39,w110,w113,w143,w188,w234],[w110,w113,w126,w141,w143,w188],[w4,w110,w113,w126,w143,w188],[w66,w106,w143,w181,w188,w226,w234],[w66,w106,w126,w141,w143,w188,w226],[w4,w66,w106,w126,w143,w188,w226],[w99,w110,w143,w188,w226,w234],[w66,w110,w143,w181,w226,w233,w234],[w14,w66,w110,w143,w181,w226,w234],[w76,w110,w143,w188,w226,w234],[w66,w96,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_16 : LevelN true n80_T 6 n80_d6_16 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x51d479464952100,0x5214852148334cd,0x4614795a5551548,0x51d455154752147,0x95ccd3344492947,0x92e5093c330ce58,0x524cd3354952653,0x5150a4294952545,0x930390e54952545,0x964cd534cd53654,0xe106424313f902,0x500d0b43827,0x965134002308c00,0x9265b968cf33d00,0x6c00001449701c,0x974cf33c2308c1b,0x46118078084625e,0x461189195046007,0x9825f33ccf54551,0x98a61]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_17 : List (List Nat) := [[w39,w66,w110,w143,w226,w233,w234],[w14,w39,w66,w110,w143,w226,w234],[w110,w126,w143,w157,w188,w226,w234],[w66,w110,w126,w139,w143,w233,w234],[w110,w114,w126,w143,w188,w226,w234],[w67,w110,w126,w143,w188,w226,w234],[w80,w110,w126,w143,w188,w226,w234],[w66,w110,w126,w141,w143,w226,w233],[w14,w66,w110,w126,w141,w143,w226],[w4,w66,w110,w126,w143,w226,w233],[w4,w14,w66,w110,w126,w143,w226],[w63,w110,w126,w188,w233,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_17 : LevelN true n80_T 6 n80_d6_17 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x981460724a54a5f,0x98d3c1840006d53,0x51c0006d2251e63,0x52a640ca4b4f143,0x3647e52c379307b,0x3d0d93d03e364f2,0x5803e0f8d9364f4,0x3d03e364f43d160,0x3d0f43d03e364f4,0x15f3d15f3d0d9]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_18 : List (List Nat) := [[w29,w63,w110,w126,w188,w234],[w110,w143,w181,w210,w226,w234],[w110,w126,w141,w143,w210,w226],[w4,w110,w126,w143,w210,w226],[w68,w110,w143,w181,w188,w226,w234],[w68,w110,w126,w143,w219,w226,w234],[w23,w68,w110,w126,w143,w226,w234],[w68,w110,w126,w141,w143,w188,w226],[w4,w68,w110,w126,w143,w188,w226],[w68,w110,w126,w143,w233,w234],[w29,w68,w110,w126,w143,w234],[w68,w110,w126,w143,w158,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_18 : LevelN true n80_T 6 n80_d6_18 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x110ce57d5f3d0f4,0x11044338ce110ce,0x338f4110ce110ce,0x3f9154541c4541c,0x5851d4741c994fe,0x45515455153f961,0x494320c90441127,0x585254950641925,0x495274950641961,0x4952749d0641925,0xdd0b42c370dd25,0x5210b42d610dd61,0x5194452d4a99e66,0x9a10a4294907822,0x1d4769ae6a51669,0xfa665314c0f83e,0x5314c0fa6c5314c,0x52d4c52d4c9aa68,0x1104452d4b0f94c,0x9ae691126d11267,0x52d4a]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_19 : List (List Nat) := [[w68,w93,w110,w126,w143,w226,w234],[w68,w110,w143,w181,w226,w234],[w68,w110,w126,w141,w143,w226],[w4,w68,w110,w126,w143,w226],[w106,w110,w143,w181,w188,w233,w234],[w29,w106,w110,w143,w181,w188,w234],[w110,w126,w143,w165,w188,w226,w234],[w106,w110,w126,w134,w141,w188,w226],[w69,w110,w126,w143,w188,w226,w234],[w110,w112,w126,w143,w188,w226,w234],[w110,w117,w126,w143,w188,w226,w234],[w41,w106,w110,w126,w141,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_19 : LevelN true n80_T 6 n80_d6_19 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x411049466651944,0x58962519465101c,0x9be6e52d4451144,0x94e684290a5294a,0x589625294a0c832,0x52d4b5294a52d4a,0xdc379526a5294a,0xfa665883758837,0x9c1581126752100,0x418dd9c4229c11d,0x8c215195c73d0a,0x9dd109d465614c,0x8c654755c06c00,0x9d01e9ca739c821,0x2757490a418f3]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_20 : List (List Nat) := [[w41,w106,w110,w126,w143,w233,w234],[w110,w126,w143,w169,w188,w226],[w106,w110,w126,w141,w143,w188,w233],[w29,w106,w110,w126,w141,w143,w188],[w107,w110,w126,w143,w188,w226],[w4,w106,w110,w126,w143,w188,w233],[w4,w29,w106,w110,w126,w143,w188],[w110,w143,w177,w188,w226,w234],[w110,w143,w181,w186,w188,w226,w234],[w96,w143,w188,w226,w230,w234],[w110,w143,w152,w188,w226,w234],[w39,w110,w143,w186,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_20 : LevelN true n80_T 6 n80_d6_20 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0xca750edd336673,0xc8230c83275032,0x9de769d27156c23,0x9d6780cdd59a0d9,0xdc2175a6933949,0xdc370dc370855a,0x339450e5d79a8d9,0x40102014037626b,0x8c235bd6f00000,0x4600e4600e9ea79,0x9f1189ed6f5bc1e,0x151545180367d,0x8d6f5bc1b06c00,0x1739ee7f9f823]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_21 : List (List Nat) := [[w50,w110,w126,w143,w188,w226,w234],[w110,w126,w134,w141,w188,w226,w230],[w110,w126,w143,w188,w215,w226,w234],[w110,w126,w143,w188,w191,w230,w234],[w110,w126,w143,w188,w192,w226,w234],[w23,w110,w126,w143,w186,w226,w234],[w110,w126,w143,w147,w188,w230,w234],[w110,w126,w143,w148,w188,w226,w234],[w41,w110,w126,w141,w188,w226,w230],[w110,w126,w141,w143,w186,w188,w226],[w4,w110,w126,w143,w186,w188,w226],[w110,w143,w181,w185,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_21 : LevelN true n80_T 6 n80_d6_21 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x4190a1645806c00,0x1cc6a1ac6a06c00,0x13da001b42874]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_22 : List (List Nat) := [[w110,w126,w141,w143,w185,w188,w226],[w4,w110,w126,w143,w185,w188,w226],[w11,w29,w110,w143,w181,w188,w234],[w110,w126,w135,w143,w188,w226,w234],[w11,w49,w110,w126,w143,w188,w234],[w11,w110,w126,w134,w141,w188,w226],[w110,w126,w143,w188,w214,w226,w234],[w24,w110,w126,w143,w188,w226,w234],[w42,w110,w126,w143,w188,w226,w234],[w11,w110,w126,w143,w147,w188,w234],[w11,w41,w110,w126,w141,w188,w226],[w11,w29,w110,w126,w141,w143,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_22 : LevelN true n80_T 6 n80_d6_22 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 512 7 [0x883c0246cf8028c,0x5eef46aa0800373f]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_23 : List (List Nat) := [[w4,w11,w29,w110,w126,w143,w188],[w102,w110,w143,w181,w188,w226,w234],[w39,w102,w110,w143,w188,w226,w234],[w102,w110,w126,w143,w219,w226,w234],[w102,w110,w126,w141,w143,w188,w226],[w4,w102,w110,w126,w143,w188,w226],[w98,w110,w143,w188,w226,w234],[w70,w97,w143,w188,w226,w234],[w77,w110,w143,w188,w226,w234],[w110,w126,w143,w156,w188,w226,w234],[w70,w110,w126,w134,w141,w188,w226],[w105,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_23 : LevelN true n80_T 6 n80_d6_23 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x500d0a5f97e,0x400474002308c00,0x40283a084711e81,0x4010044d000796c,0x700e0391645957,0xa104711c481201c,0x6c000380003a85,0x70474602308c1b,0x461504611846118,0x6e87a184711c1c,0x1605908c2114c00,0x1dd]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_24 : List (List Nat) := [[w72,w110,w126,w143,w188,w226,w234],[w81,w110,w126,w143,w188,w226,w234],[w41,w70,w110,w126,w141,w188,w226],[w97,w110,w143,w182,w188,w226,w234],[w97,w110,w143,w188,w226,w233,w234],[w14,w97,w110,w143,w188,w226,w234],[w29,w97,w110,w143,w188,w226,w234],[w28,w110,w143,w182,w188,w226,w234],[w28,w110,w143,w188,w226,w234],[w109,w143,w181,w188,w226,w234],[w71,w143,w181,w188,w226,w234],[w110,w143,w179,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_24 : LevelN true n80_T 6 n80_d6_24 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x77c651bc1d0001b,0x7810a418731d06f,0xa241c0710007288,0x784f4001c0f913,0x44e3b0710045981,0x701c6081b11100,0x2388e08c2300000,0xa368ca2e8a60982,0x388e2070fe6101c,0x619846118461585,0x4010040094a38fe,0x2509461d8731cc7,0xa3cfe6209425094,0xfe970fe0701c,0x1ec7b1ec7b25c00,0x3f90208e9108e90,0xa48fe]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_25 : List (List Nat) := [[w96,w110,w143,w182,w188,w226,w234],[w96,w110,w143,w188,w226,w233,w234],[w14,w96,w110,w143,w188,w226,w234],[w29,w96,w110,w143,w188,w226,w234],[w110,w143,w182,w188,w190,w226,w234],[w110,w143,w188,w190,w226,w234],[w110,w143,w154,w188,w226,w234],[w39,w71,w143,w188,w226,w234],[w110,w126,w143,w147,w233,w234],[w14,w110,w126,w143,w147,w234],[w110,w126,w143,w147,w173,w188,w234],[w34,w110,w126,w143,w147,w188,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_25 : LevelN true n80_T 6 n80_d6_25 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0xa501c0711807293,0x78a54601c5425f,0x46260461505458c,0x701c634001101c,0x6358d2388e06c1b,0xa629708c23a5a95,0x2601b06d190701c,0x8e991ec7b1ec7b,0x4629b4642308e9a,0x6218831c9431cc7,0x61d874611831cc7,0x48521825e7a7119,0xa7a9d485211ec7b,0x4847e1ec7b1ed21,0x1ed7a1b1211b121,0x1f87e829e81b06c,0x2789e1f87ea829f,0x1ac6a]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_26 : List (List Nat) := [[w43,w110,w126,w143,w147,w234],[w41,w110,w126,w141,w226,w233],[w14,w41,w110,w126,w141,w226],[w43,w110,w126,w143,w233,w234],[w43,w110,w118,w126,w143,w226,w234],[w43,w92,w110,w126,w143,w226,w234],[w29,w108,w126,w143,w188,w234],[w110,w141,w143,w182,w188,w212,w226],[w22,w110,w141,w143,w182,w188,w226],[w110,w126,w143,w182,w188,w216,w226],[w110,w126,w143,w188,w216,w226],[w109,w126,w141,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_26 : LevelN true n80_T 6 n80_d6_26 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x82deb1b06c1ed21,0x1f87e338ce1f87e,0x1ec7b6707b1fc7f,0x5ee7583dee4187b,0x419066759d41906,0x67ea14199d6759d,0x4199f67c7e1f906,0x7bc7e1f9a01f99d,0x1f9a0681a068210,0x69921486137c07b,0x484d936521485a6,0x4847f484d936521,0x887e1f4697c47f,0x6bdb06c1f24d87f,0x1104411044111af,0x338443384110444,0x6d08c004ce6c0ce,0x8d0a42a177d421,0xc9b46d1b409423,0x615b56d43241832,0x419b56d5866d585,0x106]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_27 : List (List Nat) := [[w71,w126,w141,w143,w188,w226],[w47,w110,w126,w143,w188,w226],[w110,w126,w143,w182,w183,w188,w226],[w110,w126,w143,w183,w188,w226],[w4,w110,w143,w182,w188,w212,w226],[w4,w22,w110,w143,w182,w188,w226],[w4,w110,w126,w182,w188,w217,w226],[w4,w25,w110,w126,w182,w188,w226],[w110,w126,w143,w188,w226,w232],[w4,w109,w126,w143,w188,w226],[w4,w71,w126,w143,w188,w226],[w110,w143,w188,w208,w212,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_27 : LevelN true n80_T 6 n80_d6_27 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x6d9b60cc330cc33,0x6d9b6621b661d87,0x8c9ca8ea241906,0x865f7418e308d06,0x6799e4267899106,0x366a14199e67906,0x7e1b708d0642509,0xa91b76dc2108626,0xa92a7a988d00aa5,0xa9ea56e9b91faa6,0xaa5bcaa2287e9bb,0x850e366abaa9bc,0x6d5866190b085bd,0xdc3742c370ddb5,0x6d988621850dd85,0xab0390e4390e5b6,0x6c17ab987ab587]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_28 : List (List Nat) := [[w22,w110,w143,w188,w208,w226,w234],[w110,w126,w143,w188,w208,w226,w238],[w30,w110,w126,w143,w188,w208,w226],[w20,w110,w143,w188,w212,w226,w234],[w20,w110,w126,w143,w188,w226,w238],[w20,w30,w110,w126,w143,w188,w226],[w104,w110,w143,w182,w188,w226,w234],[w110,w143,w188,w212,w217,w226,w234],[w25,w110,w143,w188,w212,w226,w234],[w103,w110,w143,w182,w188,w226,w234],[w22,w110,w143,w188,w217,w226,w234],[w22,w25,w110,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_28 : LevelN true n80_T 6 n80_d6_28 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x314928b824002af,0x701b000c42462f,0x72ae000178c630,0x709c10001ba901e,0x6c24a948e05c1b,0xa980006c1e072af,0xa9c8e00024719c5]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6_29 : List (List Nat) := [[w110,w126,w143,w188,w217,w226,w238],[w30,w110,w126,w143,w188,w217,w226],[w25,w110,w126,w143,w188,w226,w238],[w110,w126,w142,w143,w182,w188,w226],[w110,w126,w133,w143,w182,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_29 : LevelN true n80_T 6 n80_d6_29 :=
  levelStep_fast (nl := 228) (nx := n80_x5) (hintWords 1024 6 [0x9821ac423096b0,0x942208c21248c5,0xac42309822ac021,34]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6 : List (List Nat) := ((((n80_d6_0 ++ (n80_d6_1 ++ n80_d6_2)) ++ ((n80_d6_3 ++ n80_d6_4) ++ (n80_d6_5 ++ n80_d6_6))) ++ (((n80_d6_7 ++ n80_d6_8) ++ (n80_d6_9 ++ n80_d6_10)) ++ ((n80_d6_11 ++ n80_d6_12) ++ (n80_d6_13 ++ n80_d6_14)))) ++ (((n80_d6_15 ++ (n80_d6_16 ++ n80_d6_17)) ++ ((n80_d6_18 ++ n80_d6_19) ++ (n80_d6_20 ++ n80_d6_21))) ++ (((n80_d6_22 ++ n80_d6_23) ++ (n80_d6_24 ++ n80_d6_25)) ++ ((n80_d6_26 ++ n80_d6_27) ++ (n80_d6_28 ++ n80_d6_29)))))
theorem n80_l6 : LevelN true n80_T 6 n80_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n80_l6_0 (LevelN_append n80_l6_1 n80_l6_2)) (LevelN_append (LevelN_append n80_l6_3 n80_l6_4) (LevelN_append n80_l6_5 n80_l6_6))) (LevelN_append (LevelN_append (LevelN_append n80_l6_7 n80_l6_8) (LevelN_append n80_l6_9 n80_l6_10)) (LevelN_append (LevelN_append n80_l6_11 n80_l6_12) (LevelN_append n80_l6_13 n80_l6_14)))) (LevelN_append (LevelN_append (LevelN_append n80_l6_15 (LevelN_append n80_l6_16 n80_l6_17)) (LevelN_append (LevelN_append n80_l6_18 n80_l6_19) (LevelN_append n80_l6_20 n80_l6_21))) (LevelN_append (LevelN_append (LevelN_append n80_l6_22 n80_l6_23) (LevelN_append n80_l6_24 n80_l6_25)) (LevelN_append (LevelN_append n80_l6_26 n80_l6_27) (LevelN_append n80_l6_28 n80_l6_29)))))
def n80_x6 := toC16 n80_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len6 : 353 = n80_d6.length := by decide +kernel
def n80_d7_0 : List (List Nat) := [[w110,w126,w143,w182,w188,w226,w234],[w85,w106,w143,w188,w226,w234],[w70,w85,w143,w188,w226,w234],[w85,w110,w134,w143,w188,w226,w234],[w85,w110,w143,w188,w219,w226,w234],[w23,w85,w110,w143,w188,w226,w234],[w41,w85,w110,w143,w188,w226,w234],[w85,w110,w139,w143,w188,w226,w234],[w85,w110,w143,w188,w226,w231,w234],[w13,w85,w110,w143,w188,w226,w234],[w45,w85,w110,w143,w188,w226,w234],[w85,w110,w141,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_0 : LevelN true n80_T 7 n80_d7_0 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 512 7 [0x903a1c0e8704817,0x5c001b1205c0017,0x883c220b8902e00,0x683e19100984a1e,0x844a25118944c21,0x944a1f1007c3e21,0x2c160b0582c4a25,0x2c160b1382c160b,0x2c160b0582c160b,0x2c500b0582c160b,0x70381c0e070160b,0x70381c0e070381c,0xac382a148383a1d,0x7439fce0e0a4562a,0x748522d160b05bd1,0x750582d14f4c542a,0xa8542a14f545a2c,0xa8542a150a4522a,0x743a1d070741c29,0x743a1d0e8743a1d,0x1145646159188a0b,0x381c0e0711c1c0e,0x381c0e070381c0e,0x7581c0e071201c0e,0xb4582c16f67b1d7,0xb493db2512bb449,0x128944a248b4582c,0x3c924a25124924a,0x3c01dc2783c004e,0x1481e0f0f03c1e00,0x14ca61d0e074380f,0x15822552a153adce,0xac9bdd160b09e12,0x13cac552a9589a2b,0x150ae4fef95c9fde,0x4000100f1742054,0x1583a1c081782000,0x154ac5f2ff5f9e1d,0x44ac562b048ac56,0x15bc25f2ff80aa56,0x158564d26958ac2c,0x788225500134562b,0x743a55000002211,0xb0aa102b03caa1c,0x449a2b15937c655,0x763a011318443c62,0x13caa562b154c864,0x241200190c84f,0x70ac1d0e874ac56,0x158ac0f2b040ac1c,0x137cde52b15bc82c,0x1349a56158ac5656,0x1b824120f048da12,0x1c0e1d9e89bcde12,0x158ade72a958ac56,0x1c3d5e93895bd071,0x7ac9e13001dc2670,0x1e0261e098002600,0xb45a1d0e0743813,0x1549e4f0a8b0f279,0x58adeef693cabec,0x15bce4f268ac564d,0x7c3de4f27958582c,0x5100143c9e4f279,0x50001400050281e,0x70582c412082881,0x74ac1d2b0743856,0x58ac56161590683,0x154ac56f8958ac56,0x1349a562b0550683,0xb0004d158acac2b,0xb000000a857e415,0x70382c0e8743a2c,0x15be6552a8b0262c,0x2142a4d158ac9a14,0x21c2a860a8543c15,0x1585888440b05887,0x223e82c2793c5856,0x2c16002211088,0x15828560e0743a56,0x1589a132b7d4ac55,0x589a4d2b0ac562b,0xb45a16450583c89,0x158ac562b779168b,0x4028b45958ac2c,0x4020126804028c,0x402010f0040201,0x40201008040201,0x1349a4d269340201,0xcc64332b0cc644d,0xcc6433e90c86632,0x1349a4d011349bda,0x1349a4d269349a4d,0x13fd0562795bbe4f,0x7e7f1f7fb1589e56]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_1 : List (List Nat) := [[w4,w85,w110,w143,w188,w226],[w85,w110,w143,w182,w188,w226,w234],[w85,w110,w143,w188,w226,w233,w234],[w14,w85,w110,w143,w188,w226,w234],[w29,w85,w110,w143,w188,w226,w234],[w54,w110,w134,w143,w188,w226,w234],[w54,w110,w143,w188,w219,w226,w234],[w23,w54,w110,w143,w188,w226,w234],[w41,w54,w110,w143,w188,w226,w234],[w54,w110,w139,w143,w188,w226,w234],[w54,w110,w143,w188,w226,w231,w234],[w13,w54,w110,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_1 : LevelN true n80_T 7 n80_d7_1 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x8020082b00802,0x1344d0ac2b0ac2b,0xac2b0ac2b0ac01,0x234020082b0ac2b,0x8020081e00802,0x8020080200802,0xe4560e43700802,0x74c370e4370e437,0x1584f76c390dc39,0x1584f1584f1584f,0x90177f5fc7edfa,0x7fdfe05c0005c8e,0x5c2605c0005c00,0xb42d0741c0741c,0x1584f1584f24090,0x68550642c7e9f6,0x8042b0ac2b8004d,0x1542c0b0551344d,0x24c182409024090,0x6000060180607b,0x808550600006000,0xb03e1d47506095,0x70550702c0b1d4,0x2581d1541d1541d,0x13c2c7bde915496,0x154561545680c55,0x1542c155fb7de04,0x64962585506855,0x1542b1344d15455,0x64190004d0ac2b,0x741d0742c0b000,0x158560b01c0702c,0x13418154170b04f,0x1f89d0644d0ac2b,0x1d8192781906419,0x780601802c0b076,0x154550b1fc7e1ea,0x60180601802c,0x741d154000681a,0x1544f158561541c,0xac2b1341715418,0x2841a2809f0684d,0xb4447542d1101a,0x7f5f97d1f0288a2,0x288a20b05515455,0x814a51381b03c0f,0x784e1381b1381b,0x1384e1384e1381e,0x2941d0704e13852,0x14c1d070a50701d,0x2946d2a06229c53,0x290a428e062a4a9,0x294a829ca72a0a3,0x2a8a5820aa29607,0x1741e040102b8ae,0x1741b1741b1745d,0x2a01c1745d1785d,0x74a8074a80741c,0x2a06d2a0a829ca8,0x824a72a0622a0a8,0x2a0a92a20a2c0b0,0x290a8290a328ca8,0x82c6229c1b28ca4,0x74a706c1b18862,0x174a8138a70701d,0x290a3830a72a4a7,0x1881e0441128ca4,0x1886218c6218862,0x294a529ca82a0a7,0x6c6d1b41b2c4b1,0x174a80701d074a8,0x834a92a0a8138a8,0x2a0a383e0e2a0a8,0x28ca32a0a4290a4,0x1b41e0786d04812,0x1b46e1b46d1b46d,0x2a0a82a06f1bc6d,0x844b52a0a8840a7,0x2dcb784e122d4a8,0x850a51dc1b04c13,0x1dc1e1dc1b1dc1b,0x1e0771dc771dc77,0x741c0741c1dc77,0x854a7294a5214a9,0x224a885e16294a7,0x840a528ca4290a3,0x294a52a0a92a4a8,0x2e0b82e0b886618,0x2001e0788005014,0x6c8006c8020080,0x208802008120080,0x2a01d2a01d07082,0x2a0a8224a82a0a9,0x2e4a72a0a8868a8,0x28ca32a0a8214b9,0x6ca3290a42a0a4,0x6c852161b214a9,0x741d074a92a41b,0x2a4772a41c070a9,0x28c802a21c29ca7,0x21415054a3290a4,0x21485214850781e,0x214852188521485,0x2a4a82a0a921c87,0x2ecbb874a9294a5,0x2ecbb]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_2 : List (List Nat) := [[w45,w54,w110,w143,w188,w226,w234],[w54,w110,w141,w143,w188,w226],[w4,w54,w110,w143,w188,w226],[w54,w110,w143,w182,w188,w226,w234],[w54,w110,w143,w188,w226,w233,w234],[w14,w54,w110,w143,w188,w226,w234],[w29,w54,w110,w143,w188,w226,w234],[w79,w110,w126,w143,w188,w226,w234],[w82,w110,w126,w143,w188,w226,w234],[w90,w110,w126,w143,w182,w188,w226,w234],[w90,w110,w126,w143,w188,w226,w233,w234],[w14,w90,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_2 : LevelN true n80_T 7 n80_d7_2 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x2a0a806c892241b,0x701c2a01d0741d,0x878a829ca8200a8,0x290a42a0a31dca8,0x581628ca32a0a4,0x22889224892241e,0x2a0a82a20722489,0x2f0bc2a0a82a4a8,0x2308c2300100401,0x2308c2308c230a3,0x2308c2308c0788c,0x2308c2308c2308c,0x28ca328c8c2308c,0xc8332a0330c8a3,0xc8330c8330c833,0x28ca3234a328c33,0x28ca328ca328ca3,0x294a8820a528ca3,0x2a0a52a0a5844a8,0x2348d88a218821f,0x2348d23623234a4,0x290a4290a42908d,0x290a4230a328ca4,0x290a4290a4290a4,0x2348d2340200802,0x2348d2348d2341e,0x2348d2348d2348d,0x2a0390dc8d2348d,0xdc390dc390dc39,0x294a8294390dc39,0x890a8294a8294a8,0x2381705e2789a25,0x6e298a02406c24,0x90240902406c24,0x70240902609024,0x722b0701d8a81d,0x87ca8294a82941d,0x28c9f29c9d2a624,0x28e2d290a42922c,0x318a72a4a929ca3,0x1ec18060c6318c6,0x6c9306c9324c93,0x24e2e29c9306c93,0xf8751d49324c95,0x29c1d070a7070a9,0x8621229c1d29c1d,0x29ca88bca7294a9,0x29e258823029ca8,0x320a727ca729ca9,0x28ca329ca7274c8,0x6ca3290a429ca4,0x741d2a41b2749d,0x2a4a52a0a82a41c,0x290a428c9329c24,0x2749d1f819064a3,0x2749e2749d2749d,0x88613824761d89d,0x2bca929ca72a626,0x27c9f06caf2bcaf,0x29c1c0741d29c1b,0x29c9329ca52a0a8,0x68a3290a428c24,0x27c9f27c9f2801a,0x864441109f27ca1,0x29ca729e2788a1d,0x2808078c9324a9,0x740006c1b0001e,0x32c1c0701d04810,0x330cb08020080cb,0x702108c2308631,0x33c1c0706f1bc1c,0x88d1344d0340cf,0x344cb8c82208822,0x1e0380c078d1,0x58140740006c1b,0x70cb07c1f32c1d,0x702108c230841c,0x3481c0704711c1c,0x88d23484711cd2,0x34a333302208822,0x723407017090d2,0x3281c074cc080cb,0x7c1824cd335003,0x7c1f070200fa32,0x88ca00c1d07235,0x8236080d434c1e,0x80cb07c192741c,0x233]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_3 : List (List Nat) := [[w29,w90,w110,w126,w143,w188,w226,w234],[w106,w126,w143,w172,w188,w226,w234],[w110,w126,w134,w172,w188,w226,w234],[w13,w110,w126,w172,w188,w226,w234],[w110,w126,w143,w163,w188,w226,w234],[w110,w126,w143,w167,w188,w226,w234],[w110,w126,w143,w172,w182,w188,w226,w234],[w110,w126,w143,w172,w188,w226,w233,w234],[w14,w110,w126,w143,w172,w188,w226,w234],[w29,w110,w126,w143,w172,w188,w226,w234],[w110,w126,w143,w155,w188,w226,w234],[w110,w126,w143,w159,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_3 : LevelN true n80_T 7 n80_d7_3 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x689f0701f8dc1f,0x9c1c09c2708044,0x741c0701d07022,0x2c2709c1c0701d,0x358d60740b02c1d,0x3602709e3807427,0x801d0763909c27,0x8ee3a0a01d0a01d,0x14c53358d6358d6,0x14e3814c5314c53,0x3c0f14c0f08822,0x7853088dc37053,0x8f01f14cd83606f,0x37453374dd14c53,0x21cd821c87370dc,0x36087360d83601c,0x21c8721c8207a3d,0x3788721c8736087,0x3608721c87360de,0x74de378de37a3e,0x741d0241d01c1d,0x1e0781d8e41d,0x3cdf37c1b0001b,0x781e0781e0441e,0x802032c1d0741e,0x32c2108c23084cc,0x2c1d074df37e3f,0x781d0741d0341d,0x3801b0001b0001e,0x781e04ce1384e0,0x7a3c078d80541e,0x781e078d80781e,0x3301f07c1f330cb,0x8c210741d900cb,0x384e13324108423,0x10d509017384e1,0x7642074cb0881e,0x368db0982507ccb,0x10930601d0723a,0x1d41e088d81ecd5,0x7c1d90c2090475,0x74db3689538c1d,0x741d0801e3601c,0x1d8761f89d06644,0x741f0881e278e4,0x8f89f06a3b9141d,0x284e5080cc07e3f,0x201c14c530701c,0x9181c0701c0281c,0x6ccb06c000781e,0x39ce706c0007000,0x74110740f3a0e8,0x781e0781e0781e,0x8c2133020080cb,0x3a0e832e4708423,0x381c0301c0701c,0x6c000781e0701c,0x6c000700006ccc,0x74133a8ea3a4e9,0x781e0781e07415,0x781e32c1f07ccb,0x332480842308c21,0x3a8ea3a8ea]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_4 : List (List Nat) := [[w35,w70,w126,w143,w188,w226,w234],[w35,w110,w126,w143,w182,w188,w226,w234],[w35,w110,w126,w143,w188,w226,w233,w234],[w14,w35,w110,w126,w143,w188,w226,w234],[w29,w35,w110,w126,w143,w188,w226,w234],[w110,w115,w126,w143,w188,w226,w234],[w110,w119,w126,w143,w188,w226,w234],[w41,w62,w110,w126,w188,w226,w234],[w62,w110,w126,w188,w226,w231,w234],[w62,w110,w126,w143,w182,w188,w226,w234],[w62,w110,w126,w143,w188,w226,w233,w234],[w14,w62,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_4 : LevelN true n80_T 7 n80_d7_4 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x11c0e0384707447,0x824611c1d0740e,0x11c481204811c47,0x9c1d11c1d0741d,0x11c473b4ed11c47,0x9241e090173b4ed,0x14e60942632c1e,0x91c1f24c183acec,0x9281e07c1e92020,0x141d0703e38c95,0x78ec3ac1e088e6,0x641c0741e0824b,0x78e4278cb07c9d,0x809f0681e07e4c,0x7407110e5284cc,0x741d0741d07409,0x401c0001b06c00,0x80cb0741d07012,0x842308c2133020,0x88223c0f03bcef,0x3c0f032e4d08822,0x741d0740d0740b,0x3c4f10741d09c1d,0x3c81c0001b06c00,0x32c1c0702205814,0x841d074cb07c1f,0x842208c2308ccc,0x88f13c42709c21,0x88f2088f208a4e,0x3c4f13c4cc93c22,0x786f1bc6f078f1,0x781e940f207853,0x1bc121bc6f0781e,0x9386f1bc1f0486f,0x3dcf71bc6f3ccf3,0x3dcf794a513dcf7,0x3c8822088220882,0x208822088207882,0x7a533e0f83e0f8,0x781e078873e0f8,0x32c1d9501d05c24,0x881e018ee0701d,0x9341f060933d4f6,0x9541d07c1d93c20,0x3ca513b8060741c,0x9581d3d8f507822,0x649d078f207420,0x25232c1f]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_5 : List (List Nat) := [[w29,w62,w110,w126,w143,w188,w226,w234],[w73,w110,w126,w143,w188,w226,w234],[w70,w100,w126,w143,w188,w226,w234],[w100,w110,w143,w181,w188,w226,w234],[w100,w110,w126,w139,w143,w188,w226,w234],[w100,w110,w126,w143,w188,w226,w231,w234],[w13,w100,w110,w126,w143,w188,w226,w234],[w45,w100,w110,w126,w143,w188,w226,w234],[w100,w110,w126,w141,w143,w188,w226],[w4,w100,w110,w126,w143,w188,w226],[w110,w143,w181,w188,w211,w226,w234],[w39,w110,w143,w188,w211,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_5 : LevelN true n80_T 7 n80_d7_5 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x881e0741f95c1d,0x7cce330200689f,0x6c1b0001f0380c,0x74220781e08800,0x841c0701d06818,0x701c0702108c23,0x330fa3e81c9601c,0x3e8cb32e5b96a59,0x7c1d0741c074fa,0x11c0e0381c0741d,0x120200801d07447,0x974fd3f41c97048,0x3bcff3f8fd3f65e,0x6c1b3e4ef0781e,0x4090207101400f9,0x71034110440e58,0x71003f8fe400f9,0x3e4ef3bc0701e5c,0x7105414fc3e4f9,0x3e4cc080220725f,0x7022078cb07c07,0x32c1d072600781e,0x8261080fc3ec1f,0x78073e41c0741c,0x7a6207a5908022,0x507418fb3f01c,0x3ecfb084012308c,0xcc220781e0c821,0xca5a425090c908,0xc833419060cc32,0x3ecef3bcfb3ee5d,0x8d0a428fb3ecfc,0x3ecfc3f0fc08cfc,0x2348d0090c42cfb,0xe4220781e0dc02,0xde5b4390e0dd0d,0xdc3942d0b0e437,0x400ef43cef43e5e,0x3f9004411098d10,0x45d174010140100,0x79004011402008,0x401104411045114,0x6d1006d1006e64,0x400ff4491044110,0x4026645d17994fe,0x40d044110340102,0x20004400846008,0x99d180200002000,0x460080211244808,0x469180291846119,0x4501e461184511a,0x46a684651802514,0x47d18479189a51a,0x11f48120]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_6 : List (List Nat) := [[w110,w126,w139,w143,w188,w211,w226,w234],[w110,w126,w143,w188,w211,w226,w231,w234],[w13,w110,w126,w143,w188,w211,w226,w234],[w45,w110,w126,w143,w188,w211,w226,w234],[w110,w126,w141,w143,w188,w211,w226],[w4,w110,w126,w143,w188,w211,w226],[w14,w110,w126,w143,w211,w226,w234],[w110,w126,w143,w188,w205,w226,w234],[w110,w126,w146,w188,w226,w234],[w110,w126,w137,w188,w226,w234],[w110,w126,w143,w188,w198,w226,w234],[w18,w110,w143,w181,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_6 : LevelN true n80_T 7 n80_d7_6 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x9a81f1dc1302110,0x78229ac1d07422,0x781d9b08005121,0x4401c075124441d,0x566d0741d08008,0x9b81f0701d48c85,0x445129bc1d0741e,0xcc330782222416,0xcc334183344511,0x45114445110cd08,0x230010cc0149124,0x449112303323001,0x444214442144511,0xcc220cc2241906,0xcd070783307833,0xcd090ce719c106,0x448234451144912,0x42c390e43944823,0x451260e50d0e439,0xe4024992645126,0x234392340223402,0xe50c078390e422,0xe50e0e6739c90b,0x1d928020081d876,0x1d876449121d41f,0x9a26546d1b1d876,0x1f87646d1b1d876,0x2789e1d9289ca70,0x741f0741d46d1b,0x741d0740d0740b,0x6c009a6664711c,0x78224711c06c00,0x7c179ce7107822,0x7c1f4a01907c1f,0x751c4701f4a01f,0x8c2308ccc0841d,0x4a51c47021084cc,0x79290712a4a81c,0x7c6f07c6f0786f,0x4ac6f0706f0706f,0x4a52a4a52b4b12c,0x4a52a4a52a4a52a,0x4b12a4a52a4a52a,0x786f0792a4b129,0x4ac1e0781e0781e,0x7d2b0792c4b01e,0x4b12c4ac1f07c1f,0x4b12c4ad2b4b12c,0x712e4b81c4b52b,0x7c53070530712d,0x70530705307c53,0x4c1304c1304bc53,0x712d0892e4b52f,0x4b52e4b52e4b52e,0x4c12e4b52e4b52e,0x14c1f07d2e4c12d,0x4bc22088220881f,0x7d2f089304c022,0x4c1304bc1f07c1f,0x4c1304bd2f4c130,0x701f07c1c0712f,0x4c41c0700e0700c,0x3301b0001c9d131,0x4c81b0001c0001b,0x881e089314c532,0x5e779d8cc9d41e,0x4c41f07c1d0641d,0x8c230841f07d31,0x4ccf93f9314c421,0x6c1b3fd330781e,0x3f9023f910400ff,0x71034110440e74,0x400fe3fcff070ff,0x24094d1343f900,0x430ff3fcff4cd33,0x4d134]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_7 : List (List Nat) := [[w18,w110,w126,w139,w143,w188,w226,w234],[w18,w110,w126,w143,w188,w226,w231,w234],[w13,w18,w110,w126,w143,w188,w226,w234],[w18,w45,w110,w126,w143,w188,w226,w234],[w18,w110,w126,w141,w143,w188,w226],[w4,w18,w110,w126,w143,w188,w226],[w110,w126,w143,w188,w229,w234],[w110,w113,w126,w143,w188,w226,w234],[w110,w113,w126,w143,w188,w234],[w66,w106,w126,w143,w188,w226,w234],[w66,w110,w143,w181,w188,w226,w234],[w39,w66,w110,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_7 : LevelN true n80_T 7 n80_d7_7 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x881e0881f9e01f,0x9e41f024ff4d478,0x781f9d4200881e,0x7e7b4dc819e81e,0x7c209f01f43107,0x881e024ff0701d,0x781f9f41e4e086,0x4e48a330200881e,0x3ed0641d0c0701d,0x418210048c23001,0x842141d079f907,0x4181e0781e41906,0x425064443308822,0x41d070c8329d906,0x41d07418330cd06,0x41d07431074cd33,0x9fd0b4302341906,0x4310c4302343023,0x234023f10b41d07,0x781e42d0b0088d,0x448390882242c1e,0xdc379dd0b4390b,0x4cd3b42c390e50b,0x4f53d0753c4cd3b,0x741d0741d4f01d,0x801d0741d0741d,0x4fd3e0741d0741d,0x4f2804f53c4f93f,0x4f53c4f53c4f681,0x4f53c4f53c4f53c,0x504cb4f53f4f13f,0x80200802032d41,0x4fa834fd3fa093e,0x4fd3e5042050420,0x4fd3e4f93f4fd3f,0x740d0740b4f93f,0x741d0741d0741d,0x78220001b06c00,0x681850c1c0881e,0x841d0741c070cc,0x51e85a102108c23,0x331455154851d48,0x32e89a20cca1e86,0x5314332e8a50d4c,0x525455154951545,0x75470741d0741d,0x741d51c1d52148,0x741d0741d0741d,0x521475254551549,0xa30cca2ccc51d48,0xa34cb5328a53044,0x521475254551549,0x521475228f51e8e,0x51d455214752147,0x32d4c530cb52145,0x5269151545a4149,0x525455154551549,0x2c1d0740b0701d,0x741c0741d09c0b,0xa0280741d08020,0x7c1f07c1c0701c,0xa481c0701d0741c,0x53294a4d4e5381c,0x5394e5394c50d43,0x4001e401104014e,0x6c1b06d01404cf,0x400f94029540500,0xa11004028040900,0x401034110440e8e,0xa48fe4010040101,0x404cf33c0a02900,0xa590d4050140501,0x4600a0014f53e97,0x280a0000a00298,0x4040aa65180280a,0x4600a0290d4340a,0x460cf4601e46008,0x462814791846007,0x4812047e8fa1518,0x7119461184611f,0x5529ba68cf33d18,0x154]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_8 : List (List Nat) := [[w66,w110,w126,w139,w143,w188,w226,w234],[w66,w110,w126,w143,w188,w226,w231,w234],[w13,w66,w110,w126,w143,w188,w226,w234],[w45,w66,w110,w126,w143,w188,w226,w234],[w66,w110,w126,w141,w143,w188,w226],[w4,w66,w110,w126,w143,w188,w226],[w66,w110,w126,w143,w226,w233,w234],[w14,w66,w110,w126,w143,w226,w234],[w110,w126,w170,w188,w226,w234],[w63,w110,w126,w188,w226,w234],[w110,w126,w143,w210,w226,w234],[w68,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_8 : LevelN true n80_T 7 n80_d7_8 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x881da701d04c77,0x32c1f0290133020,0x7686080142029d,0x4201d0729e0741e,0x741d0829f0750d,0x80152140a4041c,0x741ea801d50e87,0x58894210d32c1f,0xcc014443333020,0x4010cc8c2308c,0x78330850842021,0xcc333ec3308833,0xa42880cc33a0909,0x418330cc330cc33,0x33ccf421080ce93,0x421084350855555,0x43423a8aa14290a,0x421084350d43423,0x2348d0e40244839,0xe439008020e48d,0x88220e4390781e,0xa0d0e0e4393f039,0xe439a46890e439,0xe69442c390e439,0x5595633d5633d56,0x1d4751d475a92a3,0x50c751d4751d47b,0x1d4952541f1d68a,0x1d4751d5431d475,0xa6a961d4750701f,0x5495207c0a07c0a,0xa8ea107c1f50e9d,0x4341f4341f07c76,0x1d8761d81c1d943,0x7c0a0287650c76,0x1d8761d90d43475,0x1d8761d8761f876,0x50c761d89e27943,0xa895354e9ba5c76,0x5641c5615354ea4,0x78820795807159,0x70820708207082,0x56d5b5688236082,0x56159561595615a,0x561595615956159,0x56d5856d5956159,0x781e0781e07959,0x56c1e568820781e,0x360d83315a0795b,0x56d5b56d5b568cc,0x3c95a56d5b5695a,0x5701c0708708887,0x881c5715d0895d,0x3c8f221c2208822,0x895f57c2257822,0x715d5741c5715e,0x7087070870715c,0x57d5f578873c887,0x5715d5715e57d5f,0x5715d5715d5715d,0x3315d57d5c57d5d,0x57aa6330f2a94f2,0x5795e57d5f57d5f,0x4755e57d5f57d5f,0x711d071154541c,0x1d41f07c7507075,0x4a0750701f1d41f,0x49d2749d2749475,0x711da9d1547525,0x4551d4541f47515,0x47515475154741f,0x7d1549d1d49d15,0x4a1283301f07c1f,0xaa52749ea8494cc,0x4947507c1f07d25,0x4952508d2708d27,0x28080812549d27,0x880006c1b00020,0x741c070220781e,0x741d32c190614c,0x701c0842308c21,0x72aa1d81c1d81c,0x52d4b5114651146,0xabaad32eacaaccb,0x53143abd43530cb,0x5294b52d4aac0cc,0x52d4b]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_9 : List (List Nat) := [[w68,w110,w126,w143,w226,w234],[w106,w110,w143,w181,w188,w226,w234],[w106,w110,w126,w134,w143,w188,w226,w234],[w106,w110,w126,w143,w188,w219,w226,w234],[w23,w106,w110,w126,w143,w188,w226,w234],[w41,w106,w110,w126,w143,w188,w226,w234],[w106,w110,w126,w141,w143,w188,w226],[w4,w106,w110,w126,w143,w188,w226],[w106,w110,w126,w143,w188,w233,w234],[w29,w106,w110,w126,w143,w188,w234],[w110,w143,w181,w188,w226,w230,w234],[w39,w110,w143,w188,w226,w230,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_9 : LevelN true n80_T 7 n80_d7_9 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x51146070761d943,0xac8cbac4cb51944,0xa34cc50eaf50c76,0x5282352c2352d4a,0x5181c5114407146,0x1d81c1d81c1d81c,0x5294b52d4a1d943,0x5101c51ab351146,0x511465114651146,0x50ccc5114b5194b,0x52d4bad14a33143,0x52d4b52d4a52ab5,0x7827591025294b,0x55c1b06d5709c1e,0x70fea9cfe0701c,0x4110359500aceaa,0x55c1c09c2740d04,0x402920715755c1c,0x2d665990040902,0x55d5755c2709c0b,0x5996659ab7ad828,0x7822072b807166,0x738dd148cb07c22,0x800b55e380701d,0xaac1f0881eae4cc,0x59c5eae81e0781c,0xa1635301d071cf,0x701d0701faec1f,0xab01f0881e02d57,0x7abc079d05a063,0xa0cc0801d09c1c,0x1b8cb07c2207963,0x426beaf427744f3,0x84012308c00569,0x856358ebf58c32,0x781e078320c821,0x418320c82208832,0xceb4ab43241aa8,0xc432748310c96a,0xa4c3209c2758d63,0x58d630cd0942433,0x58d630a16309c27,0xb06c0af6b958d63,0xa023b08370a023,0xa0280a0280a023,0x234025ad0e58d63,0x781e0dc370088d,0xdc37088220dc1e,0xad6ae0dd0baa50b,0xddd30e03712039,0xe6940dc2709c38,0xe0270e0394390e,0xf941082c4b0c27,0x5314ca94d90f83e,0xf94c0faaf5303e,0xf03e7503c0f83e,0x530751d54c0fa3a,0xfc1d5301d0754c,0xfd4c5303ead83f,0xb014c532be5303f,0x5303f0fd4c532c3,0x741d5302853028,0x5301d0754c5301d,0x504200a0285314c,0x532a63384411044,0x11044ac14c1114c,0x8ec42111d510844,0xadc4310d4c53044,0x10ec4b044310c44,0x401024016c40043,0x5bc0c0310059500,0x5b16f5bc1e40100,0x5b01bb15005b16c,0x5b16c5b01b5b01b,0x5c0fe40100b196e,0x4110440d0059170,0xb1d180300c03103,0x3000030005b00c,0x5b80cb211803000,0x4611e4600c0316e,0x461185bd1803918,0x46118b256f5bc1e,0x47d18035745d119,0x11f48120]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_10 : List (List Nat) := [[w110,w126,w134,w143,w188,w226,w230,w234],[w110,w126,w143,w188,w219,w226,w230,w234],[w23,w110,w126,w143,w188,w226,w230,w234],[w41,w110,w126,w143,w188,w226,w230,w234],[w110,w126,w141,w143,w188,w226,w230],[w4,w110,w126,w143,w188,w226,w230],[w110,w126,w143,w186,w188,w226,w234],[w110,w126,w143,w185,w188,w226,w234],[w11,w110,w143,w181,w188,w226,w234],[w11,w110,w126,w134,w143,w188,w226,w234],[w11,w110,w126,w143,w188,w219,w226,w234],[w11,w23,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_10 : LevelN true n80_T 7 n80_d7_10 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x74221380f0316c,0x32ecb07822b281d,0x741db305d0401f,0x800c5b16e5b41e,0x46ce0741d07ecd,0x801c0741fb3c62,0x5bad10741d07ad0,0xb481e0886d0496d,0xcc33424330cc33,0x5bd6f5b56d0cd6a,0x23001230010cc01,0x5b56d5b96d23033,0xb4acb5b4215b421,0xced3078330cc22,0x5b96e0cd6941833,0x5b8235b8235b56d,0xe439438390e439,0x5bd755bd750e448,0x23402234020e402,0xe4220e42223439,0xe6d40783907839,0x741d0e56b42c39,0x741d0740907407,0x6c00b26c607420,0x78225cd7306c00,0xb52d3b3ccb07822,0x6820080170741d,0x80200842308c21,0x201c0701c5cd73,0x80200701c0281c,0x6ccb06c00072d5,0x5d97606c0007000,0x7822078225dd77,0x801708020b5ed6,0x841a5041d0741d,0x80205042108c23,0x409775dd775dd41,0x591780781e5e157,0x3f8fe4096406c1b,0x4110440d6c402d5,0x401004096407103,0x591785e00d03502,0x5e6d84096b59164,0x82d9081795e579,0x800d5902207822,0xb701e07820b6eda,0x82dd07d6b5a541,0xd5901f]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_11 : List (List Nat) := [[w11,w41,w110,w126,w143,w188,w226,w234],[w11,w110,w126,w141,w143,w188,w226],[w4,w11,w110,w126,w143,w188,w226],[w11,w29,w110,w126,w143,w188,w234],[w102,w110,w126,w143,w188,w226,w234],[w70,w110,w143,w181,w188,w226,w234],[w39,w70,w110,w143,w188,w226,w234],[w70,w110,w126,w134,w143,w188,w226,w234],[w70,w110,w126,w143,w188,w219,w226,w234],[w23,w70,w110,w126,w143,w188,w226,w234],[w41,w70,w110,w126,w143,w188,w226,w234],[w70,w110,w126,w141,w143,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_11 : LevelN true n80_T 7 n80_d7_11 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x881e07820b781e,0x5a56bb7c200701d,0x2300158d095eae0,0x85695a4210048c,0x419090881e07909,0xc8325b433b5906,0x5a569424330cd09,0x5a5695ad695e178,0xb8509b82db5a569,0x5ad6b5ac235ac23,0x234020a10e5a569,0x881e0790e0088d,0x5b839b5d0b42d0e,0x438390e50e0dc37,0xb890e5e17c5e17c,0x338205302050420,0x505410741d50541,0x112d8110445ad6b,0x5f57db8ae15f57d,0x6c000241d07407,0x881e078220001b,0x70190601c0741d,0x741d0842308c21,0x5f97eb92e30741d,0x330cbb9ee632ee5,0x79005b1005f97e,0x6c1b5956511d00,0x3f900ba1654001b,0x4110355d00b8d00,0x5950011d0040d04,0x4010097165596e9,0x397f5fd0240100,0x595655944711c0e,0x17f5fc4859565,0xe002ea4600e,0x4600e0380e0380e,0x38481200e5940e,0x4601e4600c4600e,0x462e44611946047,0x4611f4812047c0b,0x461184611807047,0x6004711d806011e,0x76eb0740f13980,0x701d7585314c22,0x405dbb00e59453,0xbb41d0781db941f,0x74485a81d071d7,0x5941c0741d07eee,0x76011188cc0800e,0x74470741ebbc1d,0x486d5a84833020,0x1bdd932c1f1bc6f,0x230330056d0cef0,0x8401004332308c,0xcc1e0cc215a96a,0xcee60cd060cc22,0x12c337684b0cd63,0xce5d11c335a96a,0x5a96a424330cc33,0x5a96a1216a11c47,0xbc2ec]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_12 : List (List Nat) := [[w4,w70,w110,w126,w143,w188,w226],[w97,w110,w143,w188,w226,w234],[w110,w143,w181,w182,w188,w226,w234],[w110,w143,w181,w188,w226,w233,w234],[w14,w110,w143,w181,w188,w226,w234],[w29,w110,w143,w181,w188,w226,w234],[w96,w110,w143,w188,w226,w234],[w39,w110,w143,w182,w188,w226,w234],[w39,w110,w143,w188,w226,w233,w234],[w14,w39,w110,w143,w188,w226,w234],[w29,w39,w110,w143,w188,w226,w234],[w49,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_12 : LevelN true n80_T 7 n80_d7_12 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x120481202312023,0x5b8395a96a12048,0xe48d2348d0e402,0x88390783900802,0xa039b9c3942c39,0xe43a0e5db0e839,0xe4390e43997847,0x6c470e8470e90e,0xc000781e06c1b,0x701c0701c40000,0x459810701c0701c,0x4001e6042345823,0x4001c4001e0781e,0x701c4001c07263,0x45981ba50007100,0x781e6051645916,0x781e0781e0781e,0x6041e4591607981,0x45981bd2f3bcaf1,0x459816051645916,0x4001c092f160516,0x788e05c174001c,0x6c242388e0788e,0x6ef6bd42406c24,0x98240902409024,0x4110327cfe27502,0x3f902408fe40d04,0x24ef260d8360d83,0x3f81c40ab6a58fe,0xbe0fe400fe402f7,0x1ec7b1ec7b06018,0x787b078223f87b,0x24c931ec7b0787b,0x6c9306ef93f893,0x2549324c9306c93,0x3f89f3f8fe408fe,0x40cfe3f89d62589,0x40d04410fe41103,0x787e0710040102,0x2741b06c9d1f81e,0x4110324cfe09102,0xa5e65276f340d04,0x1f87e1f87e06419,0x3f9022789d2749d,0x6298a6298a408fe,0x78a007100400fe,0x27c1b06c9f2801e,0x41103090fe24cfe,0xb62b727ef440d04,0x280a0280a00681a,0x27c9f27c9f27c9f,0x408fe3f8fe2849f,0x78000000062d8b,0x711806cca06c1e,0x701c0701c0701c,0x8d5108d516301c,0x781e079180798c,0x4601c4601c07118,0x701cb1d1807299,0x545515455163118,0x781e0781e0798c,0x5441e6301e0781e,0xbf2fbbe98c07951,0x5455154551632fd,0x5d8c545516318c,0xbf8170002405efa,0x5c1700017002ff,0x4601c05c1709826,0x788e0788e4601c,0x69190651e2388e,0x4791947d204811f,0x6398e6398e4651e,0x601824c18bec18,0x60000600006000,0x609525418c0119,0x711e0fa9a46418,0x465184651807119,0x1ec7b1ec7b1ef01,0x1ec1e1ec1e08919,0x4651e4647b1ec1e,0x65906411906919,0x4652047d1f46519,0x64190011f48120,0x1f81c4611847800,0x464174787e0781e,0x651f4812047c18,0x2789e0649d066fc,0x1f87ea6e6806419,0x479194651e1f87e,0x68006459164591,0x7118461190001a,0x61192801e078a0,0x47d204811f05d19,0x681a27c1abf41a,0x1101a068a12841a,0x464a0280a028044,0x71926491e46519,0x6c1b0001c0741d,0x781f0581407c00,0x84220881e06818,0x332067742108c23,0x899364ca0282da,0x64ccb32c2208822,0x193]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_13 : List (List Nat) := [[w45,w110,w126,w134,w188,w226,w234],[w110,w126,w134,w141,w188,w226],[w14,w110,w126,w143,w219,w226,w234],[w110,w126,w143,w188,w213,w226,w234],[w110,w126,w143,w188,w191,w226,w234],[w110,w126,w143,w188,w227,w234],[w110,w126,w143,w147,w188,w226,w234],[w110,w126,w143,w147,w188,w234],[w41,w110,w126,w139,w188,w226,w234],[w41,w110,w126,w141,w188,w226],[w41,w110,w126,w143,w226,w233,w234],[w14,w41,w110,w126,w143,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_13 : LevelN true n80_T 7 n80_d7_13 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x881e03c0f14c53,0x78dd0881e0781f,0x8a07778dd3741e,0x801e0799465022,0x165df1619465020,0x88220885882059,0x428dd374dd37422,0xb6ecbae50a41906,0x885a088ab16aec,0x3745837459160ab,0x160591605916059,0x374dd3745916059,0x3cc1e078dd374dd,0x374dd0882208822,0x374dd374dd374dd,0x4190a4190a374dd,0x1ec1f1f9951f87e,0x1d876825e01785e,0x1f87e659961f87e,0x2787e1f9951f87e,0x785966589e2787e,0x781d0701d0720a,0x1b3301b0001e,0x7d9765c1b000cc,0x781e0541e04c1e,0x7c1f05c1e0781e,0x7c1f07d950641f,0x781e65d9707d95,0x65d970842308c21,0x741c0741c831e3,0x6c002388e332cd,0x7c1f6619806c00,0x88220582205022,0x78190781708822,0x7c1f6619807c1f,0x882308c2333021,0x790656619808421,0x781e1960d19866,0x48ccb9401e0781e,0x80200802032d23,0x6646719d9908020,0x1981e1941e19865,0x80651986519865,0x198650806619466,0x781e1986719467,0x781e0801e0781e,0x19c67079990781e,0x48c2048c206641e,0x6646719c6719d99,0x839e56646719d99,0xb40cc0741c0741c,0x6c000781e332df,0x1ac6a1ac6a06c00,0x7815078131b06c,0x781e0781e0781e,0x88cc068185e822,0x8c230841e07822,0x32f025e92132c21,0x6686c1b121c0d7a,0x1ade61a99a1b06c,0x781e0786a83c6b,0x32cccc17043301e,0x1b06c668cb48521,0x786a0786b1a99a,0x1a86b1a86b1a86b,0x1b06b1a86b1a86b,0x781e0786b1b06a,0x6681e0781e0781e,0x3399a0786c1b01e,0x66b0632d21c0921,0x1b06c6699a1b06c,0x78220799a1b06c,0x781e0802007822,0x1bc6f841e70781e,0x66d9b0881208812,0x782207c1f07c22,0x5e97a484f33cc1e,0x799b66d9b66d21,0x2b4ad1701e0781e,0x781e3cc1e3cc5c,0x781e0781e078dd,0x844741d1e81cc1e,0x428f33ccf33cc73,0xb82d2af50a41906,0x3cc733cc741cef0,0x1cc741cc741cc74,0x3ccf33cc741cc74,0x3ccf33ccf33ccf3,0xc210ac1d06428f3,0x1ec7b1ec751d506,0x7c7bc097a1ec7b,0x849e91ec952547b,0x7c1f5eabe9447b,0x7c1f1eda11eda1,0x1ec7b5e87b689a2,0x1ec7b1ec2207c7b,0x7c7e6747bc1d9d,0x5e86e1b81f1b81f,0x1f87e1f87e0887e,0x1b86e1ec1f1f97a,0x1f87e1f87e1d876,0x2789e1fb035e87e,0x68e521fa137a87e,0x5e9a46907e68c7e,0x6807ec21a01f87e,0x691a4]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_14 : List (List Nat) := [[w110,w126,w143,w218,w226,w234],[w43,w110,w126,w143,w188,w226,w234],[w43,w110,w126,w143,w226,w234],[w110,w126,w139,w143,w188,w233,w234],[w29,w110,w126,w139,w143,w188,w234],[w110,w126,w143,w187,w188,w226,w234],[w111,w126,w143,w188,w226,w234],[w108,w126,w143,w188,w226,w234],[w110,w126,w143,w184,w188,w226,w234],[w13,w29,w110,w126,w143,w188,w234],[w110,w126,w136,w143,w188,w226,w234],[w110,w126,w141,w143,w182,w188,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_14 : LevelN true n80_T 7 n80_d7_14 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x186151e87a7b061,0x7c1f0887b1ec22,0x33195654cc07c1f,0x1e8616947c1f1a5,0x1e8611e87b1847b,0x1e8611e8611e861,0x1e87c1847c1e861,0x7c7b07c7b07c1f,0x89a51ed951ec22,0x7c1f694221f07c,0x8c7c07da51ec1f,0x1f1a56942307c7c,0x701d0741c6947c,0x40200001b06c00,0x4841e0882208012,0x841e078cb06418,0x32e167b42108c23,0x1a47e1f8cb9e66a,0x887f1fc7d1a47d,0x32c220887e0887e,0x331215eb095e921,0x1fc7f4d87f1fd36,0x1f469c2ccbc28cb,0x887e1f97a1a47d,0xc18cc5eb095e87e,0x4d8231fc231fd36,0x1a6171f47d7b869,0x5e8cc0887e1f822,0x4d87f1fd363317a,0x1f47e1a47e1f469,0x1f4691f4691f469,0x1f8221f47f1a47f,0x1fc7f089361f97a,0x1fc7f1fd364d822,0xf83e861ef4d87f,0x364d948521a7521,0x69da7485211ec7b,0x484d94852148c20,0x1ec7b4852136709,0x79210781e48521,0x69da748521364d9,0x79211e1211e121,0x781e485210781e,0x7c0781e12148521,0x280ce3384411219,0x48523081a86a0a0,0x339214852133921,0x7a1a7c5a86a0ce,0x32c1d0701d07253,0x32c1b0001e07a7b,0x6a41b000cb0001b,0x441e03daa6a9a9,0x781e0801e0781e,0x802005c1e0781e,0x802108c230841a,0x2101d2e9aa6a820,0x741d074ba07484,0x741d0741d0741d,0x6b1ac6ac1d0741d,0x11cba11c842e9ab,0x2e8842e8842e884,0x6b0842e8842e884,0x8847088846b0ba,0x6ac470804708047,0x81ab089ac6b022,0x6b1ac6ac2008020,0x6b1ac6adab6b1ac,0x71ad6b41c489ab,0x70270702707122,0x801c0701c0701c,0x71af6b82009c20,0x9dad4881c6b9af,0x489ad489ad09d22,0x489ad489ad489ad,0x89ad6bd226bdad,0x80270802708827,0x89af6bc226b827,0x802008020081ae,0x6bdaf6bdaf6bb0c,0x6bdaf6bdaf6b9ae,0x70228f61c7cdae,0x8e2381d0701d,0x89b16c41b0001b,0x80220881208810,0x5c200802208820,0x69230781e07820,0x882308c2332c21,0x48c200812308421,0x48c206c5b16c5b1,0x830c1102008020,0x792348d2108020,0x7d0862192348c1e,0x6c8a0280ce8fa1d,0x7d5b26c8ce339b2,0x9b81d0701d0721e,0x781b0001b000cb,0x781e03db36cc1e,0x64180881e07811,0x782108c2308422,0x6cccc32c1e0781e,0xc8330ca1f7d9b3,0x48e2382509433,0x70e0048cc348c,0xc3c25084260948c,0x94250842508710,0x881e0882509425,0x418e44250a4281e,0x10642509418e5]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_15 : List (List Nat) := [[w110,w126,w141,w143,w188,w226,w233],[w14,w110,w126,w141,w143,w188,w226],[w29,w110,w126,w141,w143,w188,w226],[w4,w110,w126,w143,w182,w188,w226],[w4,w110,w126,w143,w188,w226,w233],[w4,w14,w110,w126,w143,w188,w226],[w4,w29,w110,w126,w143,w188,w226],[w110,w126,w143,w182,w188,w208,w226,w234],[w20,w110,w126,w143,w182,w188,w226,w234],[w110,w143,w182,w188,w212,w226,w234],[w22,w110,w143,w182,w188,w226,w234],[w110,w126,w143,w182,w188,w217,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_15 : LevelN true n80_T 7 n80_d7_15 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0x426c0a8506881f7,0xcd060cf1141832,0x1ec7b38ce3c4906,0x230012300141801,0x38ce3254e323106,0x38c2138c2138c21,0x4187b1ed06c4d06,0x89060890936707,0x4181e4181e4181e,0x391063950641909,0x4320cc3342506,0x390e4084012308c,0x424220781e42421,0x9c2217e0e341825,0x3907e1f8e4392a2,0x428e4390e43909e,0x41909c210a1f87e,0xc8330cd0642506,0x394210048c23001,0x781e41906084e5,0x38d06088224181e,0xb86c1889f909506,0x284e5280a0394e5,0x338ce41906394e5,0x98264250641906,0xc57140982309425,0x891fa0982309823,0x239b80e4370e437,0x2371623402239b8,0x782223402c5c02,0x7822c642207b18,0x4390b2850b2790e,0x38ce32549542d0e,0x254232542325495,0x895fbc690b25423,0x42c3743ac3a8d0b,0xc710b0e50b0e71b,0x42c021edbe1edbe,0x2350b2340223402,0x42c22438d91ec7b,0x790b0790b07822,0x42ca142d0b4390b,0x278232782342c9e,0x2789e390e42789e,0x234020dc390e50e,0x881e0790e0088d,0x899fc2550b0990e,0x1f9bf1f9bfa9272,0x4390b42d0e1f87e,0x284a12842328423,0xdc390e50b394e5,0x790b0088d23402,0x990b2550b0881e,0x281c0b8ac489dfd,0x42d0b338ce281c0,0xc741d32e2a4390b,0xc7c1c1d82405f1e,0x722b0742405f20,0xc8f225041cc84cb,0x932432f21c74cb,0x2382432f26c94cb,0x5c17275c3c5b0d,0x709c27049f71000,0x709c470dc3711c1,0x5dc270826091c2,0x6c2405c1723b27,0x32c1cc781c05c26,0xc5f0e32f29ca0cb,0x719c5069c8065c7,0x721c771dc8715c6,0xca325719c6719c6,0x1fb18078cb05c24,0x260972bca822]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7_16 : List (List Nat) := [[w25,w110,w126,w143,w182,w188,w226,w234],[w110,w126,w143,w182,w188,w226,w238],[w30,w110,w126,w143,w182,w188,w226],[w109,w126,w143,w188,w226,w234],[w71,w126,w143,w188,w226,w234],[w110,w126,w140,w188,w226,w234],[w46,w110,w126,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_16 : LevelN true n80_T 7 n80_d7_16 :=
  levelStep_fast (nl := 353) (nx := n80_x6) (hintWords 1024 6 [0xc98260941e05c24,0xcb123c64cb08b29,0xc8b1f32e2c80022,0x32cc5248c5248cb,0x72426cb4cbcb32a,0x8425094a17289e,0x9826729c9725ca,0xcb8250942509826,0x94250942309825,0xc8f2032e2d80425,0x88c4244c4244cb,0x730e472ccb08b2b,0x389cc72dcb730e5,0x70e2071846101c,0x7c1f07c1c0701c,0x80200801c07c1f,0x389b5619866d420,0x38984070e2bdd84,0x389843898438984,0x618e26198438984,0x801f07c1f07d84,0x61b116d42008020,0x7c1f07db5c6d86,0x61986619866d41f,0x31db5619866d5b5,0x741d31c9407494,0x741d0741d0741d,0x741d0741d0741d,0x31db6621886d81d,0x31c94c04c7be094,0x31c9431c9431c94,0x620c76209431c94,0x801f07c1f07c94,0x623126d82008020,0x7c1f07db6c7188,0x62188621886d81f,0x25db6621886d9b6,0x88978bc9826203,0x7c1f07c2208822,0x73420080200801f,0x889825dcd26499,0x25c9825c9808897,0x25c9825c9825c98,0x7c982649726498,0x802207c1f07c1f,0x264227342008020,0x7c1f07dcd08899,0x26499264997341f,0x79cd26499735cd,0x26c1e2681e0781e,0x781e0789a0789b,0x781e0781e0781e,0x6f49c0789c6f41e,0x8c09b26e042681e,0x801f07c1f07c9a,0x2709c6f42008020,0x2689b2689b269bd,0x2709b2689b2689b,0x7c1f07c9b2709a,0x2709c2709c6f41f,0x1bd2709c6f5bd]) n80_cfg n80_l6 n80_len6 rfl (by decide +kernel)
def n80_d7 : List (List Nat) := ((((n80_d7_0 ++ n80_d7_1) ++ (n80_d7_2 ++ n80_d7_3)) ++ ((n80_d7_4 ++ n80_d7_5) ++ (n80_d7_6 ++ n80_d7_7))) ++ (((n80_d7_8 ++ n80_d7_9) ++ (n80_d7_10 ++ n80_d7_11)) ++ ((n80_d7_12 ++ n80_d7_13) ++ (n80_d7_14 ++ (n80_d7_15 ++ n80_d7_16)))))
theorem n80_l7 : LevelN true n80_T 7 n80_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n80_l7_0 n80_l7_1) (LevelN_append n80_l7_2 n80_l7_3)) (LevelN_append (LevelN_append n80_l7_4 n80_l7_5) (LevelN_append n80_l7_6 n80_l7_7))) (LevelN_append (LevelN_append (LevelN_append n80_l7_8 n80_l7_9) (LevelN_append n80_l7_10 n80_l7_11)) (LevelN_append (LevelN_append n80_l7_12 n80_l7_13) (LevelN_append n80_l7_14 (LevelN_append n80_l7_15 n80_l7_16)))))
def n80_x7 := toC16 n80_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len7 : 199 = n80_d7.length := by decide +kernel
def n80_d8_0 : List (List Nat) := [[w85,w110,w143,w188,w226,w234],[w54,w110,w143,w188,w226,w234],[w90,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w172,w188,w226,w234],[w35,w110,w126,w143,w188,w226,w234],[w62,w110,w126,w143,w188,w226,w234],[w100,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w188,w211,w226,w234],[w18,w110,w126,w143,w188,w226,w234],[w66,w110,w126,w143,w188,w226,w234],[w106,w110,w126,w143,w188,w226,w234],[w110,w126,w143,w188,w226,w230,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l8_0 : LevelN true n80_T 8 n80_d8_0 :=
  levelStep_fast (nl := 199) (nx := n80_x7) (hintWords 1024 6 [0x78000001b00000,0,0,0x70000000008c00,0x701d0701d0701d,0x741c075cf0701d,0xac2b0ac2b135d0,0x755d474dd27444d,0xadd9135d875dd6,0x775dc76c4d7682b,0xac2b0ac2b135de,0x4d0ac2b1344d,0x6c1e06c1b00000,0x6c1b06c1b06c1b,0x6c1b06c1b06c1b,0x6c1b08c1b06c1b,0x741c0741c06c1b,0x741c0741c0741c,0x28ca4290a30741c,0x791e3789e1781df,0x290a479ca3799e5,0x7b1eb7a9e928de8,0x28ca4290a4290a3,0x781e28ca4290a3,0x6c1c3280000c1e,0x1c00c1b3281b,0x701c0741d07400,0x7b41c07c1c07c1c,0x801c0801c0701c,0x8cd4084d37b81c,0x7003084d308cd4,0x741d00c1c328ca,0x701d0741e0781e,0x701d0701d0701d,0x350d4350d434c1d,0x7803078ca00cd3,0xcca00cca00cca,0x350ca00cca00cca,0x881e088ca35003,0x34c1e0881e0881e,0x7bcd3088d435022,0x350d434df27c5f0,0x350d434cd3350d4,0x74d53541d010d3,0x741d0781d07404,0x741d0741d0741d,0x75f30741d0741d,0x36cdb3681d0741d,0x7804078d5010da,0x3540007400010d5,0x741b354000101b,0x10d5010d50101b,0x36cd5010d5010d5,0x741e074d536c04,0x781e0781e7d01e,0x79f50781e0781e,0x3681e36cdb078da,0x7c1d0741d7d81d,0x741d7dc1d0741d,0x74da0741d0801d,0x74db08cdb08421,0x7e5f8084da08c23,0x36cdb36cda7edfa,0x368db36cda368db,0x1e0141c0781e,0x6c1e3981b39800,0x741d074000141b,0x781e07c1e0781e,0x801e0781e7f01e,0x84eb7f41e0781e,0x8cec08c23078ec,0x700508421078eb,0x781e0141c398e6,0x701e0741d0741d,0x741c0701d0701d,0x3b0ec3adfe0741c,0x7805078e6014eb,0x14e6014e6014e6,0x3b0e6014e6014e6,0x781e078e63b005,0x3ac1e0781e0781e,0x7fceb078ec3b01e,0x3b0ec3ae0280600,0x3b0ec3aceb3b0ec,0x60741d074eb,0x6cee06c1b074ee,0x741d0000007406,0x741f0741d0741c,0x741d076030741d,0x3d6040741d07420,0x3d4233d8233d821,0x74ee3b81d01821,0x741d0741d07406,0x741d0741d0781d,0x3d8f50741d0741d,0x3b8063d4f63d8f6,0x3b8063b81e0181e,0x3b8063b8063b806,0x3b8f6018f63b806,0x8141e0881e08822,0x782208a0607822,0x3d4223d8f6088f5,0x3d8f582a0982207,0x3d8f53d4f63d8f6,0x1c1f07c1f3d4f6,0x1c1b3e41b3e400,0x701e0701c07000,0x741d074220701e,0x801c0801c0701c,0x8cfc084fb82c1c,0x7007084fb08cfc,0x741c01c1c3e4f9,0x7c1f0741d0741c,0x741c0701d0741f,0x3f0fc3ee0c0741c,0x7007834f901cfb,0x1cf901cf901cf9,0x3f0f901cf901cf9,0x7c1f32cf93f007,0x3ee118420f838cb,0x32cfb84cfc3f212,0x3f0fc3ec1f32c1f,0x3f0fc3ecfb3f0fc,0x75104401d020fb,0x741d0741d07408,0x741d0741d07c1d,0x741d0741d0741d,0x44912449124441d,0x854088511002111,0x20084400802110,0x440000740002110,0x741b440000201b,0x2110021100201b,0x7d104480844910,0x74220741f07c1f,0x8581e0741d0741d,0x44a1a4461986217,0x741f0751186d12,0x7e1c07c1f07c1f,0x445124491244911,0x801d0741d8741d,0x8d12085110741d,0x449110851108d12,0x241c07c1f44512,0x241b3fc1b3fc00,0x781f07c1f07c00,0x881f07c1e07e1e,0x7c1f0741d0761f,0x8801f07c1f0801f,0x8c2307d0c08507,0x842107d0708d0c,0x241c3fcff07009,0x7c1f0741c0741c,0x701f0741d0741d,0x4310c41c1d0701d,0x884ff025074310c,0x24ff024ff07009,0x24ff024ff024ff,0x7cff43009430ff,0x892238881f07c1f,0x89d0c4322641e25,0x41c1f07c1f07d07,0x41d074310c4310c,0x741d075074310c,0x6c1b075010000a,0x740a06d01,0x741d0781d0741d,0x741c0741d0881d,0x76280801d0741d,0x4222a8a41d0741d,0x420234342343421,0x75014041d02821,0x741d0741d0740a,0x7c1d0741d0741d,0x741d0741d8ac1d,0x4040a4210d43508,0x280a4062d02a2c,0x4040a4040a02901,0x290d4040a4040a,0x32c1f07ccb4050d,0x8c9088c6308be2e,0x7ccb422334350d,0x4350807e3532e34,0x435084210d4350d,0x2c20080204210d,0x2c1b55c1b55c00,0x781c0701c07000,0x881c0701e07236,0x7c1c0701c07237,0x8e41c0701f07238,0x85630741d0763a,0x8c2808c2307028,0x700b0842107163,0x2c1c55d5773c0b,0x701c7cc1d0700b,0x741c0741c0701d,0x80200801d0762b,0xa0280a1630741d,0x2e3b55c0b58c28,0x55c0b55c0b55c1c,0x55c0b55c0b55c0b,0x8f63c55c2802c28,0x33020080cc8fe3e,0x58e410a02890163,0x90ccc08242080cc,0x58c280a0280a163,0x58c280a0280a163,0x301d5b16c0740c,0x741d0741d0741d,0x74200741d0741d,0x741d0741d0741d,0x5b00c5b56e5b96d,0x5b00c5b24503244,0x5b00c5b00c5b00c,0x6d6c0001d0000c,0x6c1d06d6c0000c,0x5b16e0316e5b00c,0x80209264891e46,0x741d0881d08020,0x9296d0781d0741d,0x80205b64b5b96e,0x741d9301d08020,0x5b96d07c1d0741d,0x801d5b56e5b96e,0x5b56d5b96e5b41d,0x5b4235b8235b821,33]) n80_cfg n80_l7 n80_len7 rfl (by decide +kernel)
def n80_d8_1 : List (List Nat) := [[w11,w110,w126,w143,w188,w226,w234],[w70,w110,w126,w143,w188,w226,w234],[w110,w143,w181,w188,w226,w234],[w39,w110,w143,w188,w226,w234],[w110,w126,w134,w143,w188,w226,w234],[w110,w126,w143,w188,w219,w226,w234],[w23,w110,w126,w143,w188,w226,w234],[w41,w110,w126,w143,w188,w226,w234],[w110,w126,w139,w143,w188,w226,w234],[w110,w126,w143,w188,w226,w231,w234],[w13,w110,w126,w143,w188,w226,w234],[w45,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l8_1 : LevelN true n80_T 8 n80_d8_1 :=
  levelStep_fast (nl := 199) (nx := n80_x7) (hintWords 1024 6 [0x590000341c08020,0x80000341b5901b,0x801e0801e08020,0x801f0802008022,0x741d0764d0801f,0x8d6b08d6b08569,0x591640700d08569,0x741c0741c0341c,0x80200741c0741c,0x5a4200741d0741d,0x93964035695ad6b,0x3564035640700d,0x35640356403564,0x93d645ac0d5ad64,0x80200825294650,0x9516b5ae535a420,0x80200802008169,0x5ad6b5ad6b5a655,0x5ad6b5ad6b5a569,0xe0741d07569,0x6d6506c1b07565,0x741d000000740e,0x881d0741d0781d,0x741d07c1d0741d,0x5a81c0741d9581d,0x5a8231202312021,0x595d00381d03821,0x741d0380e07565,0x8301d075fe0741d,0x741d0741d0741d,0x5a8200741d0741d,0x396a1204812048,0x39659600e95d65,0x39650396503965,0x1200e1216503965,0x3325c96e5a96565,0x1225d5a8cc08020,0x80203316a97848,0x12048120485a8cc,0x796a120485a96a,0x6e5f06c1e0781e,0x886148341b06c1b,0x40e5793a448ee2c,0x10341104,0x781e0781e0781e,0x41104079030781e,0x6c1b06c1b40c1e,0x6c1b06c1b06c1b,0x6c2306c1b06c1b,0x4110398e6298660,0x4110340d0441104,0x40d04,0x1b0000099000,0,0x8c230000000000,0x781e0000000000,0x8b41c8541c0781e,0x4811f9601c9141c,0x781e0781e47d20,0x791f0781e0781e,0x99a6547c1e48120,0x481204811f9a267,0x47d204811f47d20,0x3ddf1384e7440f,0x70220742207022,0x79f40782207422,0x32c1f07ccb08822,0x148dd9664f91a3c,0x6c4e0000f37452,0x220000f06c22,0x784e03c0f06c4e,0x1380f1381e03c0f,0x1380f1380f1380f,0x1385203c521380f,0x781e0781f07c1f,0x80220802208822,0x8c52084dd9a422,0x781e084dd08c52,0x881e0781f07c1f,0x3766a0782207822,0x885214a6b37422,0x7ccb07ccb374dd,0x3745214852148dd,0x7481037452148dd,0x781e041e01745d,0x7c1f07c1f0781e,0x781e0741e0701e,0x96a5091e3d0741e,0x1741059c5e17967,0x174101741e0401e,0x6c5d0001017410,0x1741006c5d00010,0x405e1741017410,0x781f0781e1745e,0x781e0781e0781e,0x79670781e0781e,0x7c1e59c1e1785e,0x9b01f07c1f07c1e,0x1785e1785e59c1f,0x781e07a6d07967,0x841e59c1e07820,0x8c1e1782317821,0x1785e59c2159c23,0x7c1d07c1f07d67,0x188000441c07c1d,0x441b1881b06c1f,0x881f07c000001f,0x7c1f07c1e0781e,0x5a26e07c1f07c20,0x5a02318c2318c21,0x78462189d304421,0x7c220781e08811,0x946488f81f07c1f,0x456818c635a25b,0x44620781107862,0x44620446204462,0x18c1118c6204462,0x781e0781f07c62,0x78220782207c1e,0x5a02218c6308968,0x18d6807c1f07c1f,0x18d685a06318c63,0x741e0781e5a063,0x120701e0741e,0x1206c6d06c6d,0x881e0781e0781e,0x9bc200781e0781e,0x9c6700781e0781e,0x8c230786e084f3,0x8421078f308c6e,0x49e21b46d75012,0x8141e0781e0781e,0x9263f32c1f07ccb,0x3cc6e1b8f397252,0x48120786d04812,0x1b4121b4121b41e,0x1b4121b4121b412,0x781e1b46e0486e,0x781f0781e0781e,0x3cc1e0781e07a72,0x786e1ba733cc1e,0x32e7407ccb3ccf3,0x1b86e1b8f307e75,0x3cc6e1b8f33cc6e,0x4de31dc7775413,0x70220742207022,0x881e0782207422,0x80cc8ba2285a0e,0x4d4781e13533020,0x6c2206c7700013,0x6c770002200013,0x1dc1e04c1e1dc13,0x1dc131dc131dc13,0x4c781dc131dc13,0x8820080201dc78,0x8a7607c2208822,0x7a789dc220881f,0x8c78085350781e,0x88220853508c78,0x781e9c81e0881e,0x4d41e0782008020,0x33135088781e022,0x4d67a330209e420,0x4d5351e0781e078,0x51351e0781e078,0x781479080201d6,0x83e060781e0781e,0x80200822f88e17,0x781d0781c07820,0x204814dc1d0781e,0x78140788005137,0x50800508005080,0x200000508005080,0x501b200000501b,0x78802041420480,0x801e0781e0781e,0x781e0781e0781e,0x78812041e4dc1e,0x78200802008137,0x781e0781e07a7b,0x20481204814dc1f,0x205370782007937,0x8421079374dc81,0x8c230788108c81,0x80200802008537,0x8020074209f01d,0x8085000159f41c,0x801506c8506c1b,0x80220802000000,0x801f0801f08020,0x85380781e07a7e,0x853808c8608c86,0x55e52148575c15,0x8822079f507822,0x80208c22486210,0x4e0862193808020,0x2141e0541e21415,0x214152141521415,0x54862141521415,0x78220782221486,0x781e0781e08020,0x8886218224e020,0x80200802008138,0x21886218864e27f,0x21886218864e138,0x781d0781e07938,0x224000581c0781d,0x78000581b2241b,0x7c1e0781e0781e,0x781ea001e0781e,0x8c1e228214e422,0x841e4e42322823,0x79889225d805821,0x8441e0781e07816,0x80203323189619,0x59392288a4e4cc,0x58890781607889,0x58890588905889,0x228162288905889,0x781e07a6a07889,0x781e0781e0781e,0x2288a079390801e,0x33020080cc4e41e,0x4e48a2288a22939,0x4e48a22939]) n80_cfg n80_l7 n80_len7 rfl (by decide +kernel)
def n80_d8_2 : List (List Nat) := [[w110,w126,w141,w143,w188,w226],[w4,w110,w126,w143,w188,w226],[w110,w126,w143,w182,w188,w226,w234],[w110,w126,w143,w188,w226,w233,w234],[w14,w110,w126,w143,w188,w226,w234],[w29,w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l8_2 : LevelN true n80_T 8 n80_d8_2 :=
  levelStep_fast (nl := 199) (nx := n80_x7) (hintWords 1024 6 [0x5e72308c76401,0x78220842108421,0x8ca2686a120881e,0x230019765392a40,0x230012302100421,0x230012301e0041e,0x230012300123001,0x84210842308421,0x84210842108421,0x782207a6b08821,0xa041e0881e08a73,0x8c2308e84a0e82,0x88d08c8d00823,0x8c230842108423,0x8c2308c2308c23,0x9e82348d76802,0x86e130881e07822,0x97a5492e418ce27,0x8020788d00802,0x23402234022341e,0x78222340223402,0x78220782207822,0x76c17a2287a1a85,0x7e1ef05de909024,0x7689070cb81dff,0x7ccb074cb0728a,0x33020080cc32c1f,0x90170942609825,0x170926505e60,0x1706e8b06c24,0x901706c240028c,0x90170901709017,0x902605c2609017,0x8a8e07a8d088cb,0x32c1f07ccb078cb,0xa042533020080cc,0x80200968509826,0x842507c1f07c20,0x8c2608c23a3c26,0x7c1f08421a4025,0x941f07c2008020,0x94250982609826,0x60250982609826,0x7c0187a89324ddc,0x7c1f07e08801f9,0x82420823407c1f,0x7c1c07c2008020,0x7c1f07c1d07e91,0x2549538e9207c1d,0x9981898493060e3,0x60930609306093,0x7c000609306093,0x24c000601b24c00,0x254930601b07c1b,0x7c1f07c9325418,0x82790827407c1f,0x7c2207c2008020,0x7c1f07c1e07e93,0x2568238e9407c1e,0x801f07ce3a1895,0x7c1f07c1f07c1f,0x254952549538c1f,0x254e307c2007ce3,0x842107ce338c95,0x8c2307c9508c95,0x742008020084e3,0x190702007420,0x1906c9d06c9d,0x78200782008020,0x7dce0802008820,0x8c9e084e407c1f,0x77419084e408c9e,0x7e9f1065eb2749d,0x7e1c07ccb82601,0x8020080208d4cb,0x274193909e278e4,0x274192766706662,0x274192741927419,0x2749e0649e27419,0x9d4cb07e6c07ccb,0xa0ce40802008020,0x8020392872789e,0x3902007c1f07c1f,0x390e42789e2789e,0x7ce42789e2789e,0x7c1d07c1d07c1f,0x27c1b27c000681c,0x7c1f07c000681b,0x7c2207c1e07c1e,0x395ce07c1f07c1f,0x394232842328421,0x7b09f27dde06821,0x7e0a809fb7c81a,0x82433301f07c1f,0x284a1394cc95420,0x9a01a98c9f068e5,0x689f0689f0689f,0x2849f0689f0689f,0x7c1f07c9f2841a,0x9fc200827a3301f,0xa20a128684394cc,0x7c1f07c1f07ce5,0x284a1284e50801f,0x394a1284e5394a1]) n80_cfg n80_l7 n80_len7 rfl (by decide +kernel)
def n80_d8 : List (List Nat) := (n80_d8_0 ++ (n80_d8_1 ++ n80_d8_2))
theorem n80_l8 : LevelN true n80_T 8 n80_d8 := (LevelN_append n80_l8_0 (LevelN_append n80_l8_1 n80_l8_2))
def n80_x8 := toC16 n80_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len8 : 30 = n80_d8.length := by decide +kernel
def n80_d9_0 : List (List Nat) := [[w110,w126,w143,w188,w226,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l9_0 : LevelN true n80_T 9 n80_d9_0 :=
  levelStep_fast (nl := 30) (nx := n80_x8) (hintWords 512 7 [0x74001cf0d86f9c00,0x75fadd5ea74fa5d1,0x8c4621edf6bb3d8,0x6fba00ee06c0021,0x36000d8003600,0x6c46001186c001b,0x793c7e2f0f83bfde,0x87ce2311f9843e5,0x8c4621f5fabd3e8,0x844623108844623]) n80_cfg n80_l8 n80_len8 rfl (by decide +kernel)
def n80_d9 : List (List Nat) := n80_d9_0
theorem n80_l9 : LevelN true n80_T 9 n80_d9 := n80_l9_0
def n80_x9 := toC16 n80_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len9 : 1 = n80_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 10 :=
  lowSearch n80_B n80_l9 (by decide +kernel)


def raw : Nat := 9839529560605849600
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 10]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n80_T) (V := 12) (p0 := 16) (p1 := 24) (p2 := 28) (p3 := 29)
    (by decide +kernel) (by decide +kernel) n80_B n80_L h hlt

end PEqualNP.Outside.V_meta_127365__k12

theorem PEqualNP.Outside.V_meta_127365__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839529560605849600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839529560605849600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127365__k12.upper, PEqualNP.Outside.V_meta_127365__k12.lower⟩
