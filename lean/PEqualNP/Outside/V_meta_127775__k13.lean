import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127775__k13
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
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
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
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
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xffff0000ffff0000
def w3 : Nat := 0xaaaaaaaaaaaaaaaa
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xffccffccffccffcc
def w6 : Nat := 0xfff0fff0fff0fff0
def w7 : Nat := 0xf000f000f000f0
def w8 : Nat := 0x5555000055550000
def w9 : Nat := 0xaa88aa88aa88aa88
def w10 : Nat := 0x3333000033330000
def w11 : Nat := 0x5544554455445544
def w12 : Nat := 0x2222222222222222
def w13 : Nat := 0xffffaaaaffffaaaa
def w14 : Nat := 0x8888888888888888
def w15 : Nat := 0xf0f00000f0f00000
def w16 : Nat := 0xcc00cc00cc00cc
def w17 : Nat := 0xffcc0000ffcc0000
def w18 : Nat := 0xccffccccccffcccc
def w19 : Nat := 0xcccc0000cccc0000
def w20 : Nat := 0xddccddccddccddcc
def w21 : Nat := 0xc0c0c0c0c0c0c0c0
def w22 : Nat := 0x3030303030303030
def w23 : Nat := 0x3300330033003300
def w24 : Nat := 0x33000000330000
def w25 : Nat := 0xfcfcccccfcfccccc
def w26 : Nat := 0xffffccccffffcccc
def w27 : Nat := 0xeeeeaaaaeeeeaaaa
def w28 : Nat := 0xffc0ffc0ffc0ffc0
def w29 : Nat := 0xff000000ff0000
def w30 : Nat := 0xfff0ff00fff0ff00
def w31 : Nat := 0xfff0aaa0fff0aaa0
def w32 : Nat := 0x5577000055770000
def w33 : Nat := 0xeeeeeeeeeeeeeeee
def w34 : Nat := 0xffffaa88ffffaa88
def w35 : Nat := 0x4444444444444444
def w36 : Nat := 0xfff0ccc0fff0ccc0
def w37 : Nat := 0xfff0ffc0fff0ffc0
def w38 : Nat := 0xdddd8888dddd8888
def w39 : Nat := 0xff00cc00ff00cc
def w40 : Nat := 0xffccaa88ffccaa88
def w41 : Nat := 0xc0c00000c0c00000
def w42 : Nat := 0xaa00aa00aa00aa
def w43 : Nat := 0xff33ff00ff33ff00
def w44 : Nat := 0x3030000030300000
def w45 : Nat := 0xaaaa0000aaaa
def w46 : Nat := 0x3333330033333300
def w47 : Nat := 0x5540554055405540
def w48 : Nat := 0xfff0aa80fff0aa80
def w49 : Nat := 0x3f3f00003f3f0000
def w50 : Nat := 0xaa00aa00aa00aa00
def w51 : Nat := 0xffaaffaaffaaffaa
def w52 : Nat := 0x2222aaaa2222aaaa
def w53 : Nat := 0xffcc0000ffcc
def w54 : Nat := 0x3333222233332222
def w55 : Nat := 0x5500550055005500
def w56 : Nat := 0xffffff00ffffff00
def w57 : Nat := 0xcc00cc00cc00cc00
def w58 : Nat := 0xaaaa0000aaaa0000
def w59 : Nat := 0xffff8888ffff8888
def w60 : Nat := 0xfcfcfcfcfcfcfcfc
def w61 : Nat := 0xf0f00000f0f0
def w62 : Nat := 0xcccc0000cccc
def w63 : Nat := 0x30003000300030
def w64 : Nat := 0xc0c0f0f0c0c0f0f0
def w65 : Nat := 0x3030f0f03030f0f0
def w66 : Nat := 0xcfcf0000cfcf0000
def w67 : Nat := 0xccfcccfcccfcccfc
def w68 : Nat := 0xffccff00ffccff00
def w69 : Nat := 0xf0c0f0c0f0c0f0c0
def w70 : Nat := 0xddddccccddddcccc
def w71 : Nat := 0x7777000077770000
def w72 : Nat := 0x33cc33cc33cc33cc
def w73 : Nat := 0xc0ccccc0c0ccccc
def w74 : Nat := 0xaaffaaaaaaffaaaa
def w75 : Nat := 0xff00fff0ff00fff0
def w76 : Nat := 0xf0f0c0c0f0f0c0c0
def w77 : Nat := 0x3333cccc3333cccc
def w78 : Nat := 0xaabb0000aabb0000
def w79 : Nat := 0xa0a0a0a0a0a0a0a0
def w80 : Nat := 0x5050505050505050
def w81 : Nat := 0xdcdcdcdcdcdcdcdc
def w82 : Nat := 0x3f003f003f003f00
def w83 : Nat := 0xcc00cccccc00cccc
def w84 : Nat := 0xaa00aaaaaa00aaaa
def w85 : Nat := 0x5555444455554444
def w86 : Nat := 0xff330000ff330000
def w87 : Nat := 0xffffffccffffffcc
def w88 : Nat := 0xfc00cc00fc00cc
def w89 : Nat := 0xfff0ffa0fff0ffa0
def w90 : Nat := 0xfff00000fff00000
def w91 : Nat := 0x5454545454545454
def w92 : Nat := 0xaaaa8888aaaa8888
def w93 : Nat := 0x88ff888888ff8888
def w94 : Nat := 0x3330330033303300
def w95 : Nat := 0xfffcffccfffcffcc
def w96 : Nat := 0xccf0ccc0ccf0ccc0
def w97 : Nat := 0x3333220033332200
def w98 : Nat := 0xc0c0c0c0c0c0c0c
def w99 : Nat := 0xfc00fc00fc00fc
def w100 : Nat := 0xccccfcfcccccfcfc
def w101 : Nat := 0xff0f0000ff0f0000
def w102 : Nat := 0xff00ffccff00ffcc
def w103 : Nat := 0x22002200220022
def w104 : Nat := 0xf0f0a0a0f0f0a0a0
def w105 : Nat := 0x55ff000055ff0000
def w106 : Nat := 0xeecceecceecceecc
def w107 : Nat := 0xdddd0000dddd0000
def w108 : Nat := 0xc0f0c0c0c0f0c0c
def w109 : Nat := 0xaa88ffccaa88ffcc
def w110 : Nat := 0xddc0ddc0ddc0ddc0
def w111 : Nat := 0xaab0aab0aab0aab0
def w112 : Nat := 0x8c8c8c8c8c8c8c8c
def w113 : Nat := 0xe0e0e0e0e0e0e0e0
def w114 : Nat := 0xfc00cc00fc00cc00
def w115 : Nat := 0xa8a88888a8a88888
def w116 : Nat := 0xeaeaaaaaeaeaaaaa
def w117 : Nat := 0xefefaaaaefefaaaa
def w118 : Nat := 0xff000000ff000000
def w119 : Nat := 0xcccccc00cccccc00
def w120 : Nat := 0xffccccccffcccccc
def w121 : Nat := 0xffeeffeeffeeffee
def w122 : Nat := 0x8888cccc8888cccc
def w123 : Nat := 0xcccceeeecccceeee
def w124 : Nat := 0xcccc8888cccc8888
def w125 : Nat := 0xeeeecccceeeecccc
def w126 : Nat := 0xafaf0000afaf0000
def w127 : Nat := 0xbbbb0000bbbb0000
def w128 : Nat := 0xff22ff22ff22ff22
def w129 : Nat := 0xff88ff88ff88ff88
def w130 : Nat := 0x3300333033003330
def w131 : Nat := 0xf0fc00ccf0fc00cc
def w132 : Nat := 0x3300ffcc3300ffcc
def w133 : Nat := 0xffcc3300ffcc3300
def w134 : Nat := 0xf000c000f000c0
def w135 : Nat := 0xffee0000ffee0000
def w136 : Nat := 0xeeee4444eeee4444
def w137 : Nat := 0x2030203020302030
def w138 : Nat := 0xd0c0d0c0d0c0d0c0
def w139 : Nat := 0xaaf0aaa0aaf0aaa0
def w140 : Nat := 0x5550444055504440
def w141 : Nat := 0xaaa08880aaa08880
def w142 : Nat := 0x3330222033302220
def w143 : Nat := 0x1111444411114444
def w144 : Nat := 0x5550554055505540
def w145 : Nat := 0xaaa0aa80aaa0aa80
def w146 : Nat := 0x33ffcc0033ffcc

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 211109453807616750
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2170205185142300190
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x2e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7668058320836127338
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x2e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 434041037028460038
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x1e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 480203637594392234
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
  · exact s8_s_2
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2]]
def s8_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 10 [0x9e13e01e11e01e2]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 502721979333871354
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2]]
def s9_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 10 [0x7e23e11e01e13e0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1688875630460934
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 14 - 1) 2 14 (Nat.pow 2 14) (mkRep 14 2) (Nat.pow 2 28 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0xae0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1964801509489402
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(4919131752989213764,4,[2,3,4],false),(71776119077928960,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
  · exact s11_s_3
  · exact s11_s_4
  · exact s11_s_5
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(4,[]),(1,[(0,1,3)]),(1,[]),(2,[]),(1,[(2,3,1)]),(1,[(2,3,2)]),(1,[(2,3,0)]),(4,[(2,2,1)]),(2,[(0,1,3)]),(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18],[0,2,8,10,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,1,0,3,5,8,12,7,6,4,10,11,9,14,15,16],[13]]
def s11_d_4 : List (List Nat) := [[0xee00aa00ee00aa,w3,w19,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w3,w19,w27,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 3 [0x6a0]) s11_cfg (s11_l_4) s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 1 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w29,w3,w0,w4,w2],[w10,w3,w4,w1,w2],[w8,w3,w0,w4,w1,w2],[w3,w19,w0,w4,w1,w2],[w3,w19,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 1) (nx := s11_x_5) (decHints s11_P 93 [0x12e72e1b0e477be2,0xe21e83e07e13e71e,0x5e15e87e23e8104,0xe1055001e21e51e,0xb335e011551e255,0x4e21e3001ea0e30e,0x23e30b06011330e0,0x3e17e3004e23e35e]) s11_cfg (s11_l_5) s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 5 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 5) (nx := s11_x_6) (decHints s11_P 25 [0xe92b1101e42e92e0,0x7e95b0114b3b3e43,0x62e4]) s11_cfg (s11_l_6) s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 5063812098665367110
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x1e0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 7089336938131513954
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1e0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 5931894172722287186
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6221254864074593878
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x2e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6220128946987619922
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14355442858917939,3,[0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,4,6,9,10,12,14],[0,2,3,5,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2]]
def s16_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 14 [0x1e10e02e21e11e0,0x1e15e]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 13599952493558414524
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x1e0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12442509728149187756
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 15625477333024561368
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 8970181431921507452
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x1e0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 3205485946614852732
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (47851476196393130,3,[1,2],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(17361641481138401520,3,[0,1,3],true),(18374966859414961920,4,[0,1,2],false),(47851476196393130,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
  · exact s21_s_3
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,10,11,13],[0,1,7,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,3,5,6,4,2]]
def s21_d_4 : List (List Nat) := [[w22,w3,w0,w4,w1],[w79,w0,w4,w1],[w3,w21,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 6 [0x112200]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 13 [0x665e051147e032e0]) s21_cfg (s21_l_4) s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 8391460049216894068
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_2 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 3 := lowSearch s22_B s22_l_2 (by decide +kernel)

def s23_T : Nat := 3761688987579986996
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1e0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 2604246222170760228
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,5],[0,1,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,7,9,6,11,5,3,10,1,8,4,12,13,14]]
def s24_d_2 : List (List Nat) := [[w98,w22,w3],[0xe0e0e0e0e0e0e0e,w3,w0],[w12,w35,w4],[0x2a2a2a2a2a2a2a2a,w0,w4],[w91,w0,w4],[0x7070707070707070,w3,w0],[w112,w3,w4],[w79,w0,0xfafafafafafafafa],[0xa8a8a8a8a8a8a8a8,w0,w4],[w3,0xc4c4c4c4c4c4c4c4,w4],[w3,w0,w113],[w3,w0,0xf8f8f8f8f8f8f8f8],[w3,0xcececececececece,w4],[w3,w81,w4],[w0,0xeaeaeaeaeaeaeaea,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 15 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[0xa0a0a0a0a0a0a0a,w3,w0,w4],[w98,w3,w0,w4],[w12,w3,w0,w4],[w22,w3,w0,w4],[w35,w3,w0,w4],[w80,w3,w0,w4],[w14,w3,w0,w4],[w79,w3,w0,w4],[w3,w21,w0,w4],[w3,w0,w33,w4],[w3,w0,w4,0xfafafafafafafafa],[w3,w0,w4,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 15) (nx := s24_x_2) (decHints s24_P 18 [0x73b26542b101031b,0xba298]) s24_cfg (s24_l_2) s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 12 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 12) (nx := s24_x_3) (decHints s24_P 12 [0x795a60820b134]) s24_cfg (s24_l_3) s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 2541194865300218692
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,6,8,9,13],[0,1,3,4,5,7,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xcfe0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 2554705870343906164
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(71777214294589695,3,[0,1,2],false),(1229782938247303441,3,[2,3],false),(361700864190383365,3,[1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,6,8,9,13],[0,1,3,7,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,4,5,11,7,10,9,6,8,12,13]]
def s26_d_3 : List (List Nat) := [[w99,w91,w0,w1],[w91,w81,w60,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w99,w3,w0,w4,w1],[w99,w3,w0,w60,w1],[0x3330333033303330,w3,w0,w4,w1],[w91,w0,w4,w1],[w91,w0,w60,w1],[w11,w0,w4,w1],[w11,w0,w4,w1,w5],[w3,w0,0xcfcccfcccfcccfcc,w4,w1],[w3,w0,0xfc00fc00fc00fc00,w60,w1],[0xafaaafaaafaaafaa,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 24 [0x22e15121e0112040,0x33122020e04]) s26_cfg (s26_l_3) s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[0xf000f000f000f00,w3,w0,w4,w1],[w22,w3,w0,w1],[w23,w3,w0,w4,w1],[w55,w3,w0,w4,w1],[w3,w0,w4,w60,w1],[w3,w0,w4,w1,w51],[w3,w0,w4,w1,w5],[w3,w0,w4,w1,w6],[w3,w0,w60,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 117 [0x10e202601e12b122,0xe09e104e1221120e,0xe030034e01221035,0x29e0113e03004e12,0x2423212102e11e07,0x5e15e00e31e10e0,0x21210e32e0985e,0x10e2112a220125e1,0x21b1e013e00b8e01,0x25]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 9 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 9) (nx := s26_x_5) (decHints s26_P 21 [0x101b0b17191e12e0,0x4161a0805]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 1 = s26_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 2459937863612200052
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,4,5,6,10,12,13,14,16,17,21,25,29],[0,1,3,7,8,9,11,15,18,19,20,22,23,24,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x20fe0]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 1 = s27_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 4344914038632496204
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (6124988953138320640,3,[1,2],false) := mkSlice (w := 8) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(6124988953138320640,3,[1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,10,11,12,13],[0,1,4,5,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3]]
def s28_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 14 [0xe11e03e12e0332e2,0x2e02]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 2325018784601219140
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s29_B s24_B s24_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,6,13],[0,1,3,4,5,7,8,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 13 - 1) 3 13 (Nat.pow 2 13) (mkRep 13 3) (Nat.pow 2 39 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xcfe0]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 2322766950427271228
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(23925738098196565,3,[1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,13],[0,1,6,7,8,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,1,0,4,5,3,6]]
def s30_d_3 : List (List Nat) := [[w99,w3,w0,w4],[w98,w22,w3,w1],[w3,w0,w4,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 3 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w98,w3,w0,w4,w1],[w22,w3,w0,w4,w1],[w3,w21,w0,w4,w1],[w3,w0,w4,w60,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 3) (nx := s30_x_3) (decHints s30_P 14 [0x52012410301310]) s30_cfg (s30_l_3) s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 4 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 4) (nx := s30_x_4) (decHints s30_P 14 [0x235642e2004e11e0,0x5e]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 2322806601565357132
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (17294086455919964160,5,[0,1,4],false) := mkSlice (w := 12) s31_B s24_B s24_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(5787213827046133840,4,[1,3,4],false),(23925738098196565,4,[1,2,4],false),(47851476196393130,4,[1,2,4],false),(6148820867675914240,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(17294086455919964160,5,[0,1,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s31_s_0
  · exact s31_s_1
  · exact s31_s_2
  · exact s31_s_3
  · exact s31_s_4
  · exact s31_s_5
  · exact s31_s_6
  · exact s31_s_7
  · exact s31_s_8
  · exact s31_s_9
  · exact s31_s_10
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(10,[]),(7,[]),(5,[]),(8,[]),(10,[(0,1,2)]),(10,[(2,2,1)]),(4,[]),(0,[]),(4,[(0,1,2)]),(4,[(2,2,1)]),(4,[(1,1,2)]),(10,[(1,1,2)]),(10,[(0,1,2),(1,0,3)]),(1,[(2,1,3)]),(4,[(2,1,2)]),(6,[]),(2,[(2,3,1)]),(2,[(0,1,3)]),(1,[(1,1,3)]),(10,[(1,0,1)]),(2,[]),(10,[(2,1,0)]),(10,[(0,1,2),(2,0,3)]),(4,[(2,1,2),(2,2,1)]),(3,[(0,2,3),(2,3,0)]),(4,[(0,1,2),(2,3,4)]),(2,[(0,2,3)]),(2,[(0,1,2)]),(1,[(2,3,1),(2,1,3)]),(10,[(1,1,2),(2,3,0)]),(10,[(1,1,2),(0,0,3)]),(3,[(2,1,0),(2,2,4)]),(3,[(2,3,0)]),(2,[(1,1,3),(0,2,4)]),(4,[(0,1,2),(1,3,4)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,6,10,14,18,19,20,21,29],[0,1,4,5,7,8,9,11,12,13,15,16,17,22,23,24,25,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 36 36 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,3,4,2,8,5,6,9,7,10,13,16,36,37,11],[49,43,42,47,48,57,38,41,44,39,40,51,46,17,70,18],[12,14,15,54,50,62,63,69,72,21,19,53,61,81,52,55],[58,75,78,74,80,23,60,59,84,66,65,67,71,22,76,79],[45,20,64,73,24,29,26,25,56,28,89,27,68,91,82,83],[92,94,85,86,77,35,30,31,32,34,33,90,88,93,87]]
def s31_d_4 : List (List Nat) := [[w44,w0,w27,w4,w1],[w44,w0,w117,w4,w1],[w65,w0,w27,w15,w1],[0x3c3ccccc3c3ccccc,w3,w4,w1,w2],[w49,w0,w116,w4,w1],[w49,w0,w27,w4,w1],[w21,w0,w27,w15,w1],[w64,w0,w27,w4,w1],[w0,w27,w4,w25,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 3 [0xb0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 9 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w73,w44,w3,w4,w1,w2],[w73,w3,w41,w4,w1,w2],[w73,w3,w21,w15,w1,w2],[w73,w3,w19,w15,w4,w1],[0x2020aaaa2020aaaa,w0,w66,w4,w1,w2],[w52,w65,w0,w4,w1,w2],[w52,w10,w19,w0,w4,w1],[w52,w41,w0,w4,w1,w2],[w52,w19,w0,w15,w4,w1],[0x2a2aaaaa2a2aaaaa,w41,w0,w4,w1,w2],[w44,w8,w3,w0,w4,w1],[w44,w3,w21,w0,w1,w2],[w44,w3,w64,w0,w1,w2],[w44,w3,w19,w0,w4,w1],[w44,w3,w0,w66,w4,w1],[w44,w3,w4,w25,w1,w2],[w22,w82,w3,w21,w0,w2],[w22,w3,w64,w0,w1,w2],[w22,w3,w0,w113,w1,w2],[w22,w0,w27,w4,w1,w2],[w22,w0,w117,w4,w1,w2],[w65,w3,w41,w0,w1,w2],[w65,w3,w21,w0,w1,w2],[w65,w3,w19,w0,w15,w1],[w65,w0,w27,w4,w1,w2],[w10,w3,w0,w66,w4,w1],[w10,w19,w0,w27,w4,w1],[w10,w0,w27,w4,w1],[0x3f000f003f000f00,w3,w64,w0,w4,w2],[w82,w49,w3,w0,w4,w2],[w82,w3,w41,w0,w4,w2],[w82,w3,w21,w0,w15,w2],[0x3f00ff003f00ff00,w3,w41,w0,w4,w2],[w49,w8,w3,w0,w4,w1],[w49,w3,w41,w0,w4,w1],[w49,w3,w21,w0,w15,w1],[w49,w3,w19,w0,w4,w1],[0x5454444454544444,w0,w4,w25,w1,w2],[w8,w3,w21,w0,w15,w1],[w8,w3,w64,w0,w4,w1],[w8,w3,w0,w4,w25,w1],[w115,w0,w4,w25,w1,w2],[w3,0xb0b0b0b0b0b0b0b0,w21,w0,w1,w2],[w3,w41,w4,w25,w1,w2],[w3,w21,w19,w0,w15,w1],[w3,w21,w0,w66,w1,w2],[w3,w21,w0,w25,w1,w2],[w3,w21,w15,w25,w1,w2],[w3,w64,w19,w0,w4,w1],[w3,w19,w0,w4,w25,w1],[w3,w19,w15,w4,w25,w1],[w3,w0,w4,w114,w25,w2],[w41,w0,w116,w4,w1,w2],[w41,w0,w27,w4,w1,w2],[w21,w0,w116,w4,w1,w2],[w21,w0,w27,w4,w1,w2],[w19,w0,w27,w15,w4,w1],[w0,w66,w117,w4,w1,w2],[w0,w27,w15,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 9) (nx := s31_x_4) (decHints s31_P 120 [0xb0e0a0f90f90feb,0xe7051bad0201bad,0x3b02b3e103b02b1,0xbb02bbb0e690f90f,0xf11b4a1f16b2b2e0,0xb07a0ffb051b41b0,0x33c0f0b1fb1f405c,0xd1fd1fc1fc1f1b30,0xb6b5c5c70e607beb,0xb55c5ce1f41baad,0xbfb040bcb40b2fb4,0x3b5bb2b0b7bcb040,0xb0b1e00b7b2bdb]) s31_cfg (s31_l_4) s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxHeartbeats 0 in
theorem s31_n_5 : 59 = s31_d_5.length := by decide +kernel
def s31_d_6 : List (List Nat) := [[w73,w3,w0,w15,w4,w1,w2],[w73,w3,w0,w4,w1,w2],[0x1010101010101010,w22,w3,w0,w4,w1,w2],[w52,w19,w0,w4,w1,w2],[w44,w22,w3,w0,w4,w1,w2],[w44,w10,w3,w0,w4,w1,w2],[w44,w3,w0,w15,w4,w1,w2],[w44,w3,w0,w4,w1,w2],[w22,w10,w3,w0,w4,w1,w2],[w22,w35,w3,w0,w4,w1,w2],[w22,w8,w3,w0,w4,w1,w2],[w22,w3,0xbabababababababa,w0,w4,w1,w2],[w22,w3,w21,w0,w1,w2],[w22,w3,w19,w0,w4,w1,w2],[w22,w3,w0,w66,w4,w1,w2],[w22,w3,w0,w33,w4,w1,w2],[w65,w3,w19,w0,w4,w1,w2],[w65,w3,w0,w4,w1,w2],[w10,w8,w3,w0,w4,w1],[w10,w3,w21,w0,w4,w1,w2],[w10,w3,w64,w0,w4,w1,w2],[w10,w3,w19,w0,w4,w1],[w82,w3,w21,w0,w4,w2],[w49,w3,w21,w0,w4,w1,w2],[w49,w3,w0,w4,w1,w2],[0x4040404040404040,w3,w21,w0,w4,w1,w2],[w35,w3,w21,w0,w4,w1,w2],[w8,w3,w21,w0,w4,w1,w2],[w8,w3,w0,w15,w4,w1],[w3,0xb0b0b0b0b0b0b0b0,w0,w4,w1,w2],[w3,w41,w21,w0,w4,w1,w2],[w3,w41,w19,w0,w4,w1,w2],[w3,w41,w0,w15,w4,w1,w2],[w3,w41,w0,w4,w1,w2],[w3,w21,w19,w0,w4,w1,w2],[w3,w21,w0,0xeaeaeaeaeaeaeaea,w4,w1,w2],[w3,w21,w0,w33,w4,w1,w2],[w3,w21,w0,w15,w1,w2],[w3,w64,w0,w4,w1,w2],[w3,w19,w0,w15,w4,w1],[w3,w0,w66,w4,w1,w2],[w3,w0,w113,w4,w1,w2],[w3,w0,w15,w4,w25,w1,w2],[w3,w0,w4,w25,w1,w2],[w19,w0,w27,w4,w1,w2],[w0,w27,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 59) (nx := s31_x_5) (decHints s31_P 547 [0xebbb2b3b0e6c4b4b,0x41140e6c883b5005,0x8c227c7c6c6c1e7c,0xdad1bcb226b2e020,0xcfc3db7b1e37b1ba,0xb71d4b4b9ca8b0df,0xc50052b0c6885b9,0x78b1caa9c2e79b4b,0xd11d4b4b0ea77a5b,0x201c50033020220,0xb4b3d3e12d8b2e15,0x2d0fa9c2d024d4b5,0xbcbbd05b128c3e20,0xe6ab0e633005cd6a,0xe01e3aa0e65d1ea2,0x330e0336d1c1e30,0x7dd79b12c7fc8bfc,0x7bbcac0dd5b2e02c,0x3d1141b41b0e10e0,0x3d0e1fdb0fb0fed1,0xf83cfd778b0100f,0x883c5e70e8220051,0xe0f17d22778dccc,0x420f507d2e2420f2,0xe08dcc04f1f3030,0xe31e033002e21e3,0xc0fc0f0028d1c30f,0xf7d1e03e41e25e4,0x15d6c6c202f000e2,0x6bf0f303c8ed6e0f,0xaa30ab6dc4c67c7c,0x12f053b40f701f1,0xf3e6ab7c3b0550f5,0x660e8221f73c4611,0x60f5029d5d1dc04c,0x1e8118d833460f24,0x1f10f0e800f1e18b,0x51e189d8bbb41f3,0xf3e79b10e86d805,0xf00e8dd0d71e8477,0x5b1e61e30db61f51,0xbeb81f71f66cd0e6,0xb5022f05660069d5,0xe61da62d0e6c005f,0x8c2e26e021e679c5,0x441e00e41e60f0e4,0xc81f41f0c40f0300,0x50591f501101f0e7,0xefc31f30f4b080f0,0xf1e5c5e4b71f0c70,0x2e30e4b6e5c45c32,0xc40b0b4bd0b0bf0f,0xf2e051fac0e0bc0a,0xbc2e01e44d0b0b21,0x5e061f01e49e0]) s31_cfg (s31_l_5) s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
set_option maxHeartbeats 0 in
theorem s31_n_6 : 46 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := [[w22,w3,w0,w4,w1,w2],[w10,w3,w0,w4,w1,w2],[w35,w3,w0,w4,w1,w2],[w80,w3,w0,w4,w1,w2],[w8,w3,w0,w4,w1,w2],[w3,w21,w0,w4,w1,w2],[w3,w19,w0,w4,w1,w2],[w3,w0,w33,w4,w1,w2],[w3,w0,w15,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 46) (nx := s31_x_6) (decHints s31_P 357 [0xe19b12e20bb08b22,0xc230f9c1ea6bfb6,0x11caa20e12e250f2,0x33be1dbaa5b6e19b,0xd0f1e76bcb2e31e0,0xab92c2c1e72c2c8d,0x90e0773077303039,0x2c772cdb774d8c0e,0x52e05e91e72e9ab9,0x5e40e0fd00e20e0,0xf22ac2e05e43e58e,0x22be01e41e01e450,0xe01e53e07e42e200,0x9e11e05e13e04e14,0xe30e2003300333e0,0x1c22bcde03e56e40,0x70f01e48c2e01e4,0xdc201d22010f225e,0xe1bc8820e12e2ac2,0x8ccedec15d7e19b1,0x3c1e19b3e1bdcd1e,0x335e180f2e14d88,0x303005eb332d9d0,0x6cc00f5e06630663,0xc4c1e64c4c0d3d1e,0xc664c5b663c9ab94,0x55e96d91e6ab3e94,0x40c22dc5501fe03e,0x8e410e091f2e01e,0x3303035e01e44e,0xf70f2e95e1330033,0xb7b3b2b40f7dcc11,0xe14e96d95e180f16,0x4e19903f]) s31_cfg (s31_l_6) s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 9 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 9) (nx := s31_x_7) (decHints s31_P 38 [0xec115eb115bb56b5,0xc11ec2b11cbfb995,0xc191db1e13b997be,0x199e]) s31_cfg (s31_l_7) s31_n_7 rfl (by decide +kernel)
def s31_x_8 := toC16 s31_d_8
theorem s31_n_8 : 1 = s31_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 2466884337559937596
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(23925738098196565,3,[1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,5,9,13],[0,1,6,7,8,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2]]
def s32_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 8 [0x7e01e29e01e1]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 2466977864767797068
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s33_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SliceProp true s33_R s33_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s33_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_15 : SliceProp true s33_R s33_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_16 : SliceProp true s33_R s33_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_17 : SliceProp true s33_R s33_T (1080880403494997760,3,[0,1,4],true) := mkSlice (w := 8) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_18 : SliceProp true s33_R s33_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_19 : SliceProp true s33_R s33_T (17294086455919964160,3,[0,1,4],true) := mkSlice (w := 12) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_20 : SliceProp true s33_R s33_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_21 : SliceProp true s33_R s33_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_22 : SliceProp true s33_R s33_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_23 : SliceProp true s33_R s33_T (71776119077928960,3,[1,2],false) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(17361641481138401520,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(361700864190383365,3,[1,3,4],false),(5787213827046133840,4,[1,3,4],false),(723401728380766730,3,[1,3],false),(23925738098196565,4,[1,2,4],false),(47851476196393130,4,[1,2,4],false),(6148820867675914240,4,[1,2,3],false),(187647121205930,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(3472328296227680304,4,[0,3,4],false),(3689292520605548544,3,[0,2,3],false),(1080880403494997760,3,[0,1,4],true),(67555025218437360,4,[0,1,4],false),(17294086455919964160,3,[0,1,4],true),(16557098929935,4,[0,1,3],false),(1085086035472220160,4,[0,1,3],false),(264913582878960,3,[0,1,3],false),(71776119077928960,3,[1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
  · exact s33_s_3
  · exact s33_s_4
  · exact s33_s_5
  · exact s33_s_6
  · exact s33_s_7
  · exact s33_s_8
  · exact s33_s_9
  · exact s33_s_10
  · exact s33_s_11
  · exact s33_s_12
  · exact s33_s_13
  · exact s33_s_14
  · exact s33_s_15
  · exact s33_s_16
  · exact s33_s_17
  · exact s33_s_18
  · exact s33_s_19
  · exact s33_s_20
  · exact s33_s_21
  · exact s33_s_22
  · exact s33_s_23
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(15,[]),(11,[]),(6,[]),(17,[]),(13,[]),(20,[]),(18,[]),(12,[]),(21,[]),(4,[]),(2,[]),(5,[]),(8,[]),(1,[]),(0,[]),(14,[]),(23,[]),(16,[]),(5,[(1,1,3)]),(5,[(1,2,3)]),(8,[(1,0,1)]),(3,[(1,1,2)]),(14,[(1,1,2)]),(4,[(2,3,1)]),(3,[(1,1,2),(2,4,0)]),(7,[]),(15,[(2,2,0)]),(4,[(1,1,3)]),(12,[(1,0,2)]),(6,[(1,0,1)]),(3,[]),(2,[(2,2,1)]),(15,[(2,1,0)]),(19,[]),(6,[(2,0,1)]),(9,[]),(5,[(1,2,3),(1,1,3)]),(10,[(0,1,2)]),(5,[(2,3,1)]),(13,[(1,1,2)]),(14,[(2,1,2)]),(11,[(2,2,0)]),(2,[(2,2,0)]),(3,[(2,3,1)]),(12,[(1,1,2)]),(12,[(2,1,2)]),(11,[(1,0,2)]),(22,[]),(12,[(1,1,2),(1,0,2)]),(3,[(1,0,1)]),(4,[(0,1,3)]),(3,[(1,2,3)]),(13,[(2,1,2)]),(3,[(1,1,2),(0,0,4)]),(3,[(1,1,3)]),(11,[(0,1,2)]),(3,[(2,3,2),(1,1,4)]),(6,[(0,0,2)]),(3,[(2,3,2)]),(4,[(1,1,3),(0,2,4)]),(3,[(2,3,0)]),(3,[(1,0,3)]),(2,[(0,1,2)]),(3,[(2,2,1)]),(4,[(2,1,3)]),(18,[(2,1,0)]),(2,[(2,2,0),(1,1,4)]),(3,[(1,0,2)]),(3,[(1,2,3),(2,4,1)]),(20,[(0,0,1)]),(3,[(1,1,2),(0,3,4)]),(5,[(2,3,1),(1,2,3)]),(1,[(2,1,0)]),(3,[(2,3,2),(1,0,4)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(11,[(1,0,2),(0,1,3)]),(1,[(0,0,1),(1,2,4)]),(21,[(2,0,1)]),(3,[(1,1,2),(2,4,3)]),(3,[(2,3,0),(1,1,2)]),(6,[(1,0,1),(0,2,3)]),(18,[(0,0,1)]),(3,[(1,1,2),(1,0,3)]),(21,[(2,2,0)]),(3,[(1,0,3),(2,4,1)]),(3,[(2,3,0),(1,1,3)]),(21,[(2,2,0),(1,1,3)]),(3,[(2,3,0),(1,1,4)]),(11,[(2,1,2)]),(2,[(1,0,1)]),(3,[(1,1,3),(2,4,0)]),(20,[(2,1,0)]),(3,[(2,3,1),(1,0,3)]),(21,[(1,0,1)]),(3,[(2,3,0),(1,1,4),(1,1,2)]),(3,[(1,0,3),(2,4,1),(1,1,2)]),(15,[(0,0,1)]),(20,[(2,2,0)]),(3,[(2,3,0),(1,2,3)]),(21,[(0,0,2)]),(13,[(0,0,1),(1,2,3)]),(2,[(2,1,0)]),(13,[(2,0,1)]),(20,[(0,0,2)]),(3,[(1,1,3),(0,0,4)]),(2,[(2,2,0),(2,1,4)]),(3,[(2,3,2),(1,0,3)]),(12,[(2,0,2)]),(3,[(1,0,2),(2,4,1)]),(13,[(0,0,1)]),(3,[(1,2,3),(1,0,3)]),(3,[(1,1,3),(1,0,3)]),(20,[(2,2,0),(2,1,3)]),(1,[(1,0,1)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,8,9,10,12,13,14,18,19,20,21,25,29],[0,1,4,5,7,11,15,16,17,22,23,24,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 116 116 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,4,1,2,5,6,3,8,7,9,10,16,13,11,12,18],[14,15,19,23,20,22,17,26,21,24,25,28,27,37,29,32],[30,33,31,34,45,39,41,38,40,42,47,35,46,53,49,51],[60,48,43,44,67,57,72,70,65,118,132,54,56,117,123,116],[135,63,71,55,122,131,119,170,171,50,134,121,129,133,130,126],[125,120,150,146,78,169,155,173,165,164,127,88,142,143,148,149],[172,66,69,61,59,52,128,124,199,138,145,154,156,159,137,167],[166,176,184,185,151,299,64,68,174,197,136,140,77,144,147,157],[193,175,179,180,182,187,81,243,62,82,195,198,141,139,152,160],[163,191,162,80,84,83,216,333,36,73,201,205,217,218,85,235],[234,236,237,255,256,271,273,282,286,342,309,302,319,329,196,153],[158,181,177,178,186,189,266,79,253,293,375,376,380,372,90,200],[202,203,204,209,214,213,220,366,288,232,244,272,254,257,264,261],[87,270,262,274,281,287,289,377,307,300,306,343,363,346,360,361],[91,188,168,94,192,183,190,194,378,241,265,275,296,365,340,58],[93,371,210,336,374,206,86,215,223,233,294,238,321,239,240,247],[245,246,260,337,367,230,284,292,301,308,310]]
def s33_d_2 : List (List Nat) := [[0xdddcccccdddccccc,w5,w48],[0xddfcccccddfccccc,w5,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0xbb]) s33_cfg (LevelN_nil true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 2 = s33_d_2.length := rfl
def s33_d_3 : List (List Nat) := [[w24,w12,w5,w31],[w24,w38,w5,w6],[w12,w10,w5,w31],[0x3330220033302200,w9,w5,w48],[0x3330220033302200,w3,w5,w48],[w97,w9,w5,w48],[w11,w0,w5,w48],[w11,w110,w5,w90],[0x554c774c554c774c,w0,w36,w2],[0x5550000055500000,w0,w5,w48],[0x5570000055700000,w0,w5,w48],[w32,w0,w5,w48],[w32,w0,w5,w31],[0xa8bca8bca8bca8bc,w20,w28,w2],[w9,w0,w40,0xfff0ff80fff0ff80],[w111,w110,w5,w2],[w111,w20,w28,w2],[w111,w20,w5,w90],[0xddd08880ddd08880,w5,w31,w2],[w38,w4,w5,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 2) (nx := s33_x_2) (decHints s33_P 14 [0x40fccbbbbccbb0bb,0x1cccbbbbe4f20f]) s33_cfg (s33_l_2) s33_n_2 rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 20 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[0xfff00000fff0,w11,w20,w5,w6],[0xc444c000c444c,w142,w3,w1,w2],[w63,w11,w20,w6,w2],[w24,w12,w5,w6,w13],[w24,w8,w14,w5,w6],[w24,w109,w3,w0,w6],[w24,w3,w0,w5,w31],[w24,w38,w4,w1,w5],[0x3300cc003300cc,w143,w0,w4,w1],[w146,w3,w0,w17,w6],[w7,w143,w77,w0,w1],[w39,0x330f330c330f330c,w3,w0,w2],[w39,0x33f033c033f033c0,w3,w0,w2],[0x3fc33cc03fc33cc,w3,w0,w4,w2],[0x80f0808080f0808,w8,w93,w0,w1],[w12,w10,w0,w1,w31],[w12,w10,w5,w6,w13],[w12,w0,w5,w31,w2],[w12,w4,w5,w30,w13],[w12,w40,w5,w6,w2],[w12,w5,w31,w2],[0x2230223022302230,w11,w5,w6,w2],[w23,w140,w0,w36,w2],[w23,w144,w0,w37,w2],[w23,w141,w0,w36,w2],[w23,w145,w0,w37,w2],[w23,w3,w0,w90,w37],[0x3330000033300000,w3,w5,w36,w2],[w142,w3,w5,w31,w2],[w10,w3,w0,w5,w31],[w10,w38,w4,w1,w5],[w97,w9,w5,w6,w2],[w97,w9,w5,w6,w34],[w54,w9,w5,w6,w2],[w46,w3,w0,w17,w6],[0x440c444c440c444c,w139,w0,w1,w2],[w47,w20,w60,w28,w2],[w47,w20,0xfdfcfdfcfdfcfdfc,w28,w2],[w47,w20,w28,w6,w2],[w11,w32,w0,w5,w6],[w11,w0,w5,w36,w2],[w11,w0,w5,w6,w34],[w11,w110,w4,w5,w2],[w11,w110,w5,w6,w2],[w11,w20,w28,w6,w2],[w11,w20,w5,w90,w6],[0x5550000055500000,w0,w1,0xfff08880fff08880],[w140,w0,w5,w36,w2],[w144,w0,w18,w37,w2],[w8,w14,w4,w5,w30],[w8,w3,w0,w5,w36],[w8,w3,w0,w5,w37],[w32,0xaabbaa88aabbaa88,w0,w4,w1],[w32,w0,w4,w1,w40],[w32,w0,w5,w6,w34],[w32,w0,w5,w6,w13],[0x5577444455774444,w0,w5,w6,w2],[w14,w78,w5,w6,w2],[0x88bb888888bb8888,w3,w5,w6,w2],[w9,w0,0xf0f0a080f0f0a080,w1,w40],[w9,w0,w5,w48],[w9,w0,w5,w48,w2],[w9,w0,w5,w48,w34],[w9,w0,w5,w31,w2],[w9,w0,w5,w36,w2],[w9,w0,w5,0xfff0ff80fff0ff80,w34],[w141,w0,w5,w36,w2],[w145,w0,w18,w37,w2],[w3,0xccc08880ccc08880,w5,w31,w2],[w3,w0,w96,w5,w2],[w3,w0,w4,w40,w30],[w3,w0,w1,w17,w36],[w3,w0,0xff0cff4cff0cff4c,w31,w2],[w3,w0,w17,w5,w36],[w3,w0,w5,w48],[w3,w96,w18,w5,w2],[w111,w20,w5,w6,w2],[0xaabb8888aabb8888,w0,w5,w6,w2],[w139,w0,0xeefceeeceefceeec,w1,w2],[w0,w18,w38,w4,w1],[w0,0xddd08880ddd08880,w1,w31,w2],[w0,w38,w4,w1,w30],[w38,w15,w4,w1,w5],[w38,w5,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 20) (nx := s33_x_3) (decHints s33_P 146 [0xffc040f20f0dbdb,0x20f4b040ffccc8b2,0x50f4ed3ded1ced1b,0x3dccccf0fcc33033,0x8b01c4bed3ecc40f,0xd0660df11f11f01f,0xa0f90f08b0660dff,0x21fcc660dffd030f,0x1ecc1c1c660df30f,0xb8b3d51c250f1c1c,0xfc0b2f5cbbf1f5cb,0xb90fcccc1ee4f31f,0xb0fe4fcccc41fcc8,0x4ff1f8bbbf1f8bbb,0xc31f8bbbb2f301fe,0xc1ee4f12ccccc2fc,0xccc51fcc8b90f1ec,0x21ffda0f061fe4fc,0xfcb50f1bf0fcb8b0,0xc20f3d1edb331c50,0x1c1]) s33_cfg (s33_l_3) s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
set_option maxHeartbeats 0 in
theorem s33_n_4 : 84 = s33_d_4.length := by decide +kernel
def s33_d_5_0 : List (List Nat) := [[w45,w11,w0,w5,w6,w2],[w53,w10,w3,w0,w5,w6],[w53,w11,w0,w5,w6,w2],[w53,w9,w0,w5,w6,w2],[0xc444c000c444c,w3,w0,w1,w31,w2],[0xf000c000f000c,w39,w23,w3,w0,w2],[0xf000c000f000c,w39,w8,w3,w0,w1],[w63,w11,w14,w4,w1,w2],[w63,w11,w20,w4,w1,w2],[w24,w12,w3,w5,w6,w2],[w24,w12,w4,w1,w5,w13],[w24,w46,w3,w0,w6,w2],[w24,w72,w3,w0,w4,w2],[w24,w8,w14,w4,w1,w5],[w24,w8,w9,w0,w4,w1],[w24,w8,w3,w0,w5,w6],[w24,w32,w9,w0,w4,w1],[w24,w14,w3,w5,w6,w2],[w24,w9,w0,w4,w1,w34],[w24,w9,w0,w4,w1,w13],[w24,w109,w3,w0,w4,w1],[w24,w3,w0,w4,w1,w40],[w24,w3,w0,w5,w6,w13],[0x3300cc003300cc,w77,w3,w0,w4,w1],[w146,w3,w0,w4,w1],[w146,w3,w0,w4,w1,w17],[w16,w12,w15,w4,w1,w13],[w16,w11,w20,w4,w5,w2],[w16,w38,w4,w1,w2],[0xcc00fc00cc00fc,w8,w3,w0,w4,w1],[w134,w39,w23,w3,w0,w2],[w134,w39,w8,w3,w0,w1],[w7,w12,w10,w0,w1,w13],[w7,w10,w9,w0,w1,w2],[w7,w77,w3,w0,w1],[w7,0x6666666666666666,w0,w1,w2],[w7,w9,w0,w1,w17,w2],[w7,w0,w38,w1,w2],[w7,w0,w136,w1,w2],[w7,w0,w27,w1,w26],[w7,w0,w33,w1,w59],[w88,0x300330003003300,w3,w0,w4,w2],[w88,w23,w3,w0,w4,w2],[w88,w8,w3,w0,w4,w1],[w88,w3,w0,w4,w1,w13],[w29,w3,w0,w96,w1,w2],[w29,w0,w38,w4,w1],[0xff008800ff0088,w9,w0,w4,w5,w34],[w39,w8,w3,w0,w4,w5],[0x80f0808080f0808,w93,w3,w0,w1,w2],[w108,w8,w3,w0,w18,w1],[w108,w3,w0,w18,w1,w13],[0xf0f0a080f0f0a08,w9,w0,w1,w5,w34],[w143,w77,w0,w4,w1],[w137,w14,w20,w4,w1,w2],[w12,w10,w3,w5,w6,w2],[w12,w10,w0,w1,w6,w13],[w12,w10,w4,w1,w5,w13],[w12,w11,w0,w5,w6,w2],[w12,w11,w5,w6,w2],[w12,w3,w4,w43,w5,w2],[w12,w3,w4,w5,w30,w2],[w12,w3,w17,w5,w6,w2],[w12,w0,w18,w4,w1,w13],[w12,w0,w4,w25,w1,w13],[w12,w0,w4,w1,w40,w2],[w12,w0,w4,w1,w30,w13],[w12,w0,w1,w31,w2],[w12,w0,w5,w6,w2,w13],[w12,w15,w4,w1,w5,w13],[w12,w4,w1,w40,w5,w2],[w12,w5,w6,w2,w13],[w23,w47,w0,w4,w28,w2],[w23,w3,w0,w36,w2],[w23,w3,w0,w37,w2],[w130,w8,w3,w0,w4,w1],[0x3300cc003300cc00,w77,w3,w0,w4,w1],[w132,w11,w0,w4,w1,w2],[0x3330000033300000,w3,w0,w1,w36,w2],[w142,w3,w0,w1,w31,w2],[w94,w8,w3,w0,w4,w1],[w94,w3,w0,w4,w1,w13],[w94,w3,w0,w1,w37,w2],[0x3330332033303320,w3,w0,w1,w89,w2],[w10,w11,w0,w5,w6,w2],[w10,w8,w14,w4,w1,w5],[w10,w8,w3,w0,w5,w6],[w10,w9,w0,w4,w1,w17],[w10,w9,w0,w1,w6,w2],[w10,w9,w0,w5,w6,w2],[w10,w3,w0,w4,w1,w40],[w10,w3,w0,w1,w31],[w10,w3,w0,w17,w5,w6],[w10,w3,w0,w5,w6,w13],[w10,w0,w38,w4,w1],[w97,w9,w4,w1,w5,w2],[w97,w9,w4,w1,w5,w34],[w54,w9,w4,w1,w5,w2],[w54,w3,w0,w5,w6,w2],[w54,w3,w5,w6,w2],[w46,w3,w0,w4,w1,w17],[w46,w3,w0,w5,w6,w2],[w46,w3,w5,w6,w2],[0x33cc000033cc0000,w72,w3,w0,w4,w2],[w72,w11,w0,w4,w5,w2],[w72,w11,w0,w4,w2],[w72,w3,0xcc330000cc330000,w0,w4,w2],[w72,w3,w0,w4,w17,w2],[0x54fc44cc54fc44cc,w3,w0,w4,w1,w2],[w47,0x888c888c888c888c,w4,w1,w28,w2],[w47,0x888c888c888c888c,w4,w28,w2],[w47,w0,w20,w4,w28,w2],[w47,w20,w4,w1,w28,w2],[w47,w20,w4,w28,w2],[0x5544000055440000,w32,w9,w0,w4,w1],[w11,0x5574557455745574,w0,w4,w1,w2],[w11,w32,w0,w4,w1,w5],[w11,w71,w0,w4,w1,w5],[w11,w14,w69,w4,w1,w2],[w11,w14,w5,w6,w2],[w11,w9,w0,w5,w6,w2],[w11,w9,w0,w6,w2],[w11,w58,w0,w5,w6,w2],[w11,w78,w0,w5,w6,w2],[w11,w0,w20,w5,w6,w2],[w11,w0,w4,w1,w133,w2],[w11,w0,w4,w1,w5,w59],[w11,w0,w4,w1,w5,w34],[w11,w0,w17,w5,w6,w2],[w11,w0,w5,w6,w2,0xffff5544ffff5544],[w11,w0,w5,w6,w2,w26],[w11,w20,w69,w4,w1,w2],[w11,w20,w4,w5,w6,w2],[w11,w20,w5,w6,w2],[0x5544ffcc5544ffcc,w3,w0,w5,w6,w2],[w140,w0,w1,w36,w2],[w144,w0,w1,w37,w2],[w8,w14,w0,w18,w4,w1],[w8,w14,w0,w4,w1,w30],[w8,w14,w15,w4,w1,w5],[w8,w14,w5,w6,w2],[w8,0x88aa888888aa8888,w0,w18,w4,w1],[w8,w93,w0,w4,w1],[w8,w115,w0,w4,w25,w1],[w8,w9,w0,w5,w6,w2],[w8,w3,w0,w76,w1,w5],[w8,w3,w0,0xf0f0f0c0f0f0f0c0,w1,w5],[w8,w3,w0,w4,w131,w1],[w8,w3,w0,w4,w1,w95],[w8,w3,w0,w4,w75,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 84) (nx := s33_x_4) (decHints s33_P 594 [0x936af1b318b18b00,0xddb6c95f1f220f1b,0xf30f44b0b0f0303e,0xbfc00371fbd8b0b0,0x1ffc00b061f30f4,0xb61f03d3f7af61f,0xf90fb0ffc0001f0e,0x1e606001c51f11c2,0xcd9bb2f2001c1c00,0xb1b1b2241f0d2201,0x1b1b1e0cd1d00cbc,0xc220d0ebc52bc522,0x50511fbcbc1e0bcb,0xd41e044f4f11bbbb,0x3c770b06db2e0cdc,0xbdb1b51b531f2bb1,0xcc2f4b1c1c1e60bd,0xd03302f370df41f1,0xfd4b81f4a0ffd1cf,0xdb3d3d3edb0e30e0,0xbf4f0030f0f44bdb,0xfe3fbb0334b4b1cc,0xe1b37f1b1e3cbf0,0xa0f9c33f3f321fdc,0x1f2fd3d1c1b1b39c,0x50f33dbf0f05f42,0xfb0f3dd2f32edb33,0x33f3f30edb3d50,0x2f04f1e5d25d31fb,0x118b8b1e214f14fe,0x14f25f15f5560f5d,0x6c665250bd12f14f,0x20f24f9dc31b22f2,0x1f4b8b31e1314c4c,0xcec92edc001c01c8,0xfbbbba0fdce4fdce,0x2f2fd10ecf2fdc8a,0x681f0e44b4b41e7f,0x32f0b0034f0cd1c,0x160df160df1e042f,0xb071f1e160df342f,0xe1ecec3e11e071f8,0x9d3b60df6c610301,0xdf91f691f91f6c6,0x60dfb60df6c1e627,0x3f01fb9d35f66cb,0x2f02f60e91f6639d,0xdf9d9d03f9d47f0,0xb0b4dbdb0b0a1f66,0xc30e0366c0b1f00d,0xc8b8b3e6c33c1f36,0x110b1f44f1e06c6,0xbdbdb00e3dbdb32e,0xb1c1f8b102edb0e8,0x4f006c006c1e08b8,0x8b54f30e8bbb18b4,0xfed57f091f113f0e,0xf00bbbb9af32e091,0xdf8b8bed45f33f23,0xb9c9c8b00340f1a0,0xc8b1c1ce2f55f8b8,0x18b8b11e8bc50dfb,0xb4f4f118b8b1125f,0xcd1f05fcbd1fe3fc,0xc032edb3d3d2f031,0xcbbb1c1c61f3d0e1,0x1e031fcd0443e01b,0x3f0b0e3c52c0e3d7,0xc750543f0b0e3c54,0x3]) s33_cfg (s33_l_4) s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 : List (List Nat) := [[w8,w3,w0,w4,w43,w5],[w8,w3,w0,w4,w5,w30],[w8,w3,w0,w1,w36],[w8,w3,w0,w1,w37],[w8,w3,w0,w5,w6,w26],[w8,w3,w0,w5,w6,w87],[w8,w0,w4,0xf8f88888f8f88888,w1],[w85,w0,w5,w6,w2],[0x5555554455555544,w0,w5,w6,w2],[0x5566556655665566,w0,w4,w1,w2],[w32,w9,w0,w4,w1,w17],[w32,w9,w0,w5,w6],[w32,w9,w0,w5,w6,w2],[w32,w3,w0,w5,w6],[w32,w3,w0,w5,w6,w2],[w32,w0,w4,w1,w5,w34],[w32,w0,w4,w1,w5,w13],[0x5577444455774444,w0,w4,w1,w5,w2],[0x7770770077707700,w3,w0,w4,w1,w2],[0x80f0808080f08080,w93,w3,w0,w1,w2],[w14,w3,w4,w5,w30,w2],[w14,w3,w17,w5,w6,w2],[w14,w78,w4,w1,w5,w2],[w14,w138,w20,w4,w1,w2],[0x88b888b888b888b8,w3,w4,w1,w5,w2],[0x88bb888888bb8888,w3,w4,w1,w5,w2],[w50,w0,w4,w25,w1,w13],[w84,w0,w5,w6,w2],[w9,w78,w0,w4,w1,w2],[w9,0xaabbaa88aabbaa88,w0,w4,w1,w2],[w9,w0,w18,w4,w1,w2],[w9,w0,0xf0f0a080f0f0a080,w1,w5,w34],[w9,w0,w4,w25,w1,w2],[w9,w0,w4,w1,w17,w2],[w9,w0,w4,w1,w17,w34],[w9,w0,w4,w1,w17,w26],[w9,w0,w4,w1,w40,w2],[w9,w0,w4,w1,w40,w34],[w9,w0,w4,w1,0xffcf0000ffcf0000,w2],[w9,w0,w4,w1,w135,w2],[w9,w0,w1,w17,w6,w2],[w9,w0,w17,w5,w6,w2],[w9,w0,w5,w6,w2,w34],[w9,w0,w5,w6,w2,w13],[w9,w0,w5,w6,w2,w26],[w9,w0,w5,w6,w34],[0xaa88aaaaaa88aaaa,w0,w5,w6,w2],[w109,w3,w0,w5,w6,w2],[w141,w0,w1,w36,w2],[0xaaa0aa00aaa0aa00,w0,w4,w1,w30,w13],[w145,w0,w1,w37,w2],[0xaaa0aaa0aaa0aaa0,w0,w1,w89,w2],[0xaaa8aa88aaa8aa88,w0,w4,w25,w1,w2],[w92,w0,w5,w6,w2],[0xaaaaaa88aaaaaa88,w0,w5,w6,w2],[w3,w78,w0,w5,w6,w2],[w3,0xc0f0c0c0c0f0c0c0,w0,w18,w1,w13],[w3,0xcc0fcc0ccc0fcc0c,w0,w18,w1,w2],[w3,0xcc33cc00cc33cc00,w0,w4,w5,w2],[w3,0xcc33cc00cc33cc00,w18,w4,w1,w2],[w3,0xccc08880ccc08880,w0,w1,w31,w2],[w3,0xccc0cc80ccc0cc80,w0,w1,w89,w2],[w3,0xccc0ccc0ccc0ccc0,w0,w1,w37,w2],[w3,w0,w96,w18,w1,w2],[w3,w0,w96,w1,w2],[w3,w0,w18,w1,0xff0fff0cff0fff0c,w2],[w3,w0,w18,w1,w37,w2],[w3,w0,w18,w5,w6,w2],[w3,w0,w18,w37,w2],[w3,w0,0xddd0dd00ddd0dd00,w4,w1,w2],[w3,w0,w107,w5,w6,w2],[w3,w0,w70,w5,w6,w2],[w3,w0,w15,w4,w1,0xff33aa22ff33aa22],[w3,w0,w15,w4,w1,w40],[w3,w0,w4,w131,w1,w13],[w3,w0,w4,w114,w95,w2],[w3,w0,w4,0xfefceeccfefceecc,w1,w2],[w3,w0,w4,w1,w95,w13],[w3,w0,w4,w5,w30,w13],[w3,w0,0xf3f0f3c0f3f0f3c0,w1,w2],[w3,w0,w1,w17,w6,w26],[w3,w0,w1,w5,w36,w2],[w3,w0,w1,w90,w89],[w3,w0,w1,w90,w37],[w3,w0,w1,0xfff08880fff08880],[w3,w0,w1,w31,0xfffceeecfffceeec,w2],[w3,w0,w17,w5,w6,w26],[w3,w0,w17,w6,w56],[w3,w0,w17,w6,w87],[w3,w0,0xffcc5544ffcc5544,w5,w6,w2],[w3,w0,w40,w5,w6,w2],[w3,w0,w5,0xffdd0000ffdd0000,w6,w2],[w3,w0,w5,w135,w6,w2],[w3,w0,w5,0xfff00030fff00030,w6,w2],[w3,w0,w5,w31,w2],[w3,w0,w5,w36,w2],[w3,w0,w5,w89,w2],[w3,w0,w5,w37,w2],[w3,w0,w5,w6,w34],[w3,w18,w5,w6,w2],[w3,w20,w4,w28,w2],[w3,w70,w5,w6,w2],[0xaabb8888aabb8888,w0,w4,w1,w5,w2],[0xaabbaaaaaabbaaaa,w0,w5,w6,w2],[w139,w0,w1,w2],[w74,w0,w5,w6,w2],[w0,0xddcc5544ddcc5544,w4,w1,w5,w2],[w0,w20,w4,w1,w59],[w0,w38,w15,w4,w1],[w0,w38,w4,w1,w5,w2],[w0,w38,w1,w6,w2],[w0,w106,w15,w4,w1,w13],[w0,w136,w1,w6,w2],[w20,w4,w1,w59],[w38,w4,w1,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 84) (nx := s33_x_4) (decHints s33_P 698 [0x9c8b20e8b4d1f44b,0xe14f53f8b9c8b9c,0x8b9c0e8b9c9c2e8b,0x3f01c2514f14f43f,0x2e443fec08b3d8b5,0x300e3cb1b774b4b7,0x30e10e33e1c31c1c,0x3d0c0fa1f0e03e13,0xb5cb1f5c5c3edb3d,0xfc0f0e3d1edb00d,0x1f5c5c3edb3d3d0d,0xe3d01edb00db5cb,0x4a1fc0f670bbbd0f,0x452f004a1fd0f6bb,0x1f4cdcccc19c0e27,0xfc20602fc1f0300d,0x4e11e00e10e07d3f,0x67f0bbb1b107af0b,0xa1f1410b1764fcc,0xf8b00e164fa1f0b,0x5cd0f0177f34f5cc,0x184f52f0174f42f,0xdbdb08b44f000e5c,0x5c32f5cdbdb00c0f,0xe0dbdb63f87fdbdb,0x3d03303e11e00e10,0x4f9c9c8b0e9c01f3,0xdfcb9ce4fe4f04f9,0xe8b1cb49c9c0ea60,0x19c9c1115f19c9c0,0x22113311e3111b1b,0xb000edb0332e00e1,0xe12e01edb2c2cdbd,0xbb8b0c1f33e11e00,0x3fdc9391b301bdbb,0x265f2114c1213127,0x5d1183f14f14f5d5,0xd5d0e12115d0e60f,0x1faaf8b8b283f025,0xbd50ebd60f2e5bde,0x51b1b97f0e1c30e0,0x897f4f0f1b51011f,0x8b9ca4f0e114f14f,0x2cc113ecc9a4f15d,0x1b1b11b1e8b10e52,0xcc3e212e52212f11,0x1ecc5e2cccc75f8e,0xf0e133a7f191b31b,0xf1e18b8b0e151171,0x301550e151f0e171,0xf8b102c00e3050f0,0x74ff3f21f0e33e85,0xf73f330e2c3395f3,0xc95f90f2cf2f2c24,0x55f94f13f84f3d2c,0xc0e222f25d253f2c,0x1331e133222ca7f2,0xc118b18b113d3d3e,0x1e1552e15d5d43f2,0xdb08b44f1e00e5c0,0xdb2c2cdbdb002cdb,0x1e1002c2cbaf2c0e,0x91f64e165f00fcfc,0x9d9d89d8691f91f6,0x60df060df32e3d8,0x4f001e060df003d3,0x8b2e1331e1330b45,0xbbcb93fcbcafcb11,0xe1000e13113301fe,0xbb2e6c006c011bb2,0x2e71c1c05f1e1cce,0x3381f3c6cb1b4e3f,0x2e1c00d2f01c471c,0x1b2e5c1b1b001b00,0xb02f6c6c02f0e1b0,0xf01c00333c006feb,0xf3c00603c05f00d2,0x30]) s33_cfg (s33_l_4) s33_n_4 rfl (by decide +kernel)
def s33_d_5 : List (List Nat) := (s33_d_5_0 ++ s33_d_5_1)
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append s33_l_5_0 s33_l_5_1)
def s33_x_5 := toC16 s33_d_5
set_option maxHeartbeats 0 in
theorem s33_n_5 : 265 = s33_d_5.length := by decide +kernel
def s33_d_6_0 : List (List Nat) := [[w45,w7,w0,w33,w1,w2],[w45,w11,w0,w4,w1,w5,w2],[w45,w3,w0,w5,w6,w2],[w45,w0,w20,w4,w1,w2],[w45,w0,w33,w1,w6,w2],[w45,w20,w4,w1,w2],[w62,w7,w10,w3,w0,w1],[w62,w7,w3,w0,w1,w5,w2],[w62,w11,w0,w4,w1,w5,w2],[w61,w16,w8,w3,w0,w4,w1],[w61,w8,w3,w0,w4,w1,w5],[w53,w24,w3,w0,w4,w1],[w53,w7,w3,w0,w1,w5,w2],[w53,w10,w3,w0,w4,w1,w5],[w53,w11,w0,w4,w1,w5,w2],[w53,w9,w0,w4,w1,w5,w2],[w53,w3,w0,w1,w5,w6,w2],[w53,w3,w0,w5,w6,w2],[0xf000c000f000c,w39,w3,w0,w1,w2],[w103,w11,w0,w4,w1,w2],[w103,w3,w0,w4,w1,w17,w2],[w103,w3,w0,w5,w6,w2],[w63,w12,w3,w4,w1,w5,w2],[w63,w11,w3,w0,w4,w1,w2],[w63,w11,w0,w4,w1,w2],[w63,w14,w3,w4,w1,w5,w2],[w63,w9,w0,w4,w1,w2],[w24,w12,w3,w4,w1,w5,w2],[w24,w46,w3,w0,w4,w1,w2],[w24,w8,w3,w0,w4,w1,w5],[w24,w14,w3,w4,w1,w5,w2],[w24,w9,w3,w0,w4,w1,w2],[w24,w9,w0,w4,w1,w2],[w24,w3,w57,w0,w4,w5,w2],[w24,w3,w0,w4,w1,w5,w13],[w24,w3,w0,w1,w6,w2],[w24,w3,w0,w5,w6,w2],[0x33002200330022,w54,w3,w0,w4,w1,w2],[0x33002200330022,w3,w0,w4,w1,w2],[w42,w7,w10,w3,w0,w1,w2],[w42,w10,w3,w0,w1,w6,w2],[w42,w3,w0,w18,w4,w1,w2],[w42,w3,w0,w4,w25,w1,w2],[w42,w3,w0,w5,w6,w2],[w16,w7,w10,w3,w0,w1,w2],[w16,w7,w3,w0,w1,w86,w2],[w16,w7,w3,w0,w1,w2,0xffff00ccffff00cc],[w16,w7,w3,w0,w1,w2,w26],[w16,w7,w3,w0,w5,w2],[w16,w12,w3,w15,w4,w1,w2],[w16,w12,w4,w1,w2,w13],[w16,w54,w3,w4,w1,w2],[w16,w46,w3,w4,w1,w2],[w16,w11,w0,w4,w1,w2],[w16,w11,w0,w4,w5,w2],[w16,w8,w14,w4,w1,w2],[w16,w8,w3,w0,w15,w4,w1],[w16,w85,w0,w4,w1,w2],[w16,w3,w126,w0,w4,w1,w2],[w16,w3,w0,w18,w4,w1,w2],[w16,w3,w0,w15,w4,w1,w13],[w16,w3,w0,0xf0f000c0f0f000c0,w1,w2],[w16,w3,w0,w104,w1,w2],[w16,w3,w0,w76,w1,w2],[w16,w3,w0,w4,w1,w17,w2],[w16,w3,w0,w4,w17,w5,w2],[w16,w3,w18,w4,w1,w2],[w16,w3,w81,w4,w1,w2],[w16,w3,w70,w4,w1,w2],[w16,w74,w0,w4,w1,w2],[0xcc00fc00cc00fc,w3,w0,w4,w1,w2],[0xccf0fc00ccf0fc,w3,w0,w4,w1,w2],[0xdc00dc00dc00dc,w3,w0,w4,w1,w2],[0xdd00cc00dd00cc,w3,w0,w4,w1,w2],[w134,w39,w3,w0,w1,w2],[w7,w39,w3,w0,w1,w2],[w7,w12,w10,w3,w0,w1,w2],[w7,w12,w35,w0,w1,w2],[w7,w12,w3,w0,w67,w1,w2],[w7,w12,w3,w0,w1,w101,w2],[w7,w12,w0,w1,w2,w13],[w7,w52,w0,w1,w2],[w7,0x2232223222322232,w3,w0,w1,w2],[w7,w10,w14,w3,w0,w1,w2],[w7,w10,w3,w0,w1,w5,w2],[w7,w10,w3,w0,w1,w13],[w7,w54,w3,w0,w1,w2],[w7,w46,w3,w0,w1,w2],[w7,w35,0xaa0aaa0aaa0aaa0a,w0,w1,w2],[w7,w35,w58,w0,w1,w2],[w7,w35,w3,w0,w67,w1,w2],[w7,0x4444cccc4444cccc,w3,w0,w1,w2],[w7,0x44c444c444c444c4,w3,w0,w1,w2],[w7,w11,w0,w4,w1,w2],[w7,w11,w0,w1,w5,w2],[w7,w11,w0,w1,w2],[w7,w8,w14,w0,w1,w2],[w7,w8,w3,w0,w1,w26],[w7,w85,w0,w1,w2],[w7,0x55f5000055f50000,w3,w0,w1],[w7,w71,w3,w0,w1],[w7,w14,w3,w0,w67,w1,w2],[w7,w14,w3,w0,w1,w101,w2],[w7,w14,0xaafaaafaaafaaafa,w0,w1,w2],[w7,w14,w0,w33,w1,w2],[w7,w122,w3,w0,w1,w2],[w7,0x88c888c888c888c8,w3,w0,w1,w2],[w7,w84,w0,w1,w2],[w7,w9,w0,w4,w1,w2],[w7,w9,w0,w1,w5,w2],[w7,w9,w0,w1,w2],[w7,w92,w0,w1,w2],[w7,w3,w83,w0,w1,w2],[w7,w3,w19,w0,w1,w5,w2],[w7,w3,w19,w0,w1,w26],[w7,w3,0xcccc4444cccc4444,w0,w1,w2],[w7,w3,w124,w0,w1,w2],[w7,w3,w119,w0,w1,w2],[w7,w3,w0,w123,w1,w2],[w7,w3,w0,w67,w33,w1,w2],[w7,w3,w0,w18,w1,w2],[w7,w3,w0,w70,w1,w2],[w7,w3,w0,0xeeceeeceeeceeece,w1,w2],[w7,w3,w0,w125,w1,w2],[w7,w3,w0,w1,w102,w2],[w7,w3,w0,w1,w43,w2],[w7,w3,w0,w1,w17,w5,w2],[w7,w3,w0,w1,w68,w2],[w7,w3,w0,w1,w5,w2,w26],[w7,w3,w0,w1,w59],[w7,w3,w0,w1,0xffffaa0affffaa0a],[w7,w74,w0,w1,w2],[w7,w0,w27,w1,w2],[w88,w3,w0,w4,w25,w1,w2],[w88,w3,w0,w4,w1,w2],[w29,w108,w3,w0,w18,w1,w2],[w29,w12,w0,w4,w1,w13],[w29,w8,w14,w0,w4,w1],[w29,w9,w0,w4,w1,w2],[w29,w3,w83,w0,w1,w6,w2],[w29,w3,w0,w18,w1,w6,w2],[w29,w3,w0,w5,w6,w2],[0xff00aa00ff00aa,w3,w0,w4,w5,w2],[w39,w23,w3,w0,w4,w2],[w39,w8,w3,w0,w4,w1],[w39,w3,w0,w18,w4,w1,w2],[w39,w3,w0,w4,w5,w2],[w39,w3,w0,w1,w6,w2],[0x202222202022222,w3,w0,w4,w25,w1,w2],[0x300330003003300,w3,w0,w4,w25,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 265) (nx := s33_x_5) (decHints s33_P 1849 [0xff50df0e303f3022,0xf004110552e0f50d,0xedb361df114e5c40,0xedb040f000e5c032,0x41e63e03edb002c1,0x22bebb02fdbdb63e,0xe5c000edc0daf30,0x42e00e1b0551b1b0,0xfebb02fdbdb02f9e,0x520e51e0d71f5204,0x6d6c6eafbc0d24d2,0xe3c556dfaf4b477,0xc0e14404f17bb4f4,0x141bcbc1d2c53e1a,0x3f11ed7420f0b70e,0xb9c5022011b0f0ba,0x2c2aa203301e1dd8,0x3d11761df222c70f,0x85f8bed8b8bb0f3d,0xf2c85f85fdddd85f,0x5f85f2c12c2c9920,0xb8b8b0e191e15118,0x1f190f4e9b21ad21,0xb0b4e1330bf30910,0x300f000ba3f1e040,0xe0561df2c2c2e12e,0xb8203033e1000e12,0xdf1fb30f803301bd,0xb0b2e162f11b7e0,0xdf111efb130fc2f4,0x1fbcb1230f203221,0xecb031df772e1a5f,0x463f0303111e00f0,0x1b5fac70b051f41f,0xff3f4fcb7ffc0f1f,0x3321dfa0f431f11,0xb03300b21f11f44b,0xb721df131f50f47,0x1fdf0fa3f4e11bf1,0xb2f8c0c441df031,0xe2f450f41f4b4bfc,0x10c10010e310433f,0xe5ebeb1dcdc1154e,0x1df013171df31011,0xf70f4e12bfc5f183,0xeba0fe2f1e151f21,0xe313633112c4e1eb,0x30334004e1330013,0x30ecec3030015930,0x149303081fcfc30,0x32e122e12200331e,0xc3e1000e10e00e30,0xc3081eb8151e290,0xe612f030011008e8,0x2f3324f31e00e600,0x377361e30e01e4b1,0xcec1e07714b4b13e,0xe340b0b4e13e311e,0x622f332e6c0e3662,0xe024f036602e631e,0x54701df47001c1c7,0xe4b32e1c3e31c01b,0x1eb49920e3660e31,0x1df41b553bf74221,0xb3e13e4bf2212f25,0x312e30e13e4bf1e4,0x12e34410e75e1337,0x1e4b3e13e4bf21e3,0x247b02020e13e4bf,0xcfc0040e1541df14,0x67e31e11e32e8c1f,0xb5e17e36330e6443,0x3301e312e34410e0,0xf2f1e4b3e11e4b00,0xe14e200330114b4b,0x15e310e26d4b0e22,0x10224e18e314774e,0xbbcbc19b112110e3,0x81f134f4e95d551c,0x5500330e1214e91,0x593030910c1fc4e9,0xf202262f62f32f03,0x581d1d002d01e393,0xf035995583030302,0xe01e31ec7f00ec7,0x2232f1d3347f305,0x85e5de01e507e51e,0x59952e30ecb2e35e,0x5930bc33cb330ecb,0xeb2d42f0110012cd,0xc9500e50eec2e595,0x221eec32fec95ece,0xb4e91e31e98e32e9,0x1ec924eeb1103309,0xd2d2d1b1b3311991,0x2d1e00e0d99001e0,0x3f0330e5bfd5f,0xe503cb20e30e0d99,0x760df5e85ebc8e02,0x2f61e30059927e08,0x3e340b0b12e62f16,0xcbc10efb1e1fbfb1,0xe31e1fb1e1fbb,0xe31bc12d10e31133,0xfbfb62f62f162f11,0xbc2dee32d2dbcbc1,0xcd00ecd0e32d2dbc,0x903001e31d47f00e,0xe59b500cd1d0e00e,0xebc1d95220e91,0xde31e937e9fc9559,0xed5f2e0be5ce85e9,0x9e05e52e0be51e02,0x991e1d0359760df2,0x902e3002ecb30595,0x300cdcd0cbcb300e,0xc13fbc093f32e20d,0x1d8e32e5cdcd2e0b,0x7e35e850e21e303e,0xdfebb7e51e35992,0x7712ea5f1a5f61e0,0x1b1e11b1b13e0a5f,0x100f1e11b1d1d10e,0x10e0111e0330e01e,0xf1a5f11e011d135f,0x5f1d1d11b1ba5fa5,0x42f1d1d0d00fe0a,0xe900fe01e907e91e,0xe500113e0d222e55,0xe2dd2d0d03252110,0xe90e0db1f0d0d950,0x20e06e95271f920,0x3ae91e00e92e022e,0x2e91e31e934e0d3e,0xe0d222e929923352,0x998e06e91153e4d3,0x50330302851e91e0,0xc30300c52341df3e,0xe5023e0c551e1fcf,0xe5332e1d330e1d32,0xe05e81e51e355330,0xff50df0d1e00e0d0,0x1e03e59953e0f50d,0xe01e52ebc1e00e0d,0x1010e0d112e21e51,0x3e15e90200e23131,0xebeb1ecec31101eb,0xd35f70f4e5ebeb11,0xe23110112e21192,0x330bc1d8125e5020,0x3e909e91010951,0x9e85e91e09be013f,0xe53e35e91e0eed5f,0xe31e527e50bfebb3,0x10259e30e5b1f525,0x10440033044f8c8c,0xc123f45f4224e151,0x55bbbb8c8c57f8c8,0xec7f4474f000e412,0x3e375f300e30e00,0x44d7f00201df042e,0x106e3075f033cdcd,0x4e1611bf61e00b0,0x100e10cbbbb0113e,0xa0df011bd211bbbb,0x11e7f0136bf31011,0xe122e122112bfc5f,0xe194e11e31e10e02,0x11e3113e30e21e34,0x112201f281f1e4b7,0xf441e6fcfc770c0c,0xe1f0b4e7590f5534,0x8c8c11ad50110efc,0xc00e1221e100e10c,0xe10c0ce1f7b113c3,0x9b3e9010c0033070,0x9110c0c1fcfc115e,0xd152174029352411,0x44f5d5]) s33_cfg (s33_l_5) s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := [[w108,w3,w0,w18,w1,w2],[0xf0cffcc0f0cffcc,w3,w0,w4,w1,w2],[w137,w3,w0,w20,w4,w1,w2],[w137,w3,w20,w4,w1,w2],[0x2200222222002222,w3,w0,w18,w4,w1,w2],[w12,w22,w3,w4,w1,w5,w2],[w12,w10,w3,w0,w1,w6,w2],[w12,w10,w3,w4,w1,w5,w2],[w12,w10,w0,w4,w1,w13],[w12,w11,w0,w4,w1,w5,w2],[w12,w11,w4,w1,w5,w2],[w12,w3,w0,w67,w4,w1,w2],[w12,w3,w0,w18,w4,w1,w2],[w12,w3,w0,w4,w25,w1,w2],[w12,w3,w0,w4,w1,w43,w2],[w12,w3,w0,w4,w1,w30,w2],[w12,w3,w0,w5,w6,w2],[w12,w3,w69,w4,w1,w5,w2],[w12,w3,w15,w4,w1,w5,w2],[w12,w3,w4,w1,w17,w5,w2],[w12,w3,w5,w6,w2],[w12,w0,w15,w4,w1,w13],[w12,w0,w4,w1,w5,w2,w13],[w12,w0,w1,w6,w2,w13],[w12,w4,w1,w5,w2,w13],[w52,w0,w4,w1,w68,w2],[w52,w0,w4,w1,w5,w2],[w52,w0,w1,w6,w2],[0x22ff222222ff2222,w3,w0,w4,w1,w2],[w22,0x3322332233223322,w3,w0,w4,w1,w2],[w22,w11,w0,w4,w1,w2],[w22,w9,w0,w4,w1,w2],[w22,w3,w0,w20,w4,w1,w2],[w22,w3,w20,w4,w1,w2],[w23,w10,w3,w0,w6,w2],[w23,w49,w3,w0,w4,w1,w2],[w23,w3,w0,w100,w4,w1,w2],[w23,w3,w0,w76,w1,w2],[w23,w3,w0,w4,w25,w1,w2],[w23,w3,w0,w4,w75,w2],[w23,w3,w0,w4,w43,w2],[w23,w3,w0,w4,w28,w2],[w23,w3,w0,w4,w30,w2],[w23,w3,w0,w6,w2,w26],[w130,w3,w0,w4,w1,w75,w2],[w130,w3,w0,w4,w1,w2],[0x3300f3f03300f3f0,w3,w0,w4,w1,w2],[w132,w3,w0,w4,w1,w5,w2],[w132,w3,w0,w4,w1,w2],[w94,w3,w0,w4,w1,w30,w2],[w94,w3,w0,w4,w1,w2],[w10,w77,w3,w0,w4,w1],[w10,w11,w0,w4,w1,w5,w2],[w10,w8,w14,w0,w4,w1],[w10,w8,w3,w0,w4,w1,w5],[w10,w8,w3,w0,w1,w6],[w10,w14,w3,w4,w1,w5,w2],[w10,w50,w0,w4,w1,w13],[w10,w9,w0,w4,w1,w5,w2],[w10,w9,w0,w4,w1,w2],[w10,w3,w0,w4,w1,w128,w2],[w10,w3,w0,w4,w1,w129,w2],[w10,w3,w0,w4,w1,w17,w5],[w10,w3,w0,w4,w1,w5,w2],[w10,w3,w0,w4,w1,w5,w13],[w10,w3,w0,w1,w43,w6,w2],[w10,w3,w0,w1,w5,w6,w2],[w10,w3,w0,w1,w6,w13],[w10,w3,w0,w5,w6,w2],[w10,w0,w27,w4,w1],[w54,w3,w0,w4,w1,w5,w2],[w54,w3,w0,w1,w6,w2],[w54,w3,w4,w1,w5,w2],[w46,w8,w3,w0,w4,w1],[w46,w3,w0,w4,w1,w5,w2],[w46,w3,w0,w1,w6,w2],[w46,w3,w4,w1,w5,w2],[w77,w3,w0,w4,w1],[w72,w3,w0,w4,w5,w2],[w72,w3,w0,w4,w2],[0x33ff00cc33ff00cc,w3,w0,w4,w1,w2],[w49,w3,w0,w4,w1,w5,w2],[w35,w105,w0,w4,w1],[w35,w58,w0,w1,w6,w2],[0x4c4c4c4c4c4c4c4c,w55,w0,w4,w1,w2],[w55,w3,w0,w4,w28,w2],[w55,w0,w4,w1,w59],[w47,w3,w0,w4,w1,w28,w2],[w47,w3,w0,w4,w28,w2],[w47,w0,w4,w1,w28,w2],[w47,w0,w4,w28,w2],[0x5544444455444444,w0,w4,w1,w120,w2],[w11,w14,w0,w4,w1,w5,w2],[w11,w14,w4,w1,w5,w2],[w11,w9,w0,w4,w1,w5,w2],[w11,w9,w0,w4,w1,w2],[w11,w58,w0,w4,w1,w5,w2],[w11,w3,w0,w69,w4,w1,w2],[w11,w3,w0,w5,w6,w2],[w11,w78,w0,w4,w1,w5,w2],[w11,w21,w0,w4,w1,w2],[w11,w57,w0,w4,w5,w2],[w11,w19,w0,w4,w1,w5,w2],[w11,w0,w20,w4,w1,w5,w2],[w11,w0,w69,w4,w1,w2],[w11,w0,w4,w1,w17,w5,w2],[w11,w0,w4,w1,w5,w2],[w11,w0,w4,w1,w5,w2,0xffff5544ffff5544],[w11,w0,w4,w1,w5,w2,w26],[w11,w0,w1,w5,w6,w2],[w11,w0,w1,w6,w2],[w11,w0,w5,w6,w2],[w11,w20,w4,w1,w5,w2],[0x5544ffcc5544ffcc,w3,w0,w4,w1,w5,w2],[w8,w14,w0,w15,w4,w1],[w8,w14,w0,w4,w1,w5,w2],[w8,w14,w0,w1,w6,w2],[w8,w14,w4,w1,w5,w2],[w8,w9,w0,w4,w1,w5,w2],[w8,w3,w0,w100,w4,w1],[w8,w3,w0,w18,w4,w1],[w8,w3,w0,w15,w4,w1,w5],[w8,w3,w0,w76,w1],[w8,w3,w0,w4,w25,w1],[w8,w3,w0,w4,w1,w75],[w8,w3,w0,w4,w1,w43],[w8,w3,w0,w4,w1,w5,w26],[w8,w3,w0,w4,w1,w5,w87],[w8,w3,w0,w4,w1,w30],[w8,w3,w0,w1,w6,w26],[w8,w3,w0,w5,w6,w2],[w85,w0,w4,w1,w5,w2],[w85,w0,w1,w6,w2],[0x5555554455555544,w0,w4,w1,w5,w2],[w32,w9,w0,w4,w1,w5],[w32,w9,w0,w4,w1,w5,w2],[w32,w3,w0,w4,w1,w5],[w32,w3,w0,w4,w1,w5,w2],[w105,w0,w4,w1,w13],[0x5f4c5f4c5f4c5f4c,w3,w0,w4,w1,w2],[0x5f5f00005f5f0000,w3,w0,w4,w1,w5,w2],[0x6666666666666666,w0,w4,w1,w2],[w71,w3,w0,w4,w1,w5],[w71,w3,w0,w4,w1,w5,w2],[w71,w3,w0,w1,w6],[w71,w3,w0,w1,w6,w2],[w14,w3,w0,w18,w4,w1,w2],[w14,w3,w0,w4,w1,w30,w2],[w14,w3,w69,w4,w1,w5,w2],[w14,w3,w15,w4,w1,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 265) (nx := s33_x_5) (decHints s33_P 2416 [0x60df1badb41df0e5,0xdf53f43f860df1b8,0xc2558c8c860df860,0x10020330522528c8,0x1c0f88030e17126e,0x88009d2ee5f8189d,0xc0f40b0b40e80e9d,0x1e89d9d02fe5fe5f,0x1bcbbb404ac5ad44,0xf0359b30302e2882,0xc1f063f0343d0f52,0xbf46bb60e40e6d0f,0x4bc1f0e44b4b4647,0x2e314b4b32f52f2e,0xe33e0330d3f600,0x3060e064f0db3c3c,0x304ac1e423305230,0x30490e45522cb74f,0x4b44b3110cbcb84f,0xf41df1108118063f,0x30e022cb77f94f49,0x8bf2c2c01e2a00e,0x20e073f20d3f022e,0xb0681e2d0f3d3d2e,0x34db077f83f034d,0xdb64fcedba5e087f,0x3d3d87f4edba4f5e,0x7bb1e70e43edb51f,0xf83f4b4b484f9bf7,0x5f1b0e494f4b4b12,0x2c1f3c6f7f0e30ed,0x2e1b1e3467f4773f,0xc33a4f373f08f305,0x30e1b001b02252f9,0x8f30e0336e033aaf,0xe3c83f00a4f0db1,0xe3c97f41f3c1e360,0xf5e0be5220e59e60,0xe23c3c0e00e2428,0x200fe1b47743e200,0x2e43e20e00e5ce,0x2e00e46e012211e4,0x11e6c0ee5f012233,0xe6ce5fe5f40b0b2e,0xdf772e10e611e612,0x2e80311e1b0e6260,0x6c336c021666c6c,0x40b0b41e8663e80e,0x89d9d02fe5fe5f6c,0x30ebeb2eb22eeb1e,0xbd2ecec5e2bdbd03,0x50102495249901e2,0xd0e170b0b724b052,0xac221e4c951df4c5,0xbaf5d4c121214f2e,0x24c4c4015525d5d,0xbb1e4b50e80e157f,0xe4c880e238f38fbb,0xec1e4b0eeb110e80,0x881e20e11e60e2ec,0x81e266af65995225,0x50e80e14420e4c3e,0x10f10fcccc4460f8,0x84c84c4c880e284c,0xcfc223e0c20c20c8,0xbd0e23bd3030bd0f,0x2bdbda7fbd0e2bd2,0x4c0e1bbbb218182e,0xc1ead0e10330adad,0xd1165fac022003e4,0x1e80e4c1103304ca,0xd8838f38f2e82e4c,0xe62254f6633080e6,0x207105e22e633bb1,0x4c0e121818dddd4e,0x72f0e1033072f72f,0x7fe3f200222e4c1e,0x3e64c72f1172f4c3,0xe41e4b44b40e20e9,0xb448f6311331523,0xbf6444b4b42e0b00,0xb7f0cd1c6f5f1e47,0xe0258f47f5f7447,0x6d6d5ecec9b501e5,0x6d6d1c1c6d521edc,0x47b4b4b05ecec58f,0xbbbcb461e4662f5f,0x11ebb664644e6b,0x1b14e768f06f4011,0x78f0e72e6011011b,0x126011001033042f,0x100170d0df468f1e,0x6c1f44b4b7424601,0x1100554abf88f24,0xdc9b5ebdc78f0110,0xedc8af8afecec92e,0x558af8afbbbb52f0,0xdf9b8af5522ec88f,0x2c2c03309b9bfc0,0x248f06fd0f4e2a11,0x22c0e2eb258f88f2,0xe6442220f0d0df1e,0x2e31551e2de69e42,0x21ebbf7e398f6336,0xf398fbbfbbf33200,0xe0bbfbbf1e933cb,0xdf0e3a8f3e34b4b,0xb0e07760e3cbf316,0xc4b4b3eec1e904b4,0xf4b4b0b7110011ee,0xeeb1103304bb5f16,0x21e72febebf1f1,0xfecec72f72f8b8b2,0x9b9b1e9eb126f116,0x7b0eeb10e072f72f,0x4e126f11ecec111e,0x9af1e22e6a1f1e67,0xe201fe64b4b25f4b,0xb8f3e63e80e271f1,0xb4bdbf1e206dd0df,0xbbd0df1e25e6b2f4,0x201fe64bed0df4b4,0x3e0c2e2524b5e61e,0x49424681140c25e6,0xf04e35e65e4ae65e,0x2e00e8b1b0e300da,0xe1b05c5c0e8b03,0x6c7d7e62f771e11e,0x220e81e6c8f68211,0x1e610e6599566588,0x87d7d80e691f91f,0xfe0b71df571df0e,0x22805febb2e6c0b0,0xfb1167d110e61e7d,0x1e6c8f691f21137d,0xe65995660e7d2efb,0xf36f0e610e60efb2,0xffb7d7dfb6691f36,0x61e7dfb1e0df4e0d,0x131166af1161fb1e,0xc1e1312e7dfbfb0e,0xb14136f1360df0e8,0x91f5e0df3e0df610,0xf0e67d2efb2e0df6,0xdf360df36f36f91,0xf66af1167d1efb36,0x1360df360df36f36,0x1360dffb4e7dfbfb,0xbf33443e00e3136f,0xe362f62f5bf62f5,0x6ebf2f0df3001e4,0xc001e3d8f32e036c,0xc30f6c56f0046f06,0xfc4f1e040b0b40e6,0xb1b34e011666f0e8,0xfb04e3fbf772e311,0x6004400e0b3e01fb,0xcf0b112e076f0db0,0x6303156f12022380,0x2c31efb2e00ea1e3,0xd3f3346f6c01cf2c,0xfb13376f66f3364f,0x1efb0e340f30cf1e,0x10fbfd8ffbfb8b8b,0xeb40df30b42cf0b1,0xb0b630e1fb13e6c4,0xefb2e6fb112e6c40,0x28f33dd0dfb8f330,0x663022f006c54f63,0xb0fbfb356f4cf3cf,0x1e1fb3e1fb06311f,0x8fa3ffb12e8c0b0b,0x1133000e3110bf,0xf7bb10b145e1fb11,0x71df3610140b45c,0x310130b413fb16cf,0x33e12e313311004e,0xee30e18b1dc2e131,0x8b2e6c0e3fb3e3fb,0xb30e8b33fb33dc8b,0xf6c39f0df3cf33ef,0x33efb00f76f66f46,0x6c3efb0e32cf35cf,0x1f8f3efb48f6c6cf,0xbb2e03efb18bed8b,0x38f0df0e322f33bb,0xc2f62f4cf339f0df,0xe0340b0b422f362f,0x1e79bf74af0df0b0,0xf3e1c4409f474774,0x7fcb1b419f741c86,0x1cf5f3c67b3733cf,0x1b0e31c1c08f0347,0x6f01c00e9b3e1c1e,0x1b1b001b01c1c009,0xc0031e3c30018f03,0x603c86f0096f01,0xb3371133c3c11f3c,0x70b0b4e731f77cf7,0xe456df2f6d4ed5f7,0xfc0e40029f44d7f1,0x7401efc553f0e5fc,0x4f439fb01df4786f,0x4faed5f02fe71b5b,0xdf514f14f4bf49f1,0xdf01c1c1e40e5d01,0xe559f59f55400301,0xb23f39f559f59f3,0xf0b770b0b2e7882e,0xe50e6d65f6d38ffa,0x4b4b3e4550e6d0,0x421e5ecec77ecb7f,0x7e1f49f69f040e3c,0xfa6fec00b0e3c0b4,0x9fcc8e10fece1f79,0xfb01df460df54e41,0xe510f10f37f39f10,0x8b0e5460df460df1,0xf8b0e9c59f59f20e,0xc69f9b009b059f59,0x1df9b59ffcfc1e5f,0x39cf8cf1e39b9bc0,0x1eb4f931df113223,0x4f37cf3396f1c0e0,0x4fb4f002c0e3b4fb,0xa6fb4fb4f58f69fb,0x33005e3b4fb4fa0f,0x91c933b6f31c0e36,0xc50dfae31e7b0e1c,0xe9b2e1c0e3b6f3e3,0x2ec50df9b1e39330,0x89f11331133005e3,0xf3c3c099f1e7b5e1,0xf660e03c3cfd3cac,0x11df0db0e06004e8,0xc3c601bcb1bcb005,0xf611df99f4071133,0x3c3c0c6ffd77411d,0x4e8f4e61e07474,0xb500711df0db0e06,0x31133c3c0601b51,0xe74774811dfc6f40,0x2fe362e31e5ae41,0x7145e11e01efb0e0,0x4f477114fb4e1001,0xe293f1e20afe611b,0x1e3c4743c3c47702,0xe20e00e24ebf2e0,0x423c40311333e200,0xfe1b1e01e21e0477,0x1e01e21e0208e202,0x1e20e00e53e29e1b,0x81812cbd7f044ac4,0x6f19f30449bcf110,0xf86f40e256f22cbd,0x20d6]) s33_cfg (s33_l_5) s33_n_5 rfl (by decide +kernel)
def s33_d_6_2 : List (List Nat) := [[w14,w3,w4,w1,w17,w5,w2],[w14,w3,w5,w6,w2],[w14,0xaaff0000aaff0000,w0,w4,w1,w2],[w14,w0,w20,w4,w1,w2],[w14,w20,w4,w1,w2],[w122,w3,w4,w1,w5,w2],[0x88aa888888aa8888,w3,w0,w18,w4,w1,w2],[w93,w3,w0,w4,w1,w2],[w112,w3,w4,w1,w5,w2],[w115,w3,w0,w4,w25,w1,w2],[w50,w3,w0,w4,w25,w1,w2],[w50,w0,w15,w4,w1,w13],[w50,w0,w104,w1,w2],[w84,w0,w4,w1,w5,w2],[w84,w0,w1,w6,w2],[0xaa22aa00aa22aa00,w3,w0,w4,w1,w43,w2],[0xaa80aa80aa80aa80,w0,w4,w1,w28,w2],[0xaa80aa80aa80aa80,w0,w4,w28,w2],[0xaa888888aa888888,w0,w4,w1,w120,w2],[w9,w3,w0,w4,w1,w17,w2],[w9,w3,w0,w5,w6,w2],[w9,w0,w69,w4,w1,w2],[w9,w0,w15,w4,w1,w2],[w9,w0,w4,w1,w17,w5,w2],[w9,w0,w4,w1,w17,w2],[w9,w0,w4,w1,w5,w2],[w9,w0,w4,w1,w5,w2,w34],[w9,w0,w4,w1,w5,w2,w13],[w9,w0,w4,w1,w5,w2,w26],[w9,w0,w4,w1,w5,w34],[w9,w0,w4,w1,w121,w2],[w9,w0,w1,w5,w6,w2],[w9,w0,w1,w6,w2],[w9,w0,w5,w6,w2],[0xaa88aaaaaa88aaaa,w0,w4,w1,w5,w2],[w109,w3,w0,w4,w1,w5,w2],[0xaa8aaa8aaa8aaa8a,w0,w4,w1,w5,w2],[0xaaa0aa00aaa0aa00,w3,w0,w4,w1,w30,w2],[w58,w3,w0,w5,w6,w2],[w92,w0,w4,w1,w5,w2],[w92,w0,w1,w6,w2],[0xaaaaaa88aaaaaa88,w0,w4,w1,w5,w2],[w3,w78,w0,w4,w1,w5,w2],[w3,w126,w0,w4,w1,w5,w2],[w3,0xbb33aa00bb33aa00,w0,w4,w1,w2],[w3,w127,w0,w4,w1,w5,w2],[w3,w127,w0,w1,w6,w2],[w3,w21,w20,w4,w1,w2],[w3,0xc0f0c0c0c0f0c0c0,w0,w18,w1,w2],[w3,w57,w0,w76,w1,w2],[w3,w57,w0,w4,w17,w5,w2],[w3,0xcc00ccc0cc00ccc0,w0,w4,w1,w75,w2],[w3,w83,w0,w18,w4,w1,w2],[w3,w83,w4,w1,w5,w2],[w3,0xcc00fcf0cc00fcf0,w0,w4,w1,w2],[w3,0xccc0cc00ccc0cc00,w0,w4,w1,w30,w2],[w3,w124,w4,w1,w5,w2],[w3,w119,w4,w1,w5,w2],[w3,w0,w123,w1,w6,w2],[w3,w0,w100,w4,w1,w5,w2],[w3,w0,0xcceecceecceeccee,w15,w4,w1,w2],[w3,w0,w67,w33,w4,w1,w2],[w3,w0,0xccff0000ccff0000,w4,w1,w26],[w3,w0,w18,w4,w1,w5,w2],[w3,w0,w18,w4,w1,w2],[w3,w0,w18,w4,w1,w13],[w3,w0,w18,w1,w6,w2],[w3,w0,w138,w20,w4,w1,w2],[w3,w0,0xd5c0d5c0d5c0d5c0,w4,w1,w2],[w3,w0,w81,w4,w1,w5,w2],[w3,w0,w107,w4,w1,w5,w2],[w3,w0,w107,w1,w6,w2],[w3,w0,w70,w4,w1,w5,w2],[w3,w0,w70,w1,w6,w2],[w3,w0,w106,w15,w4,w1,w2],[w3,w0,0xeeee0000eeee0000,w1,w6,w2],[w3,w0,w125,w1,w6,w2],[w3,w0,w33,w5,w6,w2],[w3,w0,w15,w4,w1,w5,w13],[w3,w0,w104,w1,w5,w2],[w3,w0,w76,w1,w5,w2],[w3,w0,0xf0f0f0c0f0f0f0c0,w1,w5,w2],[w3,w0,w4,w131,w1,w2],[w3,w0,w4,0xf2f22222f2f22222,w1,w2],[w3,w0,w4,0xf3f03300f3f03300,w1,w2],[w3,w0,w4,0xf8f88888f8f88888,w1,w2],[w3,w0,w4,0xfaf0aa00faf0aa00,w1,w2],[w3,w0,w4,w114,w25,w1,w2],[w3,w0,w4,0xfcf0cc00fcf0cc00,w1,w2],[w3,w0,w4,w25,w1,w5,w2],[w3,w0,w4,w25,w1,w95,w2],[w3,w0,w4,w25,w1,w13],[w3,w0,w4,w1,0xff0cffccff0cffcc,w2],[w3,w0,w4,w1,w86,w5,w2],[w3,w0,w4,w1,w86,w56],[w3,w0,w4,w1,0xff33aa22ff33aa22,w2],[w3,w0,w4,w1,0xff33cc00ff33cc00,w2],[w3,w0,w4,w1,w43,w2],[w3,w0,w4,w1,w43,w13],[w3,w0,w4,w1,0xff33ff22ff33ff22,w2],[w3,w0,w4,w1,0xff44ffccff44ffcc,w2],[w3,w0,w4,w1,0xff4cff4cff4cff4c,w2],[w3,w0,w4,w1,0xff88ffccff88ffcc,w2],[w3,w0,w4,w1,0xff8cff8cff8cff8c,w2],[w3,w0,w4,w1,w17,w5,w2],[w3,w0,w4,w1,w17,w5,w26],[w3,w0,w4,w1,w17,w26],[w3,w0,w4,w1,w17,w56],[w3,w0,w4,w1,w17,w87],[w3,w0,w4,w1,0xffcc0f0cffcc0f0c,w2],[w3,w0,w4,w1,w133,w5,w2],[w3,w0,w4,w1,w133,w2],[w3,w0,w4,w1,0xffcc5544ffcc5544,w5,w2],[w3,w0,w4,w1,w40,w5,w2],[w3,w0,w4,w1,w40,w2],[w3,w0,w4,w1,w68,w2],[w3,w0,w4,w1,0xffccff0cffccff0c,w2],[w3,w0,w4,w1,0xffccff44ffccff44,w2],[w3,w0,w4,w1,0xffccff88ffccff88,w2],[w3,w0,w4,w1,w5,0xffcf0000ffcf0000,w2],[w3,w0,w4,w1,w5,0xffdd0000ffdd0000,w2],[w3,w0,w4,w1,w5,w135,w2],[w3,w0,w4,w1,w5,w59],[w3,w0,w4,w1,w5,w34],[w3,w0,w4,w1,0xffccfffcffccfffc,w2],[w3,w0,w4,w1,0xffecffecffecffec,w2],[w3,w0,w4,w1,w30,w13],[w3,w0,w4,w1,w95,w2],[w3,w0,w4,w75,w5,w2],[w3,w0,w4,w128,w5,w2],[w3,w0,w4,w43,w5,w2],[w3,w0,w4,0xff50ff50ff50ff50,w5,w2],[w3,w0,w4,0xffa0ffa0ffa0ffa0,w5,w2],[w3,w0,w4,w51,w28,w2],[w3,w0,w4,w28,0xffeaffeaffeaffea,w2],[w3,w0,w4,w5,w30,w2],[w3,w0,w1,w102,w6,w2],[w3,w0,w1,0xff0faa0aff0faa0a,w2],[w3,w0,w1,0xff0fcc0cff0fcc0c,w2],[w3,w0,w1,w86,w6,w2],[w3,w0,w1,w43,w6,w2],[w3,w0,w1,w17,w5,w6,w2],[w3,w0,w1,w17,w6,w2],[w3,w0,w1,w68,w6,w2],[w3,w0,w1,w5,w6,w2,w26],[w3,w0,w1,w31,w2],[w3,w0,w1,w36,w2],[w3,w0,w1,w89,w2],[w3,w0,w1,w37,w2],[w3,w0,w1,w6,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_2 : LevelN true s33_T 6 s33_d_6_2 := levelStep_fast (nl := 265) (nx := s33_x_5) (decHints s33_P 2451 [0x6feedb32e0a9f430,0xda9f1edb96f8edb4,0xe0b03e221f3d3,0x2e36e0440b02e0b,0x2e6c0e00b571df0b,0x300440040b0b60e0,0xb0bb71df0b8e00e,0x41e0c0f6c6cb9f00,0x440b0b43e040b0b,0xe30e2332e63e30e,0x1bcb29f044ac3442,0x255d11df1e4002e4,0xdf43e048e0122d1f,0x30e62e32e63e0201,0x1df044233e10e23,0x490e0df0e6f05273,0xccf6ebbc9f7ccf30,0x31ebb441ebb1bcb4,0x4febb1ec40df01fe,0xf1100111e0415e00,0x2fe1b1ebb5e1e7,0x53ebb1e1b0e0e7f0,0x4b0444b33e1b0e05,0xf00f0e19e6314e6,0xe8c1e1012ec40df0,0xdf1560df1960df0,0x102fe6fb9e617196,0xf4ec40df00f00f1,0xe01560df1960df0,0xfcb1bcb00443e033,0x303046640e0a5fa5,0xe30e5c2e0303047b,0xf02cc61df2c3edb1,0xe5c0e0711df811d,0x1076f66f0115c5c0,0xb007cfdbf6fdbdb1,0x63e18c0606ecb3ed,0x5e78c12e8c770e16,0x1b4e11b116a21df6,0x117d9f40e177111b,0x6411dfe9f3007f0,0xb135ff9f68fdcf06,0x30e02e1060111b11,0x5e100f1100111e03,0xdf699f0b0171a3f,0xf77e9f108c1ecf3d,0x8f6c6f3317707ff0,0x7f50f7108c1f6fa,0x8c1fcfb11df04177,0x1e01e610107dcf10,0x60e060099f00bc4f,0xb00731df0db4d0df,0x7af921df1bcb1bc,0xf0f77f21df55f06,0x1131df3e13e00bf3,0x2e011e010334e037,0x19c1f9f2e10103e1,0xe000f0004fe1b0e,0x78f9c9c2e260df,0x5c5c003e1b1e01b,0x3e00ffb76f66f5c,0xdf611df0731dfecf,0xfcf5c3e00f0e0511,0xf1d9f3e00f06f5c,0x11e0335e03e00f1b,0x7145e1831df11001,0x931df33c3c00e301,0x111e0335e0f3f7,0x411817155e100f11,0xc40cbb31df1e1484,0xb8baf0df008b15e5,0x5c0cf5c5c1e032ed,0x3edb0e02c2cdbdb,0xdb7b60e061e0335e,0x7b601b91b90017f0,0xe017f0004fe1b1e,0x1b1e09001e9b1e1b,0x1100111e0335e03e,0xd8f31e7b5e1041df,0x470b41cf01103fbf,0xeeb12217e6db9114,0x42011446ebeb1e66,0xe21e31e233221e37,0xdfb40df2e620e57,0x1e8c8f86886866b4,0x89d889d0e840b0b6,0xdff60dfcbf60dfcb,0xfc41df5adad55241,0xc115d55111e5e41d,0x20e80f6e4bf21e54,0x5d5d2112e4b4c255,0x14c8118bb6dbf70f,0x21e5260f260f0e,0xd4b3030442e121e1,0x80e22e82e60f6e26,0xf0e14c811880e6d,0xe36330e632e6226,0x1007720e32e20e32,0x95c5c9e1b73e121e,0xe1b023321e1b1e09,0x6367520110100b70,0xb442250033030211,0xc0e421e4acac4bbb,0xc41bf00ac50c0ca,0xe4ac4c5f00e12211,0x443e0c1ead3e5115,0x41ebb0e474f40c0c,0x43f95241df1efc1e,0xcadad30303efc0e9,0x50c12bf1c5f11fcf,0xfad27f1e0cbdbd05,0xbd0e52202eada41d,0x29d2e81b9fadadbd,0xdf661e7d4e61806,0x4e7d2e865e80e6b4,0x233687d88477466,0xbf7334340e021e31,0x33edc0e03edc0478,0xe1b0e0559c08bf32,0x636333c1b500503,0xe9c330e9c8cf1e31,0x39c3950df950df32,0xf1e355339cf38cf3,0x50df0e52201e950d,0xe6f6c9f031950df9,0x6d6d55332e5c2116,0x6d1e38b36e5c2edc,0xe00e8b0e08b0e53e,0x50e5c002e8b5c5c1,0x1e8b1e1b1e00e8b0,0xe5c32234e5c0e1b0,0x35c1e2011a220e00,0x851df4783f1e235c,0xf895f95f595f40af,0x3114e3712e34351d,0xc1e7b5e1a61df113,0x9f7b0b10b11710e3,0xe11af115d5d0e124,0xb11710e3c2e7b556,0x5d0e14b79f7b0b10,0x2e7b556e11af115d,0x16e2701df3bf3030,0xcb2e1b7e40e28e15,0xf3030ecc1e4011cb,0x80e4c21184c10f10,0x4e81e4c0e84c4c0e,0x74e209f2e473e422,0xb744e20111ecb23e,0x1e71ecb2e6f28aec,0xdf15d525e84e41e8,0xf10f3030ecc0551,0x1e60f8824b4bae21,0x1025214a21df4e8,0x8c14c4e31df94011,0x484f49201551df25,0x4b6e94b990e4ccf4,0x9945f0af0e9170df,0x617145e16e2313e6,0x1221e44b40110124,0x1df2121337e6145e,0x2eb200fe63e34b25,0xe13e4b3e424eeb1e,0x440e4b0eec4b4e45,0x1e35e455ecec1e4b,0x315e01e4b5e13e4b,0x2316e01e0b5e16e2,0x35e617140e24e16e,0xe60e31e75e15e20e,0xa3f17145e15e2332,0x61df4dcf11770f4,0x2af441e7b4411711,0x5f1337b417b7b2e5,0xb0b145e1161df11b,0xe1261df0e1b5f110,0x11004f115f0e1551,0x2e6d1e7b4e102023,0x4d0e29e60e20eaf6,0x1df40301e7b5e24d,0x1df0e307f097f036,0x367f333f7b032346,0x7b02e7b1e3007f0e,0x7b351df212133abf,0xe67b33f2e7b0e31e,0x4e10e27e6be50e27,0x16e2446e01e7b0e2,0x5e2332e60e33e45e,0x70f4031df1e7b5e1,0x61df400e170e70f5,0xf3131df110b0b345,0x6e01e6117704661d,0xe00e27b00b2f0df,0x27b7b1e2000e27b2,0xbc4f6e01e63e7b2,0xf0db7b60e06007b0,0x7b7b1b91b900c61d,0x7b313110103e7b60,0x315e03e7b7e14c6d,0x4494f417143e11e0,0x91e4b31df441e10f,0xaf10f851df070df,0x2e9b1e910f10fe3f,0x1010488481e10f44,0x14c8c139f0af3131,0x3c3c2711224e152e,0x10e80e12faf7b1e1,0x12e073e12e7b2e12,0x3f4b2001e1001100,0x2e12e4bb7f4b116,0x110e36edb1140e1,0x16e02333e12110,0xe8c2e12110011,0xc4e13e610e616711,0x1610e619152e60e8,0x19150e8c4e13e6fb,0xdf4140e8c177fd6f,0xe12888c1b01df851,0x441122112c2c1126,0x13110108b115c1e1,0xb9b1024e9b119e23,0x1dae8ae902fe3229,0x95e81e95e8bc1dbc,0x2dcdc2230306e86e,0xeb15e21122eeb5e,0x11ebeb1ecec11311,0xe10021e12e5ebeb,0x190e1024d4ddcf9f,0x20e4d0e70f30301,0xdf511e50252552af,0xdc115c4e6d0e5161,0x2e12c10e59e23110,0xc0c308b9c0e1005,0xb51df101092af101,0x30ed4f5e3aaf1e31,0xdf0e33af333e9b1e,0x9bf4f61ff51df641,0x4f5e31e9bfc0df2e,0xb9c29c8b20e1b0ed,0x9c8ba31df9c8b9c8,0xf0e9b8b8bbf0df8b,0x5d24afb51df2c01d,0xb22caf80f80f2a7f,0x280f80f2e9b995e9,0x1df7e3d31df8e30e,0xbd2f11741df0e3a6,0xbc51df50e31e51e9,0x8b19c8b9c8b9c1e9,0x8b11c31df9c8b8b1,0x1df0e9b8b8bcf0df,0xdfbaf5d11af15dd0,0xb2e51e9b05f11841,0x3e21e9bd51df2e9,0x1e020ce29b3e1b8e,0x2e9be51df9b22]) s33_cfg (s33_l_5) s33_n_5 rfl (by decide +kernel)
def s33_d_6_3 : List (List Nat) := [[w3,w0,w102,w6,w2],[w3,w0,0xff44ff44ff44ff44,w6,w2],[w3,w0,w129,w6,w2],[w3,w0,0xffaaff00ffaaff00,w6,w2],[w3,w0,w51,w5,w6,w2],[w3,w0,w17,w5,w6,w2],[w3,w0,w68,w6,w2],[w3,w0,w5,w121,w6,w2],[w3,w0,w5,w6,w2,w13],[w3,w0,w5,w6,w2,w26],[w3,w0,w5,w6,w2,w56],[w3,w0,w5,w6,w2,w87],[w3,w18,w4,w1,w5,w2],[w3,w138,w20,w4,w1,w2],[w3,w81,w4,w1,w5,w2],[w3,w70,w4,w1,w5,w2],[0xaabaaabaaabaaaba,w0,w4,w1,w5,w2],[0xaabbaaaaaabbaaaa,w0,w4,w1,w5,w2],[w74,w0,w4,w1,w5,w2],[w74,w0,w1,w6,w2],[w0,w38,w4,w1,w2],[w0,w106,w4,w1,w2,w13],[w0,w136,w4,w1,w2],[w0,w27,w4,w1,w68,w2],[w0,w27,w4,w1,w5,w2],[w0,w27,w4,w1,w26],[w0,w27,w1,w6,w2],[w0,w33,w4,w1,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_3 : LevelN true s33_T 6 s33_d_6_3 := levelStep_fast (nl := 265) (nx := s33_x_5) (decHints s33_P 584 [0x3e2bb8b11bb5c1e2,0x2e22e9b02fe21e9b,0xe300fe23e32e2ae3,0x2fe22e1bce03e21,0x8b0002fe1b3e21e0,0x8b1e02e8b1e1b00e,0x30e00e14e02e1b3e,0xe10305e101e12e03,0xf303087fa9f118b1,0xd02a270f70ff8fd9,0xdf061df70f70f4d4,0x55111e70f2c2c0d0,0xf70f12c261df2c1,0xedc3e2dc115c1e27,0x2e2552c1502fe21,0xe12e011fb330e10e,0xe12c1661df1e18b4,0x5f3f6fa4f73f0e30,0xf95f1e30e2c095f9,0x398f3323288f2c95,0xc461dfe2f2c99cbf,0x2333af30e95f12c2,0xc226cffcf3d20023,0xc32c2c17f2c069f2,0x22c22c2e20c2b6f2,0xc0e2101a2c061df2,0x311002e22c2c4af2,0x2110e311033118b1,0xdf50e126f116f0e1,0x3d3d007e121e1161,0x10a6f2c118b18b11,0xc0c89f1311041df,0xdf2c0e126f116f11,0x1e11af3e12c2c261,0x8c1fcfc11002c2c2,0x12bf1e1004110c0c,0x40dfb9f30301142e,0x81e9d8802fb40dfb,0xd0e840b0b41e8c8f,0x3111e3110089d889,0xc334e3c3e1db112e,0x60df1e30e3c03c3,0x3000e34460e39cf3,0x9145e1fb1133114e,0xf1133114e3000e31,0x64e310b145e1171d,0x5e16bf1100114e36,0x71dfa40df7e31ebb,0xe36bf3e32ea40df2,0xbb553ebb1ea40df0,0x2e1c1e72ea40df3e,0xf2e7024f1c18ff7f,0x47fcd08f1b0be77b,0xe61e075f6e79bf40,0xf0e31e6440e60e33,0xaf1b00afe64ebbc9,0xe2be65e4003f5bfd,0x2337e60e32e6be50,0xbbe247743e2330e,0xe26e0b22b1f1e2ce,0x1e323e32e22e302f,0xf1e24e0b06fe63e2,0x6e0b2213]) s33_cfg (s33_l_5) s33_n_5 rfl (by decide +kernel)
def s33_d_6 : List (List Nat) := (s33_d_6_0 ++ (s33_d_6_1 ++ (s33_d_6_2 ++ s33_d_6_3)))
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append s33_l_6_0 (LevelN_append s33_l_6_1 (LevelN_append s33_l_6_2 s33_l_6_3)))
def s33_x_6 := toC16 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6 : 478 = s33_d_6.length := by decide +kernel
def s33_d_7_0 : List (List Nat) := [[w45,w7,w3,w0,w1,w2],[w45,w55,w0,w4,w1,w2],[w45,w3,w0,w4,w1,w5,w2],[w45,w3,w0,w1,w6,w2],[w45,w0,w33,w4,w1,w2],[w62,w7,w3,w0,w1,w2],[w62,w23,w3,w0,w4,w1,w2],[w62,w10,w3,w0,w4,w1],[w62,w3,w0,w4,w1,w5,w2],[w62,w3,w0,w1,w6,w2],[w61,w16,w3,w0,w4,w1,w2],[w61,w23,w3,w0,w4,w1,w2],[w61,w8,w3,w0,w4,w1],[w61,w3,w57,w0,w4,w1,w2],[w61,w3,w0,w4,w118,w1],[w61,w3,w0,w4,w1,w5,w2],[0xff000000ff00,w3,w0,w15,w4,w1],[w53,w3,w0,w4,w1,w5,w2],[w103,w3,w0,w4,w1,w5,w2],[w63,w3,w0,w4,w1,w5,w2],[w24,w3,w0,w4,w1,w5,w2],[w24,w3,w0,w4,w1,w2],[w42,w7,w3,w0,w4,w1,w2],[w42,w7,w3,w0,w1,w2],[w42,w29,w3,w0,w4,w1,w2],[w42,w22,w3,w0,w4,w1,w2],[w42,w10,w3,w0,w4,w1,w2],[w42,w3,w0,w15,w4,w1,w2],[w42,w3,w0,w4,w1,w5,w2],[w42,w3,w0,w1,w6,w2],[0xcc000000cc0000,w3,w0,w4,w1,w2],[w16,w7,w3,w0,w4,w1,w2],[w16,w7,w3,w0,w1,w2],[w16,w29,w3,w0,w4,w1,w2],[w16,w12,w3,w4,w1,w2],[w16,w23,w3,w0,w4,w2],[w16,w10,w3,w0,w4,w1,w2],[w16,w80,w3,w0,w4,w1,w2],[w16,w8,w3,w0,w4,w1,w2],[w16,w14,w3,w4,w1,w2],[w16,w3,w0,w15,w4,w1,w2],[w16,w3,w0,w4,w1,w86,w2],[w16,w3,w0,w4,w1,w51,w2],[w16,w3,w0,w4,w1,w5,w2],[w16,w3,w0,w4,w1,w2],[w16,w3,w0,w4,w1,w2,0xffff00ccffff00cc],[w16,w3,w0,w4,w1,w2,w13],[w16,w3,w0,w4,w1,w2,w26],[w16,w3,w0,w4,w1,w2,w56],[w16,w3,w0,w4,w5,w2],[w16,w3,w0,w1,w6,w2],[0xcccccc00cccccc,w3,w0,w4,w1,w2],[0xee00ee00ee00ee,w3,w0,w4,w1,w2],[w7,w29,w3,w0,w1,w2],[w7,w12,w3,w0,w4,w1,w2],[w7,w12,w3,w0,w1,w2],[w7,w10,w3,w0,w1,w2],[w7,w35,w3,w0,w4,w1,w2],[w7,w35,w3,w0,w1,w2],[w7,w8,w3,w0,w1,w2],[w7,w14,w3,w0,w4,w1,w2],[w7,w14,w3,w0,w1,w2],[w7,0xaa0aaa0aaa0aaa0a,w3,w0,w1,w2],[w7,w58,w3,w0,w1,w2],[w7,w3,0xaafaaafaaafaaafa,w0,w1,w2],[w7,w3,0xcc0ccc0ccc0ccc0c,w0,w1,w2],[w7,w3,w19,w0,w1,w2],[w7,w3,w0,w67,w1,w2],[w7,w3,w0,w33,w4,w1,w2],[w7,w3,w0,w33,w1,w2],[w7,w3,w0,w4,w1,w51,w2],[w7,w3,w0,w4,w1,w5,w2],[w7,w3,w0,w1,w101,w2],[w7,w3,w0,w1,w51,w2],[w7,w3,w0,w1,w5,w2],[w7,w3,w0,w1,w2],[w7,w3,w0,w1,w2,0xffff00f0ffff00f0],[w7,w3,w0,w1,w2,w13],[w7,w3,w0,w1,w2,w26],[w7,w3,w0,w1,w2,w56],[0xf0f0f000f0f0f0,w3,w0,w1,w2],[w29,w12,w3,w0,w4,w1,w2],[w29,w8,w3,w0,w4,w1],[w29,w14,w3,w0,w4,w1,w2],[w29,w84,w0,w4,w1,w2],[w29,w3,w83,w0,w4,w1,w2],[w29,w3,w0,w18,w4,w1,w2],[w29,w3,w0,w4,w1,w5,w2],[w29,w3,w0,w4,w1,w2],[w29,w3,w0,w4,w1,w13],[w29,w3,w0,w1,w6,w2],[w29,w74,w0,w4,w1,w2],[0xff00aa00ff00aa,w3,w0,w4,w1,w2],[w39,w3,w0,w4,w1,w2],[w73,w3,w0,w4,w1,w2],[0xccc0ccc0ccc0ccc,w3,w0,w4,w1,w2],[0xfff00000fff0000,w3,w0,w4,w1,w2],[w12,w22,w3,w0,w4,w1,w2],[w12,w10,w3,w0,w4,w1,w2],[w12,w35,w0,w4,w1,w2],[w12,w3,w0,w15,w4,w1,w2],[w12,w3,w0,w4,w1,w5,w2],[w12,w3,w0,w1,w6,w2],[w12,w3,w4,w1,w5,w2],[w12,w0,w4,w1,w2,w13],[w52,w19,w0,w4,w1,w2],[w52,w0,w4,w1,w2],[w22,w23,w3,w0,w4,w1,w2],[w22,w55,w3,w0,w4,w1,w2],[w22,w50,w3,w0,w4,w1,w2],[w22,w3,w0,w33,w4,w1,w2],[w22,w3,w0,w4,w1,w51,w2],[w22,w3,w0,w4,w1,w5,w2],[0x30f030f030f030f0,w3,w0,w1,w2],[w23,w10,w3,w0,w4,w1,w2],[w23,w3,w21,w0,w4,w1,w2],[w23,w3,w19,w0,w4,w1,w2],[w23,w3,w0,w15,w4,w1,w2],[w23,w3,w0,w4,w1,w2,w26],[w23,w3,w0,w6,w2],[0x3300ff003300ff00,w3,w19,w0,w4,w1,w2],[0x3322332233223322,w3,w0,w4,w1,w2],[w10,w8,w3,w0,w4,w1],[w10,w14,w3,w0,w4,w1,w2],[w10,w50,w3,w0,w4,w1,w2],[w10,w3,w57,w0,w4,w1,w2],[w10,w3,0xcc00ff00cc00ff00,w0,w4,w1,w2],[w10,w3,w19,w0,w4,w1],[w10,w3,w0,w4,w1,w43,w2],[w10,w3,w0,w4,w1,w5,w2],[w10,w3,w0,w4,w1,w2],[w10,w3,w0,w4,w1,w13],[w10,w3,w0,w1,w6,w2],[w54,w3,w0,w4,w1,w2],[w46,w3,w0,w4,w1,w2],[0x33ff000033ff0000,w3,w0,w4,w1,w2],[w82,w3,w0,w4,w2],[w49,w3,w0,w4,w1,w2],[w35,w50,w0,w4,w1,w2],[w35,w58,w0,w4,w1,w2],[w35,w3,w0,w4,w1,w5,w2],[w35,w3,w0,w1,w6,w2],[0x4444cccc4444cccc,w3,w0,w4,w1,w2],[0x44cc44cc44cc44cc,w3,w0,w4,w1,w2],[0x4c4c4c4c4c4c4c4c,w3,w0,w4,w1,w2],[w80,w50,w0,w4,w1,w2],[w80,w3,w0,w4,w1,w5,w2],[0x50f050f050f050f0,w3,w0,w1,w2],[w55,w14,w0,w4,w1,w2],[w55,w79,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7_0 : LevelN true s33_T 7 s33_d_7_0 := levelStep_fast (nl := 478) (nx := s33_x_6) (decHints s33_P 5567 [0xe0df0e056f1e07e9,0x40f001e50ae97e07,0x445e05e91e05ce0,0xb01fb0f5e0b2e41e,0xb36f1b1b643e09e0,0x415e01224e604feb,0xe01e6334012df1e0,0xe06007b0e0420f6,0xb601b51b500ed0db,0x20e0ad1df3e01e7,0xbbe061f0034e1b8e,0x1e1b0e0ed009b4e1,0xe63e1b1e09001e9b,0x5fe6447e6c42df6,0xff50df61f1b04e4,0xe5093238e95e404,0xe52ae900e93cf902,0xf22ebc0dbc2e0d1,0xdd22e990f2e9dd23,0x20edd1e24e6a31df,0x2292dd3e2dd1e60c,0xd0e2ac2e2dd21eac,0x6220afd31df22ddd,0x4b44b40e20e902fe,0xe6290f1e201fe64b,0x2dfe02df20111e24,0xe20bc2f5e67b2f0,0x230f0e27b0e20edd,0xe200e230e21e7b4e,0xa01e2632df822df4,0x8b5c8b5c1e29b7e2,0xb9929bde21e9b3e2,0xe2511a4f115e22e9,0x744224e11e203300,0xdf25520e70e14e2,0x123e10e4b51f4bd6,0x1e4c831df84c0e81,0xe4c24c07f20330e0,0xe17444e8131df81,0x8f2eac225881eb3f,0xe82e4cb3f0e82123,0xf0e52e7181df8e70,0xf3e7ded5f2e5681d,0x38f51f41f38faed5,0x3305582f82f538f,0x4b4b6d1df4b4b0e2,0xb2743e80e60f4e25,0x82522abab2e238f4,0x8820e60f2e81e4b8,0x80b3e547471e8de5,0xdf20330ae8ab05fe,0xe1022df2e121bd1,0x11511c12df11511a,0x411710e3c21d02df,0x11880e1241f7b0b1,0x2e7b552e17b6e1ab,0x7474e8ab9e90e477,0x94e85e93e81e92e4,0x2212aa203307e81e,0xc114802df7b01101,0xb31f0b70b7a0f0e3,0x11f7b0edd4bdd4b0,0xf985fb2f21ffd85f,0x7b114b4b1185f985,0x9b1df00f1f7b11e,0x7b0311122df3e133,0x50f14e0812df7b,0x1f3f5e133f110011,0x1df013642df31017,0x7b7b11e21e10e84c,0x2f1cbe2f15f712df,0xe12ab104f125f111,0xab0e151e1ab11880,0x13742df310191522,0x42dffd1df12c1df0,0x2df1711222df3e12,0x132f134f22f81f80,0xe142ff2f71f4141,0x11446e135f11ebeb,0x46b2e45b2e4f1f7b,0x2df4e50e40e1df4,0x11eb1e500fe40e51,0xe81e08e593f3e5eb,0x32e80e0330302e32,0xe81860e03e30302e,0x1b1e18815e047712,0x2e300330e081810e,0x30033002e3003300,0x81811b1b8818103e,0xe0b1f1d1d0d01fe0,0xe130301e30e00e35,0x144f60e0334e4335,0xe60111e014e04e16,0x993e14e6551e6221,0xe64772e10e611e65,0x1e6341e611660e10,0xe3b60e45224e644,0x42e60110188165e4,0x1df0e7b1f13f662e,0x1441e73110e427cd,0x16e40e92e170e151,0x44e11b11657f2e41,0x3300331e011e40e1,0x30330e00e3005e1,0xf1100111e32e05e3,0x333e01714105e123,0xae300337e1b2e300,0x1e1b0e023f006e1b,0x1e01b0013f9c9c5c,0xe26b2e65b2e63e1b,0xe5de2ee422312dfa,0xe03305112e81e27,0x5990e15223e8522,0xb4b2e11e28211033,0x21e13e211220e084,0x300511e85221210e,0x975f52ae1f12e01e,0x1882033051a0df92,0xe300300818122882,0xf2aa0e1f10e30302,0x3b112111ea45f255,0xb5e10e0330411211,0xe61383f3104410e3,0x4e1221194f64f10,0xce6a112ea10e30e,0x2d1f6e053fce0de6,0x51dfa221e02d60df,0x62ea3e2a21e0ee29,0xe64b2af4b2e202fe,0xb1e60e4b227f1e23,0xbeb6e601101e24b4,0x1e21b31e245f21e4,0x3477114e26b664e3,0x4b4b4e11e2aaf21e,0x31e61e32e12e3d3f,0x63651b1b65e31e67,0xe673f61e34460e76,0xe6d0f6002e312231,0x1f52f336601e6330,0xfe6000fe6a1e2335,0x1e23e0d0f04fe000,0x2f1df13e274421e0,0xe1ab0e2522442211,0x11030d1f24420e92,0x1225e16e252f63f2,0xdf1df1e24e61e121,0xeb9e60e4b0e274b2,0x103e21a0df3e2eb,0x3e305e12e02e32e1,0x61e0666e047760e0,0x3e630302e12e00e,0x19e6df1df7b7b2e2,0x2e1e1f11e27eaa1f,0xe2be614b184f1a1a,0xafe640e270e2a4,0xe24e61ea1e2aa5e2,0xc8e640e4b3e27b1,0x4b77f4b0e275f4e2,0x2e30e1010110e24b,0x7663651b1b600766,0x1df362e31e64460e,0xe36633653f60e3ff,0x63f3343f35e60661,0x3e32323387f314b,0x2df3e4b7b1e24e60,0xe4bc1f4b6e64b00,0x74f4b255f23e4b0c,0x3302210100e24b4b,0xef1df410e75e10e0,0x102df11211711211,0x1212aa1331103300,0x10e4b4e17af4b4b1,0xc0f01fe6aace2001,0xe214b167f9e2a7e6,0x8e2abab222e00e30,0xe301e2b22df0e29b,0xe201e20e30303e22,0xa5e2be63e21ea2a8,0x9fe640e270e22e,0x1ea1e2aa0e2552e2,0x33662e3663301fe6,0xb13e3be603fe366,0x7e5a00fe50e3440b,0xf0e5dbf050334cf3,0x1ea554e0df0e566,0xe51ea0e53302e303,0x24e05018080e0506,0x477422002cb511df,0xe0551e0821e030e0,0x7fc7f1e020e05992,0x2e1b0e0cb1b1bcbc,0xe05080e01b1d1dcb,0xb1b1b00dcbcafcb3,0xe31e01df4f1d1dc,0xe054f3e050e096e0,0x9af1d1d0d6e037f3,0xe534e58d00fe51e0,0x500e5eaf0e595500,0x2deb2d9af2dd2f0e,0xb52d2df5f0e2db1f,0x590f2e5eb45f48fe,0xdf5e35218280e22e,0x77422000e20e6760,0x521e382330e20e34,0x5bf3e320e35992e3,0x2bc22d2e201e25bf,0xabf278f4e35380e3,0x2dbcbc2d1e2760df,0x50e396e30e01e32d,0x25e306f4e354f3e3,0xfe50e32d2dbcbc,0xdf0e376f1e35e53,0x5be34d0df007e3dd,0xe01e32e5a8f551e3,0x5bcbcb1e05018080,0x477422001e20e05b,0x521e082000e20e0,0xd4e00e205500e93e,0x2cb2cb2e20e01e2c,0xe0bd0df1e05080e0,0x1d1dcb1e2cb16f20,0xf97e00e31e01d26f,0xe0b8f00b5f51e05c,0x2f1d1d23e04d0dfc,0x2e2b04e2b6e81e0d,0xd0df0e00cf1e00e8,0xcbf500996cf99e00,0x52e00e95e078f2e0,0x3e5000fe50e05599,0xe0fc0df0e02cf1e0,0xe02e53e006f2e037,0xdf0e3de83e2b5e51,0xe3ed0df339be3bd0,0x53e390e358e305f0,0xb20e2bae80e35599,0x82e0d320831e82e2,0x550e98e81e59950e,0xfe50e8559923e8,0x3f5058f0df534e52,0x22e2d0d2d2e0d55e,0x20e500e5c4f0e595,0xb6e5acf54d25e0df,0xf16f1e5b3f4e87e2,0xe832e808abfcaf46,0xe859953e81e59951,0xd1df21e33e81e956,0x6683e366125afd,0xf50df6e320477422,0x31e5afe0fe0f0d00,0xee0f339354e3821e,0x6f0d1e32dbcbc2d2,0xf382e350d0d5af4,0x8f002dbcbc2de0fe,0xe30e03340fae300b,0xe356e32dbcbc0d0,0x3003e81860e08e39,0x18817e047710e03e,0x3e3003ec3f00330,0x33030300881810e,0x3eab4e23e8118811,0xdf103030e087b7b1,0x12188188f13110e0,0x511e8513eab0e00e,0x2e51915288181811,0x4f2d26f5ae81e588,0x94e82e51e94e82df,0x18102e35ae85e51e,0x101e30e0c3fc3f88,0xbc2d01e307fe0818,0x330300337e02dbc,0x181510eab0e81881,0x2e3003008181815,0x300332e0df1e0df0,0xea330303d0df7bf3,0xff8f5e0df2eae1f0,0xdf1eae1faa48f30,0xa7e2b519b2f9152f,0xea330302e30301e5,0xd5e5ae80ea559950,0x1e84e51e8bc1dbc1,0xae80e51e84e51e83,0xdf4e92b6e939e955,0x33e96e337f1e3922,0xf2e9e8f9f5f2e93e,0x59b7e9007e32e958,0xc1da22df4e92b93e,0x90ebc1dbc0cbc1db,0x2e93e0df909a8f0e,0x50c55ff8f0c98f93,0xe901e90e52e95acf,0xe3030be9aae965f2,0x9011332e90032e92,0x52ea968f2e9ebf2e,0x1e51ea7e2b0e01e,0x449941ea1e42e303,0xe01e4fbf040e00ea,0x611df20e05b5b440,0x188033e04cb22424,0xe40e00e40e3b3e0,0x1e40e72e044cf0df,0x30e55e4281dfbe4a,0x7e31e59e3d7f03fe,0xe01e47a1df040e0,0x4c91df20e05b5b44,0x188033e04cb2242,0xd7f44e02e40e3b3e,0xbb0e45b0e40e72e0,0xe504febb7e5644bb,0x60e4bb0e407febb1,0xdf0e40e1df4d1df4,0xe57e44b1e51e44d1,0x86f44110e4001101,0x4bb0e4bb1e4dd0e5,0xe524d1df44d1df3e,0xbf0df3e5117e4ac2,0x596f1e40110192f5,0x13842df31040c0e,0x42dffd1df11da1df,0x71125e15d1df2112,0x9f101a1e03b11411,0x110011aa33413111,0x3b3b11441a8e129f,0xdf0e46b2e45b2e41,0xfe41ea7e520e40e1,0xe41ea3e51ea1e500,0xe41e1df446b6e406,0x33e4cf0df4e41e95,0xe35c60dfc60df55e,0x33942df3bb30008f,0xdf96f21ea1df0bb0,0x9b9b1286f93f12e1,0x3031e092f11e82b1,0xf10e303303e92f2e,0x59b9b51e92fa0129,0x43e92fa09b9b102e,0xbbb44bbbb0e46b0e,0xebb1e506febb6e5b,0x3f0e320e36e5b07f,0x3e3ab21e32b51e30,0x318c8c102fe34e3b,0x3e31e3b0e3201df3,0x9f21771e0b017e3b,0xbaf10c0c410e1df4,0xb2e9ab2f0f1212b5,0x718c8c10b70b75e3,0x8c17cf0e3b0e0b11,0x1df0c179f10c18c,0x65f1701df111e3b3,0xf1df5e2be66e3b11,0xfe6440e90e200e2c,0x943e2b0e2557e203,0xe90e22ea5e2be649,0xb5e203e205fe6420,0x7e944998e41ea3e2,0xe51ea1e500fe47ea,0x32e21e6407e51ea3,0x681165260e23e632,0xb201e21e60e20599,0xc7fc7f0e6227240c,0x5b41e6cb22a6f1e2,0x41df65222e6441e6,0xb5b3e40e3b66eb66,0x4811df0cb2242e75,0x766b6f4489f44e60,0x791df0e69af09f0e,0xe20e7ae242e639e6,0x2e42247702e254fe,0xb1b0e51e73f1df47,0xe7811751b1babab1,0xe75b1e40e70e4990,0xcb42711df277a9f5,0x499f074d1fbcf1b,0x22e671e4cbcb1b22,0xe3a0e0122df0e012,0x6e1df7b7b0aa1e03,0x60d8f5b0bf4e62e0,0x3c60e02e6a6fdbdb,0xb2cb00c6f02b6f3c,0xe00e32e047740e2c,0x7e1df0e09b5e1b6,0xe1bb9f0e1b6e023e,0x2e21e0d6f0c6f000,0x1b1e01b0009f9c9c,0xdf01fe0aa04fe03e,0xdb2e0221df00411,0xe2fdbb11df1e0d6f,0xe0600db3cdbbcfdb,0xe322f3c3cd11df1,0xb1b6a42df8e736e7,0x3f6221dfd8f0c7f1,0x1b01e72789f2e705,0xe7a9f4037fc7fb9f,0xe65b0e64e7cf0dfc,0x500e2321df5e204f,0xe6b7e5224e53e24e,0xf25577202ccf2e2d,0x24772e50e3f5e7,0x2e2330e00e4c1e2,0xe5f624c24c1e80e2,0x5225881e20e16e5f,0x2822e82e212e2599,0x6c1ee5f0e01e7d,0xf821147741e86688,0x220e82288a3fa21d,0x1e86c6c599566588,0x20e62e8636f36f16,0xe633cbcb1e656126,0x25e647741e866880,0xe65560e91e85560e,0x560df560df611610,0xf5e1b1e60e202e86,0x272405af20223ee0,0x6f50dff50df1e60e,0x681162e20e60e20e,0x5e18103305af2599,0x1647710113112110,0x721df1121611880e,0xe12e233019155e1,0x1213eab2e8220e12,0x5f11921df16a6f22,0xe20e82e2111bf1e,0xa7e2b19154e251e1,0xa33031e02e61e51e,0xbeb4400ea559920e,0xeb644644eb7703b3,0x55eb8d8d2ebeb27f,0x33044eb0e3beb422,0xeb4b04c224cacac0,0xeb2ecec221eebf9f,0xbe9feb2ac2ac2eb2,0x1e20e1ab281e6ebe,0x80e24e6599522588,0xe2dcfacac21e8d9f,0x24d1e624c882e212,0x22524d3e24df02df,0x4d5e202030e64774,0x2acac0e24d2eb20e,0xc1e81174474d4d1e,0xeb3f0e51e84f1df4,0xcc30304774225881,0xc2031df210f10fcc,0xecf81e4c120e84c4,0x6884c4c1e8b3f5e8,0xf80f20c57b0c644,0xdf40c2eac22950c8,0xdfac0c3eac440ed1,0xac3030ac0fcac0e1,0xaceb0eac20c20c23,0xdfac4c0c0cf6f0c2,0x2e0c88ac2acacf21,0xaa1e0acac301dfac,0x3f20301eab3faaab,0x9f2f6f2e230303eb,0x12df24d1e63eb3fe,0x7e20203667e56e23,0x1e5221e50e22e44d,0xb8e050e020e037e0,0xe60df600fe0400e0,0xb63e0721dfe60df,0xe0440b0b43e040b,0x81df5e57be46b1e4,0xe417f6e425e42e57,0x5ecec6041df61e59,0xb441e60e0b0e51cf,0xe24e6044b02e2405,0x40e3b22eb2741df1,0x241df17f2e40e62e,0xc1df61e4d2f22e4b,0x842e733440e01e4c,0x8d8d27e60eeb0cb8,0xe60e40e3b60e4556,0x1e4341df40e60e40,0x2df4b4b1e6ebeb66,0xe60eeb01e24b4b00,0x4bebeb25228d8d29,0x2e4eb21e4b0eeb1e,0x4b4e54b4b102df4b,0xe58d8d23e4b7e44b,0x1e3b5e40eeb3e4b6,0xfe200fe4f41df9e4,0x1eeb7e54b2e45503,0xae5b41df7e4b5e4,0xf14b012217b7b033,0xe7b004a04b1222d,0x6f241df22aa3b414,0xf464541df441df6b,0x2041dfa41df4e31d,0xdf27b27b20eeb2eb,0x2525248fe41dfc41,0x3b711f744841df0e,0xe5102df6e50e98e4,0xeb227f2e203fe400,0xe47e58d8d0e522e4,0x4202df4490e40e97,0x4e4341df3e489f7e,0xc6a41df658af8af6,0x5f5c5f8af51e466e,0xdc353dc057e4ecf,0xc22dfb41df050e9b,0xc1e25e8debeb93f5,0xddc13fdcebdc09fd,0x21cf59bc5f9b53e8,0xe9feb2e41dfc41df,0xb9b1e59b20e9b3e2,0x24b998e5b2e8d559,0x2df4b3399bbfbbf,0x5b5e3b04b03f47f3,0x8bf39bbfbbf600fe,0xf33e3b343f6251df,0x775e3b358f98cfbb,0x991e72f992e71e0b,0xb424f102df4bebeb,0x2f70b70b75e3bebe,0xe3b0e0b70b7972f7,0x4b972f72f9351df0,0xe3beb7af4be6f3bf,0xeb68f9551df72f93,0xa8e520e478e45e3b,0x1e40ea2e200fe45e,0xfea405e41ea0e52,0x91e2550355222e60,0xe48e8d998e42e59,0xf2e200fe41e94499,0xd8d3e922dcf2b51d,0x75e3c40df8e69e58,0xe6c51df45e3ce60e,0xf0e60e3447743e39,0xe38e65e0bae6c42d,0xf5bfd51df1b09e61,0x1e32e201e65e4006,0x32e6dc1df7b7b200,0xe20e020e36332e63,0x2e22e347743e2330,0x29b8e2a2e3732df3,0x24e3202e2ec1df0e,0x23ae23e3d51df02e,0x2df5e2be63e21e3,0x55ae208fe0b00e24,0xe0b02e2fc0df0e2,0x20e70e22ea5e2be6,0xa1e2aa5e2009fe64,0xe2502df5e2be61e,0x51dfce6420e70e20,0x577024e2bae26e6e,0x5e30e71e35e1b5e3,0x3be8477603fe8ab2,0xf233442df5e1df1e,0xa0e1322df2e18a1d,0xb7b31b11e31b11e3,0x6b100e12e3bc1df7,0x145e1ab1100114e3,0x9e6b1e51ea7e2b17,0xdf3e00ea557761ea,0x1df00fe04a1df3a1,0xf0b6e07d2e03002a,0xe02e6c000b0b061d,0xce0447743e047762,0x4e800e51dfde0ab2,0x7761e02e7d0e0b00,0x2e82e7d3e04]) s33_cfg (s33_l_6) s33_n_6 rfl (by decide +kernel)
def s33_d_7_1 : List (List Nat) := [[w55,w3,w21,w0,w4,w1,w2],[w11,w3,w0,w4,w1,w5,w2],[w11,w0,w4,w1,w5,w2],[w11,w0,w4,w1,w2],[w8,w14,w0,w4,w1,w2],[w8,w3,w0,w15,w4,w1],[w8,w3,w0,w4,w1,w5,w2],[w8,w3,w0,w4,w1,w26],[w8,w3,w0,w4,w1,w56],[w8,w3,w0,w1,w6,w2],[w85,w0,w4,w1,w2],[w105,w3,w0,w4,w1],[w105,w3,w0,w4,w1,w2],[0x5f5f00005f5f0000,w3,w0,w4,w1,w2],[w71,w3,w0,w4,w1],[w71,w3,w0,w4,w1,w2],[w14,w3,w0,w15,w4,w1,w2],[w14,w3,w0,w4,w1,w5,w2],[w14,w3,w0,w1,w6,w2],[w14,w3,w4,w1,w5,w2],[w14,w0,w33,w4,w1,w2],[w122,w3,w0,w4,w1,w2],[0x88cc88cc88cc88cc,w3,w0,w4,w1,w2],[0x88cc88cc88cc88cc,w3,w4,w1,w2],[w112,w3,w0,w4,w1,w2],[w79,w3,w0,w4,w1,w5,w2],[0xa0f0a0f0a0f0a0f0,w3,w0,w1,w2],[w50,w3,w0,w15,w4,w1,w2],[w50,w0,w4,w1,w2,w13],[w84,w0,w4,w1,w2],[w9,w3,w0,w4,w1,w5,w2],[w9,w0,w4,w1,w5,w2],[w9,w0,w4,w1,w2],[w58,w3,w0,w4,w1,w5,w2],[w58,w3,w0,w1,w6,w2],[w92,w0,w4,w1,w2],[w3,0xaaff0000aaff0000,w0,w4,w1,w2],[w3,w126,w0,w4,w1,w2],[w3,w127,w0,w4,w1,w2],[w3,w21,w0,w4,w1,w51,w2],[w3,w21,w0,w4,w1,w5,w2],[w3,0xc0f0c0f0c0f0c0f0,w0,w1,w2],[w3,w57,w0,w15,w4,w1,w2],[w3,w57,w0,w4,w1,w2,w26],[w3,w57,w0,w4,w5,w2],[w3,w83,w0,w4,w1,w2],[w3,0xcc0ccc0ccc0ccc0c,w0,w4,w1,w2],[w3,0xcc44cc44cc44cc44,w0,w4,w1,w2],[w3,0xcc88cc88cc88cc88,w0,w4,w1,w2],[w3,w19,w0,w4,w1,w68,w2],[w3,w19,w0,w4,w1,w5,w2],[w3,w19,w0,w4,w1,w2],[w3,w19,w0,w4,w1,w26],[w3,w19,w0,w1,w6,w2],[w3,0xcccc00cccccc00cc,w0,w4,w1,w2],[w3,0xcccc0c0ccccc0c0c,w0,w4,w1,w2],[w3,0xcccc4444cccc4444,w0,w4,w1,w2],[w3,w124,w0,w4,w1,w2],[w3,w119,w0,w4,w1,w2],[w3,w0,w123,w4,w1,w2],[w3,w0,w100,w4,w1,w2],[w3,w0,0xccccffccccccffcc,w4,w1,w2],[w3,w0,0xcceecceecceeccee,w4,w1,w2],[w3,w0,w67,w4,w1,w2],[w3,w0,0xccff0000ccff0000,w4,w1,w2],[w3,w0,w18,w4,w1,w2],[w3,w0,w66,w4,w1,w2],[w3,w0,w81,w4,w1,w2],[w3,w0,w20,w4,w1,w2],[w3,w0,w107,w4,w1,w2],[w3,w0,w70,w4,w1,w2],[w3,w0,0xecececececececec,w4,w1,w2],[w3,w0,w106,w4,w1,w2],[w3,w0,0xeeee0000eeee0000,w4,w1,w2],[w3,w0,w125,w4,w1,w2],[w3,w0,w33,w4,w1,w5,w2],[w3,w0,w33,w1,w6,w2],[w3,w0,w69,w4,w1,w5,w2],[w3,w0,w15,w4,w118,w1],[w3,w0,w15,w4,w1,w5,w2],[w3,w0,w15,w4,w1,w13],[w3,w0,0xf0f000f0f0f000f0,w1,w2],[w3,w0,w104,w1,w2],[w3,w0,w76,w1,w2],[w3,w0,w4,0xfcccfcccfcccfccc,w1,w2],[w3,w0,w4,w25,w1,w2],[w3,w0,w4,w1,0xff00ffaaff00ffaa,w2],[w3,w0,w4,w1,w102,w2],[w3,w0,w4,w1,w75,w2],[w3,w0,w4,w1,w101,w2],[w3,w0,w4,w1,w128,w2],[w3,w0,w4,w1,0xff30ff30ff30ff30,w2],[w3,w0,w4,w1,w86,w2],[w3,w0,w4,w1,w43,w2],[w3,w0,w4,w1,0xff44ff44ff44ff44,w2],[w3,w0,w4,w1,0xff50ff50ff50ff50,w2],[w3,w0,w4,w1,0xff550000ff550000,w2],[w3,w0,w4,w1,0xff55ff00ff55ff00,w2],[w3,w0,w4,w1,w129,w2],[w3,w0,w4,w1,0xffa0ffa0ffa0ffa0,w2],[w3,w0,w4,w1,0xffaa0000ffaa0000,w2],[w3,w0,w4,w1,0xffaaff00ffaaff00,w2],[w3,w0,w4,w1,w51,w5,w2],[w3,w0,w4,w1,w28,w2],[w3,w0,w4,w1,w17,w5,w2],[w3,w0,w4,w1,w17,w2],[w3,w0,w4,w1,w120,w2],[w3,w0,w4,w1,w68,w2],[w3,w0,w4,w1,w5,w121,w2],[w3,w0,w4,w1,w5,w2],[w3,w0,w4,w1,w5,w2,w13],[w3,w0,w4,w1,w5,w2,w26],[w3,w0,w4,w1,w5,w2,w56],[w3,w0,w4,w1,w5,w2,w87],[w3,w0,w4,w1,w30,w2],[w3,w0,w4,w1,w59],[w3,w0,w4,w1,0xffffaa00ffffaa00],[w3,w0,w4,w28,w2],[w3,w0,w1,w51,w6,w2],[w3,w0,w1,w5,w6,w2],[w3,w0,w1,w6,w2,w13],[w3,w0,w1,w6,w2,w26],[w3,w0,w1,w6,w2,w56],[w3,w0,w5,w6,w2],[w3,w20,w4,w1,w2],[w74,w0,w4,w1,w2],[w19,w0,w27,w4,w1,w2],[w0,w27,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7_1 : LevelN true s33_T 7 s33_d_7_1 := levelStep_fast (nl := 478) (nx := s33_x_6) (decHints s33_P 4758 [0x1e84e1df63eb40df,0xe81e6fc1df680e2,0xe606059956658822,0x36f36f660e80e631,0x61e8f51df86880e6,0xa1e387d8860e8477,0xb3002e312230e00e,0xdf661df0ac1df7b7,0x313411df0bf33761,0xf11e34af3af3e3fb,0x60e320f3a61df50,0xb1af33c61df3fb0e,0xf340b0b466fb25ff,0x1df661df3daf171d,0xaf3af1e31fbfb376,0xf3571df36b9b1df4,0xf139cf31fbfb12b,0xfc2f9bf071df2e3c,0xf1c9ff7ffb13e31d,0xf1fb1271df1fb17b,0xa1f8c8c1fb1fb104,0x1f0b146bf1313c0f,0xfbc8f00fe5b410b3,0xb43a1f28f31bffb,0xd0df88f08ffb340b,0x740b0b440b0b4fb3,0xe08e5b1e7a42df0e,0x2e1c1e73b9e70e31,0xd0f1cf71dfd71df,0xcde71df1b017f2e7,0xd7f6e718f404d0df,0xfe418f48ee56b8e4,0x82f1e50e4581df06,0xf52f381df10f82f,0xf82f2e5a81df2e51,0x42df8e1df1e35582,0x5e312235a1df2335,0xdf0e073c1df1e371,0x81df330f71dfd71,0x81df0e06337b5e37,0x3c81df3b4f041df8,0x641f381df1b51b53,0x4f2f0e7981df4336,0xe76b9e0bee75e0b4,0x6881df6559f59f62,0x8f5b81df59f1e5fc,0xcf7e7481df755fca,0xdf5ce33e701fe37,0xdf2e71e35460df46,0x3e3442e7553e3351,0xe328e320e39e1df,0x2f6e3e71df1e082f,0x3c81df339b3e32e8,0xbb81df9b51e82f0e,0x3e82f2e31e51cf59,0x9c50dfc50df9de5b,0xf31e3b3c1fd81df3,0x3b398f9e81dfc50d,0x4766b03491df305e,0xc51df2e6b0ea2e56,0x6b7e47ea58865e6b,0xe75ea8e5244770e4,0xa1e52e4491dfbe42,0xe51ea0e51e70e41e,0x707e944778e42ea8,0x1df01e504fe7440e,0x82f82f0e52e70669,0x472e52473e4ae9,0x2002891df2e28e6b,0x4778e40b5f5a91df,0xe206fe744778e524,0xe51e70e402991df2,0xe741e7be5b91df0,0x22441e25f1df42e2,0x40e9228112270e25,0xf2e2418f2e46e72e,0x204d91df0242f91d,0x1e22e671e4cbcb0e,0x7ba12df7b00331e0,0xe60891df991df0,0x2d71df05b661df7e,0x2241df3c3c20e06e,0xe22e047743e2000e,0x9b9e2a2e0832df02,0x1dfb91df1e0532df,0xdf3e1b8e02e200a9,0x21e01a1df00e2e71,0xe03ce03e21e0206e,0x1df2e05b761df05f,0xdf1e01a1df0200f7,0x3c2f91df215f2e91,0xf3c3c0a1df1e01e2,0xf0b8e6791df3e681,0xe6008fe60b0b152d,0x47702e2b8f1e25b2,0x700e2602df5e2be6,0xe65a1df06fe66b7e,0xe72e2dd0df0e2557,0xe0b0e22ea5e2be61,0xe22ea5e205fe6440,0xa1e2aa1e2440e0b0,0xb0b20ea1e22e61e,0xea440b243ea9e5b4,0xe2702df5e2be60,0x22e5bce6440e90e2,0x933e2b8e28a1df5e,0xe1422df1e14e649,0xf10011d12df11e0a,0xe0691df7b7b1591d,0x11005b13e02e10,0xb171422ab4e1ab11,0x1ea9e5b1e51ea7e2,0xae1df2110ea44994,0x51e76f1df470e427,0x770e4588abab880e,0xe45e731e470e499,0xaa1df677ba1df1e7,0xf3370e48e848cb46,0x3491df401fe3b42d,0x6ebb560df1b1b60e,0xa1df47e36bb341df,0x3ca1df3c40df2e7b,0xb1b600fe6b0000fe,0xb5577606da1df051,0x772e50dbf5ea1df1,0x2e01220330e62e04,0xdf07bb12df7b0033,0x600e60e0291df391,0xeb1df12e018c8c6,0xf0bb1df04af3af1e,0x1df0db0e0600081d,0xdf601bcb1bcb004b,0xc660660034f773b1,0x28f4af3af1e018c8,0xdf0db1dfab1df05b,0x6018c8c6091df191,0x1df6cb1df62e0660,0xc1dffb1df00f1044,0xb1df100f11e0df11,0xc18c11b112f11b15,0xdf7b1df1010668c8,0xe6b32f17a0f718b1,0xdf0921df1b1b600f,0x1b0541df776069b1,0xb2e0df0e0df0c1df,0x9f7701b71b6b1df1,0x1e00b15e01224e61,0xf4e61e0330bb71df,0xe060e07b7b04a61d,0xb51b5006c1df0db0,0xce1df3e04774601,0xba2e0932df2e020e,0xb6e0d51df2e037e1,0x6c1df1e00e9b0e1,0xe02e59b9b51e1b0e,0x1b1b600fe6b3e1b0,0x1b01e3b067c1df09,0x5e3b03e0df98c1df,0x5fe42a1df1e45e5b,0xe55ea8e52440b0b0,0xe405e41ea3e51ea1,0x440e907e944990ef,0x3e53d3fbc1df35e9,0xb0b0bfe49e51b1b,0x21e3440b0b8e5244,0xe521e432dc1df2e,0xe12e84e68e5ec1df,0x6331e600e1522df2,0x11e60e164776001e,0xf19e6191566c3f4e,0x811a0e1ab12e21c8,0xe84e2b51df7b7b2,0x50e21151222e10e2,0x302e30301e2b191,0x51ea1e52ea3e2b55,0xc303027420ea5599,0xf60f3e210f10fccc,0xabab220e51e28f1d,0xf2114e2477882522,0x68860f60f6e80e60,0x2280f80f2e234b9e,0xc4b2af2e4b0c0c29,0x1df4b20c23e4b0e0,0x220e0c00e24b4b1d,0xf3e2ab27e69cfee6,0x9e207e2951df851d,0xcfe642f4b4b2d1df,0xe270e200e23b5e20,0x555e25d1df2e2550,0x4b4b42e24e0df0e2,0xe98e8a3e20dfe64,0x4e2b5e21e85e21e5,0xe75e39e20cfe32e8,0xe2335e21e33e2420,0xb5e09e20cfe01e31,0x5e21e03e2400e0,0x66d42df0e61e01e2,0x41e4d6e25e6321df,0xf0e6be5221e54e24,0x71df6e6ccf66e42d,0xdf931df20114e240,0xb20e4d0e227f2a31,0x744e25e0df1e27b7,0x6fe66b0e65b2e647,0x4e500e2312df5e20,0xdf1e67e5224e53e2,0xb7e21e3b03fe6f42,0x2acf0e2557e20af3,0x2052df230e26e3b2,0xdc5cdc5c3e2e7f20,0xff22df4e21edc3e2,0xe28d7e2a01e2c32d,0x59b9b0e50e20e9b9,0xb2ea5e20efe62e25,0xaa1e23e3b06e25e3,0x12df5e20cfe65e3b,0x1e3b9e25e3b00e24,0x6b5e62e3b4e2b1e2,0x512df9e26e4be63e,0x1e21e47e25e400e2,0x65e5b1e42e27e0df,0xf8e25e3b5b5b02fe,0xe2426e3b00e2612d,0x2e21e3b3e28d1df3,0x20cfe61e3b2e2e8f,0x25e3b00e2312df5e,0xe21e3b2e29d1df3e,0x17fe61e3b2e2ebf1,0x60e40446644662e4,0x56f9ad1df1b06e46,0x70b0b77270b25e40,0xe0b70b71e2b0b0b7,0x2b0e3b181df0e3b0,0xe3b207f2bd1df23e,0xbc12df6d04b5e2b2,0xb1e8d5e3b06d97f4,0x3003003001e3b3e2,0x894e72e303033003,0x991e8993e3b3ea98,0xe65e3b3ea5e3b5ea,0x7e366334e61e311f,0x77cd1df4e3663366,0x511dfdd1df21e31b,0x2e59955e832e8082,0x3e2b559926e81e2b,0xb3fb3f3e81e94ae8,0xfe46b4005b6e48e8,0x41ea3e5240e1df01,0x4bea5e53e4ed1df4,0x4611df4c91df405e,0x4544069f4406a1df,0xe1df0e444f40c4ad,0xadad50e4281df441,0x64f242dffd1df0c5,0xdf0e5acac440c94f,0xbadb7f0ead2b50d1,0x3b49facac0c0c55a,0xfad0e51eac440c0c,0xcac2e50c66f52e1d,0x922990efe20afe4a,0xe2b0bfe5b9e5223e,0xaaf2442df5e1df23,0xe1b04e1b0e59923,0xb3e1b1e940e1b6af,0xdf3a1df0049933e2,0xfe5b3a1df6e5b4a1,0x8fc1df61e5bb0f02,0x43ea88a3fa21df1e,0x1e853e1df441e0b4,0x41e0b445ea5c01df,0xe70ea440b0b43ea4,0xe51e75e4be6b6e42,0x79e52e7066e1df02,0x78e57e1df52e0447,0xe5b5e70e5b4e740e,0x50df950df0e50e7a,0x3f6542df8e1df359,0xe700e720e754e737,0x1df950df37e7a7f0,0x510fe65e7376f59e,0xd12df600550e28e6,0xf20e50e70e600e6,0xb8e657703e2be0fe,0x60ce6b42df8e64e6,0xe70e65ea50e624e,0xea8877ae1df3ea46,0xfe604fe40e5b8e60,0xf52e3660b0b5e504,0xb4e6b8e68e5be1d,0x551e1b0e5ce600fe,0x1b06e0b660b0b600,0xe65e0b02cf5ce1df,0x260e00e600e60e39,0xe30e63360e360e32,0x3de1df3236362e00,0x47740e25af25af3,0x61f1e32ee0f9e320,0xe20e3de1df30e033,0x34ee0f6e3dc8b8b2,0xe0f1e39b0e3be1df,0x1dfe91df3ee0f1e3,0x115b1df1cb3030b1,0xb0abab1271df11af,0x4e2ab2e1880e121a,0xab1e1ab0e8c7b7b1,0xe419150e8c1151ab,0xe4ab3e58e81e50af,0x30bcff91df04fe84,0x14116b1df17ab110,0xf1df2381dfee1df4,0xf2e1880e12ab1129,0x2df11411a0e1722d,0x1221b01df11411f1,0x1444e14eab51e1ab,0x1dfbe4a9f1e41991,0x1e90e4bf1df6e4ba,0x3fee1df10fd4fd4f,0xf5e9e12df6e910f6,0x1e484ab7e9d4fd4,0xe2b0e72e01e2b303,0xb5e3b3ea1e3b1ea1,0x1e2b5e5bca1df6e5,0xb31e3b387ffe1df3,0xb71e3b4e2b332df2,0xe0b70b71e2b0b70,0x1df1e2b481df0e3b,0xbf21df74f0f1df1d,0xb4e2b432df2b51e3,0x3001e2b2003001e3,0x4e2b0e50303e3003,0xe2b8eab0e59923ea,0x20ea0e51e9555ea4,0x9a1df1e2b4711df4,0xf4aa1df44039f440,0x81df44bf1df0e457,0xdf20e40e80f2e2b5,0x1e59942031df29f1,0x1df3e2b2e80f5e2b,0xdff12dfaf1df07f,0x1e9440fafaf0df9f,0x4e6b01fe04990e4,0x401e44e011b1b64e,0x603fe3b01e46e01e,0xbb660b611661222e,0xe75bbb0b0b66316b,0xd22a122dd2113e21,0xf822df2111e3bddd,0x512251213cf1632d,0x2b0b70b703fe3b22,0x1316bbb7781171e,0x81df2e3b5bbb0b0b,0xdf81022df181e2b6,0x1c12df123d1df131,0x1551e3b731dffcf2,0x2b1e92f4e2b0e92f,0x3b1e84e3b82e3b5e,0x1e96e81e508fe43e,0xae85e53e2b9e84e5,0xdf0011b1b608fe04,0xdf776002033e0122,0x1b771005026e0641,0x1185e2400e74e01e,0xbfe25599532e2028,0x5810e57e2a24e2b0,0x2e208fe42270e20e,0xe422740eeb2df1df,0xf02fe5b22df0e523,0xe4ef1df1e405102d,0xb18c414811df44b3,0xe401440fa1df411e,0x8c1781df44202df1,0x9feb1222df14b18c,0xe4b3b4b2171ebebf,0x1511eaf1c22df111,0x711e44b16e521552,0x22e5b0afe344ebeb,0xb0b21e0a1e32333e,0x324e3732df323340,0xb0e40e33e4121225,0x2b2e5b0afe3441e0,0x1e1b3e3322df331e,0xa35e2b0e30e59943,0x8fe3440e94e39e2b,0xe70e41e74e31e50,0xfe30ae3be54e30e5,0x731e74e318c8c108,0x9e76e521e76e31e,0x3e22e04e6b01fe,0x741df7721e3a1e02,0x5024e0832df0200,0x400e74e01e21210,0x1e2b2e04e6b03fe,0x20d12df3e0422df0,0x5e2b0e00e577600,0xe00e72e0c3f7e2ba,0xe01e508fe0400e71,0xe0be54e04e51e0b4,0x4e011b1b60afe03a,0xdf01b001e0b01e0b,0xb6e501e0b4e0932,0x330e0111e3be09e,0xe300de1a32df112e,0x22e6171430302e60,0x1df861522df16612,0xf66316b0b1df66f5,0x59965b361df3161d,0x822ab1222b0eab25,0xb0e5992883eabd9f,0xb5e2b1eab5e2b3ea,0xf551e91e51e92e5a,0x1df3030d11df0a1d,0xf3f48b1df7b1df3b,0xd67f4d2d1df46bf4,0xdf902df4d4d02a24,0xb32dfd22df70f841,0x56d5212170f2f0df,0x1167f84f2010116d,0x7bc02df7b0e10e7b,0x802df4d1e508fe41,0xdf1e424a0e44d84f,0xfe5e22df550e4a02,0x2df1e405312df02,0x2e30303003003e4b,0xf3300336b2b1df00,0x6ea58851e45b561d,0x88552ea0e57b7b44,0x1e7b449ea1e58855,0x446641161222e644,0x1224d2113e23e466,0x22557b7b24d4d22a,0x21c4f1c32dff22df,0xe47b16e522552255,0xeb1df10e0441e7b1,0x112e0113328f2e31,0x10b141e6be1d32df,0x660660037b1912df,0x336b9b1df002e322,0x3e230305b28f3300,0xab27f7b7b22e0220,0xf1ea0e29eab0ea3e,0x8f0e3411e7b4802d,0x37bb1df0e3221dfd,0xf7b0e061e30e7b3e,0x8bf338d1df32a41d,0x3e32df395f251df3,0x317bee1df1b51b53,0x1e366ab3233fe1df,0x71f2e7b201df1e3a,0xe3212df3112df47b,0xb1df0e3c0003f313,0x81df7b0b9bf4647c,0x7b37b7b7c1df7b08,0x7b20e0c20c2d81df,0x2df032df27b27f0e,0x1df7b125252f8ff3,0x7b022ab7b27b7b0f,0x7b902df79f7b101a,0xe7ba7ba2e7ba02df,0xb1311710e0224413,0xf120011aa3110330,0xf11e6f13bf119d1d,0xf40e10e7bae1042d,0x1312df112e7bb02d,0x710e3c004111e7b1,0x10981df7b0b10b11,0x4bf81df13119c1df,0x11e6f13bf0c0c0e1,0x1e11f1df5e1142df,0xc02df7b179f1e1ab,0xd91df7b7b4111e7b,0x8a2fa2f1e2b499f4,0x4014405c1df44144,0x2ba81df44e12df1e,0x1722df18a2fa2f1e,0xf12df127d1dfecf8,0x5994c31dfb31df21,0xea2f4e2b0ea2f10e,0x81482e40e9b2e2b1,0xdf602e82ea2f0e48,0xe6b061df8e6b6152,0xe3b02a12df2e23b2,0xe3b05cf9532df201,0x1e3b1ea9886de6b7,0xdf65222e65e3b3ea,0xdf261df6622df1b1,0x22b0eab255996461,0xbab255992d9fabab,0x1fe05995ab4e2ba,0x1e3001e3a32df4e3,0xe0dc8b8bdc1ec3f0,0x331e00e8b00c3f2,0x3ec3f3003300330,0x3faa32dfaa330030,0x30c1dffb1df00aa2,0x3eab08ff7f33003,0x23eab4ea22023303,0xa10e2c41df2032df,0x29f0ea042dfaa0ab,0xb1e22dfd22df5eab,0x1e33eab93f19bfd9,0xe9b002ed4f5e3b9f,0xed4f0e3e32df1e33,0xcf2e329bc5f2e9b1,0x2df35ed4fbe39338,0xc8b20e0ab322e313,0xb3e80f8b9c8b0c29,0x1df9b09bb81df2e9,0xf2e81df9b32e9b8c,0x2f6f0c2f32df032d,0xe9b0e99b8d3e9b3e,0x80f9b701df2e9b02,0xf22e9b232df9b4e,0x8b0e30300e280f8,0xb0032e9b2ea2f0a0,0x2fa01042df1332e9,0x51df2e9b22e9b1ea,0x9b9ba9b9b3ea0e95,0xdf1a1df20e0aea2f,0xf4b1df2d6fc6fde1,0x61df33fd32df1c1d,0x2df6c1df3eabc9fc,0x3eab0eac81dfede3,0x3eabe41df2f32df2,0x35f21f142dfb32df,0x1fde5b4a1df03eab,0x8d01df88342df5b0,0xb0b43ea40b0b40ea,0xdf500fe5b0ea440,0x3f842df35a40dfa4,0xdfa40df550b0b438,0x60ebb2e534cf5942,0x30e2d42df8e26b3e,0xe47e21e4f41df0e4,0x2df1e22e67e51e2e,0xf40bf42df0b232e4,0x5052df239e5bf41d,0x40b0b2e528f0df]) s33_cfg (s33_l_6) s33_n_6 rfl (by decide +kernel)
def s33_d_7 : List (List Nat) := (s33_d_7_0 ++ s33_d_7_1)
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := (LevelN_append s33_l_7_0 s33_l_7_1)
def s33_x_7 := toC16 s33_d_7
set_option maxHeartbeats 0 in
theorem s33_n_7 : 278 = s33_d_7.length := by decide +kernel
def s33_d_8 : List (List Nat) := [[w45,w3,w0,w4,w1,w2],[w62,w3,w0,w4,w1,w2],[w61,w3,w0,w4,w1,w2],[0xff000000ff00,w3,w0,w4,w1,w2],[w42,w3,w0,w4,w1,w2],[w16,w3,w0,w4,w1,w2],[w7,w3,w0,w4,w1,w2],[w7,w3,w0,w1,w2],[w29,w3,w0,w4,w1,w2],[w12,w3,w0,w4,w1,w2],[w22,w3,w0,w4,w1,w2],[w23,w3,w0,w4,w1,w2],[w10,w3,w0,w4,w1,w2],[w35,w3,w0,w4,w1,w2],[w80,w3,w0,w4,w1,w2],[w55,w3,w0,w4,w1,w2],[w8,w3,w0,w4,w1,w2],[w14,w3,w0,w4,w1,w2],[w79,w3,w0,w4,w1,w2],[w50,w3,w0,w4,w1,w2],[w58,w3,w0,w4,w1,w2],[w3,w21,w0,w4,w1,w2],[w3,w57,w0,w4,w1,w2],[w3,w19,w0,w4,w1,w2],[w3,w0,w33,w4,w1,w2],[w3,w0,0xf000f000f000f000,w4,w1,w2],[w3,w0,w15,w4,w1,w2],[w3,w0,w4,w118,w1,w2],[w3,w0,w4,w1,w51,w2],[w3,w0,w4,w1,w5,w2],[w3,w0,w4,w1,w2,w13],[w3,w0,w4,w1,w2,w26],[w3,w0,w4,w1,w2,w56],[w3,w0,w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 278) (nx := s33_x_7) (decHints s33_P 1982 [0x1df0e6b541df3e6b,0x2b6b6b0ab0e6b24,0x5ba0e6b061df6b6b,0xb20f8e6b661f600e,0x6ed091b1b63b3e6,0xb040f9b0f1b01e3b,0xb3b3b25b3b3b25e3,0x2ab0e3bd31df3b26,0x161df3b3b22b3b3b,0x69222e60e3ba0e3b,0xf2c2f2e22e0b60b,0x51f293b30f1e3b29,0xb5b0e2b5e3b201f9,0x2b641df0e2b6b0e2,0x2b261df3e2b1cf0e,0xe2b0b70b70e3ba0e,0xb2f0e3b0e0b70b71,0xf1f41fa0f11f1e2b,0x3b3b5e2b1e7c1e3b,0xbaa05baa01e3b31f,0x41df0ea741dfaa06,0x1df2b1ea7c7c1ea0,0xe303030303b2eab5,0xa1e3b1ea98891e72,0x6b3ba4e3b99fd93e,0x931df0e6b841df3e,0x5b02b6b6b0ab0e6b,0xdf6b6b03b6b6b05b,0x1b1b61e7abe6ba61,0x12f7760624f015f,0x22f1b25fe2ff2f1b,0xb66b204f7701b71b,0xab22b2aa26b65b25,0x2f7fd1f23f2b2ab2,0x44f3b23b1a0df81f,0x6671f66b1f2661df,0x675f6a657f647f22,0xfad1f23fa1e2603f,0x53f2a35f255f2a93,0xa241f213f232f34f,0xe2b5b0e2b42fae1f,0xdf0e2b27f0e2b6b0,0xb3b0e2bab2e2b831,0xf73f63f361df0e2,0xf82b1e7c0e2bc1fc,0xc2b2b559958e2f97,0x995834fa4f82b1e7,0x7c2b2b3e7c0e2b55,0x4f2b59957c2b2b7c,0x67f2baaf2b87f2b8,0x7f6af2b9af2b0e7c,0x5fa7fad3fd0f83f7,0xfa64f40f54f74fa2,0xf01fcaf94fa32fba,0xdf46b4a1faf4fa52,0x8f45b4781df5bfc0,0xf58f81f4721df6b4,0x731dff5f33f4b41d,0xa0e3b2b51e92f2b4,0x492f454e3f4d2f0e,0x5f4406f0e404f4a,0xa42f68fa592f92f5,0x1f5abf92f553b3b4,0xe6b3ba0e3ba2e5aa,0xb6b6b0ab6b6b05b2,0xa0e6b461df6b6b02,0x41df6b6b03b6b6b0,0xbb8f7e6bcbf3e6bf,0xf16f0a8f1b1b60e6,0x98f776071f6bd0d,0xb5f1bd0fc0f26f1b,0xb0e2be3f7701b71b,0x2e2b0e7c26b0e2b5,0x3b0e2ba0e2b561df,0xf2e0df2c41df0e2b,0xe0df1e0df1e2b2a8,0x2b559950e0df15f3,0xdbf24e0df27c7c1e,0x953e2b7c7c255992,0x7faa6baa05baa059,0xd9f2b1ea7c7c1eaf,0x30a41dfaa03b3ea,0x7e0df30302e30303,0xe8fa93f1ea8dbf88,0xfab3faaacf90f56f,0xea88f1f8ebf1ea46,0xe3b6b45b45b46b40,0xf8fa42b51e8d2b40,0x4a2f0df33f4761df,0x498f42cfd31dfc4f,0xf0e412f43cf48d45,0xeaf58d8d50cf444c,0xe3bc4f5acf35f5cf,0xf58f0df8d53b30f0,0x2e5b43b3b2e58d52,0x2b5b5b2ab5b5b26b,0x5b2a0e5b3af5b5b2,0x5b031df5b5b23b5b,0x2e5b19f2e5bcbf3e,0x23296f2e21e5b86f,0xd3fc1f29f2340b0b,0x3e5b40b0b440b242,0x5b5b221df0e5bc5f,0xb2b3a0e2b4af1e2b,0xe5bf21df2b2b33b2,0x2b2e5b0e349f32b7,0xc55994347f79f31e,0xf4e5b49933e2b0e7,0xd8f1e5b681dfe41d,0x2b1ea7c7c1e5bb9f,0xf007faa03b3eaccf,0x30a7e5bfaf2e5b39,0xdf88b7f5b20f5b5b,0x3ea40b0b40ea80e0,0xbf3e5b0ea440b0b4,0xe82f0e5ba9f0e5b8,0xe5b1af5b5b32b50,0x3b00fe5b69f1e6ba,0x303f09f3582f82f5,0xbf82f30cf47b6f74,0x5b2f55a6f4364f50,0x5b2e6b05f4789f75,0xb02b6b6b0ab6b6b0,0x6b0a0e6bc61df6b6,0x9f0e6b0d71df3b0e,0xe6bd6f6b6b811df9,0xdf2e269f2e6b39fa,0x7720b1f2d11dfb11,0xf277f63fbcf202cf,0xf3e6bd2f770272c6,0xe2b6b6b7cf0e6b8c,0x3b2b2b0a0e2b2bf1,0x2b3e6b711df2b2b0,0xe2b1e6bfaf2e6b2e,0x7c5577606321df01,0x3e6b57707c4e2b0e,0x6b301df0e6b251df,0x701df2b1ea7c7c1e,0x1df1eae71df3b4ea,0x6b19f2e6b511df61,0xbf302ea6b6b49f2e,0xa81e0df8866b6b0f,0x77e7f3ea3cf7760e,0xe6b3bf3e6b0ea88,0x6b6b0ab0e6b201df,0xba0e6b9cf6b6b02b,0x3b7e6b86f2e6b0e5,0x6a3f051b1b66b40e,0x74f5e9f1b557760,0x6b65b2b2b24772e5,0x6131df65222e62b2,0x3e2b0e7c25996b7f,0xfa1e2bf71df171df,0x2b2b23b2b2b2cf0d,0x2f9f22b2e7c2bd7f,0xb7c7c2559927e0df,0xb05baa059957c4e2,0x230302e3222e6a06,0x2b1ea7c7c1ea45fa,0xdfaa03b3ea5e0df,0xf6f22eafcfa1e2bf,0xa211f2ecf3eaeaf2,0x1df881df5b66b21e,0x2ed0dfdd0df6b698,0xb22e46464222e65b,0x22b2ab2ab22b23b3,0xf81f2571dfb31dfa,0x1df2e26cfc4f4a66,0xe3be31df3be8f2c3,0x5294f517f25c4f40,0xb6bd6f6b643b3b2e,0x6b6b5b5b61fee5b6,0x1df32e0dfe0fe0f6,0xe0f2b640b0b63655,0x7af5b5b3a5b5b31e,0x33b0e5b351df0e5b,0xf83f73fe6fe0f35b,0x3040b0b440b0b4e0,0xe03e2b6b05baa330,0xdfae51dfaa33032,0x559951ea1e2baa3d,0x3b1ea2b2b65f2b2b,0xe2b0e7ca4d0dfaa0,0xb2b44b5f4c6f1ea4,0x7f7c7c3e2b6b45b2,0xa6f442af0e422f4e,0xb7bf2bf51df2b2b4,0xf951dfecf7c7c3e2,0x8f2e2b55994ebf13,0x3b1e2b4e7ca0e2b1,0x4fd99851df42b40e,0x6b05baa330303030,0x28faa558851e43ea,0xaa443b3b43ea43fa,0x45ea37fa2b57caab,0x8f2ea531f55851df,0x5ba7e5ba40e3baa7,0xdfc3fc3f131df8e,0x1df0057f071df03e,0x40b0b476f2e5ba3,0x3fa7f97f081dfc3f,0x40b0b4ab2e5b2b0c,0x4c8f440b0b06b6b0,0xdfb11df5b33b5b5b,0xbd0df16f551dfd11,0xa79fabab321df96f,0xdf6b1bfa24f071df,0xf0f5b9bfa21df921,0xdfc01df5bb01df6b,0x9f09fed08fa3fd01,0xfafcfa4e0dfababf,0xc9fc31df2ead1f23,0x181dfababa5cfc2f,0xfababbafa4f581df,0xbab2b50fabab2b0a,0x23faba0fab951dfa,0xdf68fadafad1f45f,0x21f3bb71df6bf271,0xbb8f1e5b33ff3f3b,0x5b3e3b3e5bfbf3e5,0x5f08f39d4fd4f95b,0x341df3b4cf2e3b37,0x1dfd4f39f0df2e3b,0xb2e3b2af4354f928,0x5bab2e5bc51df5b2,0x2e5ba3b06f2e3b7c,0xb70b76b6b5b0d0df,0xe0b70b7980f80f70,0xcf3b6b3bb6f0e3b0,0xf9411df3b5b2e3bd,0xf55fc9ff6f980f80,0x6cf3e3be31df3b56,0xfcaf9381df80f93b,0x3bd51df3b2b2e980,0xe3ba2e3b7c3bab2e,0xf70b70b70e3b88f2,0x3b0e0b70b79a2fa2,0x95b2e3b6b3b89f0e,0xbae1fdafa9a2fa2f,0xf0df2e3b441df2e3,0x9af4f9481dfa2f9a,0x3e3baaab2e3b2b2e,0x26fe6fbcf1e3b78f,0xe7caf2f081dfa29f,0xa0bfb0f281dfe9f3,0x6fa53f581df181df,0x51f381df17f1e7c4,0x1dfa7c65f7c8f0df,0x3e7cabfa48]) s33_cfg (s33_l_7) s33_n_7 rfl (by decide +kernel)
def s33_x_8 := toC16 s33_d_8
set_option maxHeartbeats 0 in
theorem s33_n_8 : 34 = s33_d_8.length := by decide +kernel
def s33_d_9 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_9 : LevelN true s33_T 9 s33_d_9 := levelStep_fast (nl := 34) (nx := s33_x_8) (decHints s33_P 42 [0xcf0f11f51f04f21f,0xf61f24f50f31f7c7,0x33ffd40f81ff3fa0,0x1ff2fe2f41f7c7c,0xfb2f20f34f25ff1f,0xf7c30f90f42f7c15,0xf32f22f7ced7c12,0xc2fb]) s33_cfg (s33_l_8) s33_n_8 rfl (by decide +kernel)
def s33_x_9 := toC16 s33_d_9
theorem s33_n_9 : 1 = s33_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 10 := lowSearch s33_B s33_l_9 (by decide +kernel)

def stop_T : Nat := 2459003039638648652
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,10,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[1,2,3,4,5],false),(17361641481138401520,8,[0,1,3,4,5],false),(71777214294589695,9,[0,1,2,4,5],false),(281470681808895,10,[0,1,2,3,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[(1,0,1)]),(1,[]),(0,[]),(3,[(0,1,4)]),(3,[(0,2,4)]),(3,[(2,1,0)]),(3,[(2,2,0)]),(3,[(1,0,4)]),(3,[(2,4,0)]),(3,[(0,1,2)]),(3,[(2,2,1)]),(3,[(1,1,4)]),(3,[(2,1,4)]),(3,[(2,4,1)]),(3,[(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,8,9,10,12,13,14,18,22,24,25,26,28,29,30,34,35,36,37,41,45,53,57,61],[0,1,4,5,7,11,15,16,17,19,20,21,23,27,31,32,33,38,39,40,42,43,44,46,47,48,49,50,51,52,54,55,56,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 16 16 (Nat.pow 2 38 - 1) 26 38 (Nat.pow 2 38) (mkRep 38 26) (Nat.pow 2 988 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[3,2,0,1,6,7,8,9,10,11,4,12,13,14,5,15]]
def stop_d_10 : List (List Nat) := [[w3,w0,w4,w1,w2,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 38 [0x601e31e251104030,0x1b0b2ea1e2911870,0x7e214b12e3b3e22b,0x1e3]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15987741034070902963
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 41) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127775__k13

theorem PEqualNP.Outside.V_meta_127775__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987741034070902963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987741034070902963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127775__k13.upper, PEqualNP.Outside.V_meta_127775__k13.lower⟩
