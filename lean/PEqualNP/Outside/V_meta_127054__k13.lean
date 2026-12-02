import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127054__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 14757395258967641292
def w2 := 17361641481138401520
def w3 := 9838263505978427528
def w4 := 11574427654092267680
def w5 := 723401728380766730
def w6 := 2459565876494606882
def w7 := 17506321826814554866
def w8 := 14902075604643794638
def w9 := 17216961135462248174
def w10 := 18085043209519168250
def w11 := 17294086455919964160
def w12 := 18374966859414961920
def w13 := 14178673876263027908
def w14 := 11719107999768421026
def w15 := 13889313184910721216
def w16 := 868082074056920076
def w17 := 4919131752989213764
def w18 := 3472328296227680304
def w19 := 18229723555195321596
def w20 := 3617008641903833650
def w21 := 6076574518398440532
def w22 := 5787213827046133840
def w23 := 768438411859724970
def w24 := 11577242446809702570
def w25 := 12249977906276641280
def w26 := 1080880403494997760
def w27 := 6845575888801652480
def w28 := 17654379923751630080
def w29 := 18082228416801733360
def w30 := 15046755950319947984
def w31 := 17651002172490708212
def w32 := 12731870419501494448
def w33 := 17072280789786094828
def w34 := 5497853135693827148
def w35 := 14468034567615334600
def w36 := 16927600444109941482
def w37 := 3038287259199220266
def w38 := 12153149036796881064
def w39 := 18384537154654240546
def w40 := 12252792698994076170
def w41 := 67555025218437360
def w42 := 15924971278159633664
def w43 := 18420003542893920160
def w44 := 5832250510525092080
def w45 := 17316604797659443280
def w46 := 47851476196393130
def w47 := 9982943851654580874
def w48 := 18388477864458649392
def w49 := 12288259087233755784
def w50 := 18432388630850633676
def w51 := 17348130476094714048
def w52 := 16204198715729174752
def w53 := 15914838024376868060
def w54 := 14699973487531969536
def w55 := 18446462603027742720
def w56 := 17361376567555522560
def w57 := 18062524867779689130
def w58 := 18216212550151634124
def w59 := 17063273453090303180
def w60 := 3612504973555937826
def w61 := 5764695485306654720
def w62 := 11529390970613309440
def w63 := 3458817291183992832
def w64 := 70369817935872250
def w65 := 6147507294877799760
def w66 := 18422818335611355050
def w67 := 18442521884633399280
def w68 := 17316340571271331840
def w69 := 18398611856975790080
def w70 := 6124988953138320640
def w71 := 10127624197330734220
def w72 := 12587190073825341102
def w73 := 13455272147882261178
def w74 := 14142644529479861316
def w75 := 12610271374108307200
def w76 := 11596945995831746800
def w77 := 3674993371882992384
def w78 := 14920371757290016266
def w79 := 17293822573213122560
def w80 := 18446744072837188608
def w81 := 14974415777465028302
def w82 := 1085102592486935050
def w83 := 1152921500446149632
def w84 := 17581828644697800704
def w85 := 922337200397143244
def w86 := 18446744073525002240
def w87 := 14987979559016647680
def w88 := 868294004855852236
def w89 := 18446744073692774400
def w90 := 14771806776902863872
def w91 := 18446744072870743552
def w92 := 14916149568214191616
def w93 := 18446516474785824768
def w94 := 14987979559050202624
def w95 := 18374686483949813760
def w96 := 18158513701802475520
def w97 := 18446744073659272192
def w98 := 14699749187159851008
def w99 := 3746713415867891712
def w100 := 17294086456003851520
def w101 := 17361376567639736320
def w102 := 13835269164803081216
def w103 := 18374702976624232960
def w104 := 18378925165700057610
def w105 := 3674937296789962752
def w106 := 13889313184978093252
def w107 := 3746770585305219072
def w108 := 18446519773320708096
def w109 := 14757170082422194176
def w110 := 18158738002174594048
def w111 := 18446744069414584320
def w112 := 18216159773610265804
def w113 := 18229670572495588556
def w114 := 4278255360
def w115 := 1152921500311879680
def w116 := 3746770586160857088
def w117 := 72057589742960640
def w118 := 1081144286201839360
def w119 := 14974203846598724106
def w120 := 17293822573218693120
def w121 := 13889101254111789056
def w122 := 18229723554386857164
def w123 := 17361641477096079360
def w124 := 18229723551085677772
def w125 := 13892479830006169804
def w126 := 4539908800844463872
def w127 := 67607801776582896
def w128 := 288006071484678144
def w129 := 14757395255666461900
def w130 := 3530594504656551936
def w131 := 18379136271932640778
def w132 := 14974204671232445134
def w133 := 14920160651057433098
def w134 := 3526372316419207664
def w135 := 17361376567639408640
def w136 := 3472328296244457776
def w137 := 18446744073608888320
def w138 := 4210752250
def w139 := 3675217672255110912
def w140 := 14700029562624999168
def w141 := 18446744072277895850
def w142 := 4611421101556173322
def w143 := 18446479160126671370
def w144 := 18446462601596108800
def w145 := 18374686482523750400
def w146 := 3689292520605548544
def w147 := 18446744072702968832
def w148 := 4611474907899887616
def w149 := 18432332555472391372
def w150 := 57646072948640972
def w151 := 4544130989920288522
def w152 := 14915938461981608448
def w153 := 4294901760
def w154 := 14920424533848162058
def w155 := 13835321941361227008
def w156 := 4557377906014882314
def w157 := 14916202344772337408
def w158 := 17361641480397309124
def w159 := 3435973836
def w160 := 1085102595788164814
def w161 := 18216159773611379916
def w162 := 922337200392686796
def w163 := 3472275313527947264
def w164 := 17510051430453490432
def w165 := 4126474240
def w166 := 14973624116208009164
def w167 := 1085366475277664010
def w168 := 14974468554023174094
def w169 := 13889102078745510084
def w170 := 1085314523353239246
def w171 := 3469659854
def w172 := 13835338434035646208
def w173 := 4543867107129559562
def w174 := 4394454390459350268
def w175 := 17293822573380894720
def w176 := 17361641481222288880
def w177 := 3472540227110826224
def w178 := 17361641481222615280
def w179 := 13835269164937300992
def w180 := 3746994886532923392
def w181 := 13889313184977831104
def w182 := 3472328296244523056
def w183 := 18084767257870336000
def w184 := 18014398513676288000
def w185 := 14771525306237779968
def w186 := 18014673391583296000
def w187 := 18158738002157816832
def w188 := 6148820867675914240
def w189 := 4543919883687705354
def w190 := 3458817291200770304
def w191 := 18374966857988876800
def w192 := 14757395255531667456
def w193 := 18446744072850558156
def w194 := 14699973488387620608
def w195 := 14757170083281174528
def w196 := 18229670572478745804
def w197 := 868294004923223244
def w198 := 868082077290777804
def w199 := 14974187289499795456
def w200 := 280375465148160
def w201 := 4539697694611880704
def w202 := 4557361348915953664
def w203 := 3301229764
def w204 := 4539697694678990592
def w205 := 3422604288
def w206 := 18374966855992357632
def w207 := 18229445395933298688
def w208 := 17293822573129236480
def w209 := 18158513701785698304
def w210 := 13835269164735971328
def w211 := 4278190080
def w212 := 18158790778715962368
def w213 := 1081144286285725440
def w214 := 216453157629263616
def w215 := 17510262536618963712
def w216 := 18374966858559310848
def w217 := 17509995355293351936
def w218 := 17578393774649966592
def w219 := 18446744072850505728
def w220 := 864971504121609984
def w221 := 3526372316402430192
def w222 := 18446744072635858944
def w223 := 18226345803934399728
def w224 := 18226067696211984384
def w225 := 864704322795998208
def w226 := 14699749188032200704
def w227 := 6124895494649937920
def w228 := 3746770588727823360
def w229 := 14699973484109365248
def w230 := 17294086456171626240
def w231 := 17361376567808163840
def w232 := 1085102592318504960
def w233 := 18446462598732840960
def w234 := 18446462602155393024
def w235 := 18374686479671623680
def w236 := 18374686483094175744
def w237 := 1080863910820577280
def w238 := 18374686480527261696
def w239 := 14699749188015489024
def w240 := 18446462602168762368
def w241 := 18389098001898405888
def w242 := 18226291996584102912
def w243 := 864915429028580352
def w244 := 18226345803113352192
def w245 := 864704326017272832
def w246 := 14699973488353017072
def w247 := 14757395259776105724
def w248 := 14757395255733783564
def w249 := 14920371757255805952
def w250 := 18378925165699399680
def w251 := 18446686902527511552
def w252 := 17721929451411927280
def w253 := 18446744070840647680
def w254 := 67818908009165040
def w255 := 17365032426538859772
def w256 := 17307386354731069488
def w257 := 18216159773593488588
def w258 := 922337200464252108
def w259 := 18446744073441116160
def w260 := 3742545098566545648
def w261 := 14767581289308552432
def w262 := 14770959040569474300
def w263 := 14703140132560309260
def w264 := 18374910783466294272
def w265 := 18432332554901966028
def w266 := 57646075230342348
def w267 := 14757395258954219520
def w268 := 3689348814738554880
def w269 := 17361641481122611200
def w270 := 1085102592570163200
def w271 := 18446744073456906480
def w272 := 3689573993864232960
def w273 := 18226349102469283824
def w274 := 18446744072837201664
def w275 := 1085086035472220160
def w276 := 18158790777910643712
def w277 := 14699973488337288192
def w278 := 14916149568180636672
def w279 := 18226332609794863344
def w280 := 855703296
def w281 := 18446744072837136384
def w282 := 3732583368597753036
def w283 := 17577814263302516976
def w284 := 18446744070270222336
def w285 := 3422617344
def w286 := 13889313184978092224
def w287 := 18374966855220593920
def w288 := 18446462598817054720
def w289 := 4557430888445127210
def w290 := 14974415776319703690
def w291 := 3689348813882916864
def w292 := 1152657617700129450
def w293 := 1085367506069793450
def w294 := 18374966855136706560
def w295 := 13835269165792952064
def w296 := 13889101255105511424
def w297 := 4557430887737720832
def w298 := 3435921408
def w299 := 18446462599591821312
def w300 := 17578661995559780352
def w301 := 14916149568230969088
def w302 := 18446744070270235392
def w303 := 4042322160
def w304 := 3674993375305596672
def w305 := 1080880407521591040
def w306 := 18374910784321932288
def w307 := 18432332555757604044
def w308 := 57646071807790284
def w309 := 18442505391958978800
def w310 := 1426085120
def w311 := 18446462598749552640
def w312 := 280379743338240
def w313 := 17577549349719638016
def w314 := 14771525307093417984
def w315 := 18446462599588478976
def w316 := 17577605424812667648
def w317 := 17577817558600397568
def w318 := 4543919883552830208
def w319 := 18229710309516177648
def w320 := 18158777584576425984
def w321 := 868068828377776128
def w322 := 18446744070273564672
def w323 := 3689292524041469952
def w324 := 14757170078986272768
def w325 := 18374966858559258624
def w326 := 3689573990428311552
def w327 := 14699749188015554304
def w328 := 14974203846565036032
def w329 := 13889101254246531072
def w330 := 71776123356119040
def w331 := 1431633920
def w332 := 18374966855136771840
def w333 := 17510259238084079616
def w334 := 17578658688232845552
def w335 := 14700029563480637184
def w336 := 18374966855992344576
def w337 := 4557377905880137728
def w338 := 17216961134316923562
def w339 := 922126094231669964
def w340 := 1152657617521213440
def w341 := 1085367506103487692
def w342 := 1085102595754478796
def w343 := 17361376567757688012
def w344 := 13527612320434006698
def w345 := 18389322302270537472
def w346 := 18446518897164091392
def w347 := 4899991162795873536
def w348 := 224300372131584
def w349 := 4919056694427058176
def w350 := 3675217671399472896
def w351 := 3689573114255048448
def w352 := 13835269164950670540
def w353 := 17293822573397606400
def w354 := 14974415777431342284
def w355 := 864916305201908940
def w356 := 864704326030642380
def w357 := 17510051430386381568
def w358 := 18446744069616749772
def w359 := 13889101254246583500
def w360 := 17293822573380960000
def w361 := 17510262533397689088
def w362 := 3674993375104267008
def w363 := 14974187289466109952
def w364 := 4539697694477660928
def w365 := 4557361348781211648
def w366 := 13889313185112837324
def w367 := 3458817291234325248
def w368 := 263882790731520
def w369 := 3472275313561632768
def w370 := 1081144286034067200
def w371 := 1085366475109236480
def w372 := 14699749187173272780
def w373 := 18446687778714209484
def w374 := 225179981368524
def w375 := 14754004313567183040
def w376 := 3688501078391795760
def w377 := 14771806776916233420
def w378 := 14757395255545037004
def w379 := 18432107378356518912
def w380 := 18389041704342847488
def w381 := 14757170083277832192
def w382 := 18374742555620291328
def w383 := 14699973488387607552
def w384 := 18446744072648442048
def w385 := 18229723550950883328
def w386 := 4244438268
def w387 := 18446744069616700428
def w388 := 18446744070223048752
def w389 := 14974415773995368448
def w390 := 17577817561837401072
def w391 := 13902824189954408688
def w392 := 3674993371027341312
def w393 := 855651072
def w394 := 14771750698387243008
def w395 := 3689292519746568192
def w396 := 858980352
def w397 := 14757451549668016128
def w398 := 17361641480329937088
def w399 := 1085102592520621068
def w400 := 17361641481340517628
def w401 := 17361641477904543792
def w402 := 18446744073441177600
def w403 := 14973571339666640844
def w404 := 13892690936171643084
def w405 := 17365598692207165440
def w406 := 18446744069666246400
def w407 := 17365863666171248640
def w408 := 18446744073456844800
def w409 := 1085367505901322240
def w410 := 14757395258765525184
def w411 := 3689348814691381296
def w412 := 18374966859163299840
def w413 := 18446462602775101440
def w414 := 18374966855388368640
def w415 := 18422818334185269930
def w416 := 18432388629994982604
def w417 := 57421774858276044
def w418 := 14757395259823292364
def w419 := 18446650248717314730
def w420 := 14757395259826621644
def w421 := 14757395255531719884
def s0_T := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w3,w4],[w5,w6]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w0,w2],[w6,w0,w2],[w4,w0,w1],[w5,w0,w1]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [4112]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w7],[w8,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w9,w2],[w6,w1,w2],[w1,w2,w10],[w5,w1,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 3380566053639302890
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s3_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,2,0,4,3]]
def s3_d_4 : List (List Nat) := [[w0,w1,w11,w2,w12]]
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [2]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 1 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 1) (nx := s3_x_4) (decHints s3_P 16 [3882421810951758560,578]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T := 9404222468949967490
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128]
def s4_QM : List Nat := [1,4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w5,w3],[w6,w4]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w3,w0,w2],[w6,w0,w2],[w4,w0,w1],[w5,w0,w1]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [272]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w0,w13],[w14,w1]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w0,w1],[w5,w0,w1],[w0,w15,w1],[w16,w0,w1]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 2170205185142300190
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16]
def s6_QM : List Nat := [1,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w9,w2]]
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w9,w2],[w1,w9,w2],[w9,w2],[w6,w1,w2],[w17,w0,w2]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 11140386617063807642
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,128]
def s7_QM : List Nat := [1,4,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[w18,w0]]
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w15,w2],[w0,w1,w19],[w18,w0,w1],[w18,w0,w2],[w18,w0]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T := 10995706271387654296
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128]
def s8_QM : List Nat := [1,2,4,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w20,w0],[w21,w1]]
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w1,w10],[w22,w0,w1],[w0,w1,w19],[w18,w0,w1]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T := 16918030148870662856
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T := 7668058320836127338
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64]
def s10_QM : List Nat := [1,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w0,w15]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w15,w1],[w0,w15,w2],[w0,w15],[w16,w0,w1],[w18,w0,w2]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T := 3312448069877378552
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (65280,4,[2,1,0],true) := mkSlice (w := 8) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (42405,4,[0,3,1],false) := mkEqSlice (src := 0) (dst := 2) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (3855,3,[1,3,0],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(52428,4,[0,2,3],false),(65280,4,[2,1,0],true),(13107,4,[2,0,3],false),(43690,4,[1,2,3],false),(42405,4,[0,3,1],false),(3855,3,[1,3,0],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,1)]),(2,[(0,1,2)]),(3,[]),(3,[(0,1,2)]),(2,[]),(4,[(2,0,2)]),(1,[(2,2,1)]),(0,[(2,0,1)]),(4,[]),(5,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,6,7,8,10,11,13],[0,1,2,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,64,128,256,1024,2048,8192]
def s12_QM : List Nat := [1,2,4,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,0,1,2,10,5,9,4,7,12,13,11,6,8,14,15],[16,17,18,21,19,20,22,23,24]]
def s12_d_3 : List (List Nat) := [[w23,w6,w2,w12],[w6,w24,w2,w12]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w3,w25,w2,w12],[w3,w0,w11,w2,w12],[w26,w3,w0,w2,w12],[w5,w6,w2,w12],[w6,w0,w11,w2,w12],[w26,w6,w0,w2,w12],[w27,w0,w1,w2,w12],[w0,w1,w2,w28,w12],[w0,w1,w2,w28],[w5,w25,w1,w2,w12],[w0,w1,w2,w29,w12],[w23,w0,w1,w2,w12],[w24,w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 29 [13295101103367533073,8248237684118696161,169]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 13 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w3,w0,w2,w12],[w6,w0,w2,w12],[w4,w0,w1,w2,w12],[w5,w0,w1,w2,w12],[w25,w0,w1,w2,w12],[w0,w1,w11,w2,w12],[w26,w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 13) (nx := s12_x_4) (decHints s12_P 138 [2967314848963440865,16176384577754013698,462613311296242865,440798275218452755,13123685465317249798,10019953140860586681,3521892678701756960,12701762842367034121,2468170654240962316,4270575940835934308,2368619]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 7 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 7) (nx := s12_x_5) (decHints s12_P 26 [12707755928507257237,795847497453212928,123]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T := 1736164148113840152
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16]
def s13_QM : List Nat := [1,2,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s13_d_2 : List (List Nat) := [[w3,w9,w2],[w0,w1,w7],[w0,w1,w30],[w0,w1,w31],[w0,w32,w1],[w0,w33,w2],[w34,w0,w2],[w0,w35,w2],[w20,w0,w2],[w5,w22,w1],[w1,w36,w2],[w37,w1,w2],[w38,w1,w2],[w21,w1,w2],[w16,w18,w0]]
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 15 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w3,w0,w1,w2],[w0,w1,w9,w2],[w6,w0,w1,w2],[w17,w0,w1,w2],[w4,w0,w1,w2],[w0,w1,w2,w10],[w5,w0,w1,w2],[w22,w0,w1,w2],[w0,w15,w1,w2],[w0,w1,w2,w19],[w16,w0,w1,w2],[w18,w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 15) (nx := s13_x_2) (decHints s13_P 18 [12734510242861429248,28423090]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 12 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 12) (nx := s13_x_3) (decHints s13_P 12 [204618808509216]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T := 3087264652482587352
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (255,3,[1,2,0],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(61680,4,[3,1,0],true),(43690,4,[1,3,2],false),(13107,4,[0,3,2],false),(52428,3,[0,2,3],false),(255,3,[1,2,0],false),(43605,4,[0,2,1],false),(52275,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(1,[(0,0,2)]),(2,[(3,0,2)]),(3,[]),(0,[(0,2,1)]),(1,[(0,2,1)]),(2,[(2,2,1)]),(2,[]),(1,[]),(0,[]),(4,[]),(5,[]),(6,[(2,2,1)]),(6,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,6,7,9,11,13],[0,1,2,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,64,128,512,2048,8192]
def s14_QM : List Nat := [1,2,4,32,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,3,2,7,8,10,9,4,14,5,11,15,16,17,6],[18,19,20,21,22,23,24,25,27,29,32,33,37,38,26,28],[30,31,34,35,36,39,40,41,12,13]]
def s14_d_3 : List (List Nat) := [[w0,w30,w12,w39],[w6,w37,w30,w12],[w23,w6,w2,w12],[w6,w40,w2,w12]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w3,w0,w11,w2,w12],[w41,w3,w0,w2,w12],[w0,w1,w30,w2,w12],[w0,w1,w30,w12],[w0,w1,w2,w12,w39],[w6,w0,w7,w12],[w6,w0,w30,w2,w12],[w6,w0,w30,w12],[w6,w0,w2,w12,w39],[w6,w0,w42,w2,w12],[w6,w0,w11,w2,w12],[w41,w6,w0,w2,w12],[w0,w1,w2,w12,w43],[w41,w4,w0,w1,w12],[w44,w0,w1,w2,w12],[w41,w25,w0,w1,w2],[w0,w1,w45,w2,w12],[w0,w1,w45,w12],[w46,w0,w1,w11,w2],[w46,w41,w0,w1,w2],[w47,w0,w1,w2,w12],[w0,w1,w2,w12,w48],[w49,w0,w1,w2,w12],[w0,w1,w11,w2,w50],[w41,w0,w1,w2,w50],[w0,w1,w51,w2,w12],[w23,w0,w1,w2,w12],[w40,w0,w1,w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 46 [108670369489031648,3103703278999835518,12691461511643675408,3877796]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 28 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w0,w2,w12],[w6,w0,w1,w2,w12],[w6,w0,w2,w12],[w4,w0,w1,w2,w12],[w25,w0,w1,w2,w12],[w46,w0,w1,w2,w12],[w18,w0,w1,w2,w12],[w0,w1,w2,w12,w50],[w0,w1,w11,w2,w12],[w41,w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 28) (nx := s14_x_4) (decHints s14_P 232 [5873067972258968900,8080039594373452113,1243915049802345248,148128690092392451,16166430191872618603,2525970394193925393,1153296853404881202,1246371622650473911,12907938231614853461,6129799710405755056,3460947121928884502,2612654045858532387,13961407558657843612,1999998152698104514,16174222598442301098,8516909204677265008,13020133811789961984,30071964356]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 10 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 10) (nx := s14_x_5) (decHints s14_P 26 [6175971361390966164,11235435110382126443,31415]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T := 3182967604875373612
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32]
def s15_QM : List Nat := [1,2,16,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[w1,w52],[w53,w2]]
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w1,w9,w2],[w6,w1,w2],[w4,w1,w2],[w22,w1,w2]]
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 2 [16]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [12816]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T := 3377751260921868000
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (43690,4,[2,3,1],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(43690,4,[2,3,1],false),(21845,4,[1,2,3],false),(61680,3,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[0,1,2],false),(52275,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,2,0)]),(0,[(0,2,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,4,1,6,2,3,8,5,9,7,10]]
def s16_d_4 : List (List Nat) := [[w0,w15,w1,w2,w12],[w0,w54,w1,w2,w12],[w0,w1,w11,w2,w12]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 7 [22152224]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 17 [12192237125032223200,305]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T := 11000209939735550120
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(13107,4,[2,0,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,11,12,15],[0,1,2,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,2048,4096,32768]
def s17_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 10 [279678382799458784]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T := 7704087667619293930
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s18_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2272]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T := 1880844493789993498
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16]
def s19_QM : List Nat := [1,4,32,64,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3]]
def s19_d_1 : List (List Nat) := [[w0,w32],[w36,w2]]
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 2 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w0,w9,w2],[w17,w0,w2],[w0,w15,w2],[w18,w0,w2]]
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 2) (nx := s19_x_1) (decHints s19_P 2 [16]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 4 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 4) (nx := s19_x_2) (decHints s19_P 4 [12816]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T := 4385447053763558620
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (61680,4,[1,3,0],true) := mkSlice (w := 4) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (52275,4,[1,0,2],false) := mkEqSlice (src := 1) (dst := 3) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[1,3,0],true),(52275,4,[1,0,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192]
def s20_QM : List Nat := [1,2,32,256,512,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s20_d_4 : List (List Nat) := [[w0,w54,w1,w2,w12],[w0,w1,w2,w12,w50]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 5 [132128]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 2 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 2) (nx := s20_x_4) (decHints s20_P 18 [5899999589615804896,4068150]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 4381119307276147916
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,4,12),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(2694881440,4,[1,3,4],false),(1426085120,4,[1,2,4],false),(1431633920,4,[1,2,3],false),(4042322160,6,[0,1,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,10,11,12,14,15,18,19,22,23,26,27,28,29],[0,1,4,5,8,9,13,16,17,20,21,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,64,128,1024,2048,4096,16384,32768,262144,524288,4194304,8388608,67108864,134217728,268435456,536870912]
def s21_QM : List Nat := [1,2,16,32,256,512,8192,65536,131072,1048576,2097152,16777216,33554432,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[1,0,2,3,4]]
def s21_d_6 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 28 [16213257923539636241,16159478542644682240,15912]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T := 786717036761512698
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,21,29),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(3422604288,3,[0,2,4],false),(855651072,3,[0,2,4],false),(3435921408,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,2,8,10,16,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728]
def s22_QM : List Nat := [1,4,256,1024,65536,262144,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4]]
def s22_d_4 : List (List Nat) := [[w0,w1,w11,w2,w55],[w0,w1,w56,w2,w12]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 2 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 2) (nx := s22_x_4) (decHints s22_P 13 [602545274618128]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T := 4389950722111454444
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s23_B s15_B s15_L (by decide +kernel)
def s23_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s23_QM : List Nat := [1,2,16,256,512,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s23_d_4 : List (List Nat) := [[w0,w54,w1,w2,w12],[w0,w1,w2,w12,w50]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 5 [132128]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 18 [5899999589615804896,4068150]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T := 1776697163244902568
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(13107,4,[2,0,3],false),(65280,5,[0,1,2],false),(61680,4,[0,1,3],false),(39321,4,[0,2,3],false),(43690,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,0),(0,0,2)]),(1,[(0,0,2),(1,3,1)]),(2,[(1,0,1)]),(1,[(2,0,1),(3,3,2)]),(3,[(0,1,2)]),(0,[]),(0,[(0,1,0)]),(1,[]),(0,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(2,[(3,1,2)]),(3,[]),(4,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(0,[(3,1,0)]),(1,[(3,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,32,128,2048,4096]
def s24_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 20 20 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,5,1,7,17,14,8,21,13,0,4,10,20,23,24,9],[22,25,29,6,26,27,28,30,32,16,19,31,15,33,3,11],[12,18,34,35,36,37,38,39]]
def s24_d_2 : List (List Nat) := [[w33,w11,w57],[w23,w33,w11]]
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [9]) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w0,w1,w52,w11],[w6,w18,w0,w11],[w4,w0,w33,w11],[w0,w1,w33,w11],[w0,w33,w11],[w34,w4,w0,w11],[w4,w1,w11,w57],[w23,w4,w1,w11],[w47,w0,w1,w11],[w18,w0,w11,w58],[w0,w59,w11,w2],[w60,w0,w11,w2],[w23,w61,w1,w2]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 11 [2130520435132818]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 13 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w1,w52,w2,w12],[w0,w1,w9,w11,w2],[w0,w1,w30,w2,w12],[w6,w18,w0,w2,w12],[w6,w0,w1,w11,w2],[w4,w0,w33,w2,w12],[w0,w1,w33,w2,w12],[w0,w33,w2,w12],[w34,w4,w0,w2,w12],[w18,w4,w0,w1,w12],[w4,w0,w1,w11],[w0,w1,w53,w2,w12],[w47,w0,w1,w2,w12],[w18,w0,w1,w11],[w62,w0,w1,w11,w2],[w0,w1,w11,w2,w57],[w23,w0,w1,w11,w2],[w61,w0,w1,w11,w2],[w0,w1,w11,w2,w58],[w63,w0,w1,w11,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 13) (nx := s24_x_3) (decHints s24_P 70 [12785902976654574002,7714142459311337637,2552313601783236785,2522222137405315993,3514667307458001782,13981352134939881504,1476]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 20 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w1,w9,w2,w12],[w6,w0,w1,w2,w12],[w4,w0,w1,w2,w12],[w22,w0,w1,w2,w12],[w18,w0,w1,w2,w12],[w0,w1,w11,w2]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 20) (nx := s24_x_4) (decHints s24_P 140 [2040132486760896529,9633208502404805922,4317565222043904802,1277767449528303851,24972866992780469,1153115829071805253,6252318053350315276,1225220258989868293,72417901830415099,10123075701734297524,14320431141385186460,975699984492]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 6 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 6) (nx := s24_x_5) (decHints s24_P 22 [4692243611611394481,531524534604721]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T := 110525691988585096
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(252645135,7,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,9,11,13,15,19,23,24],[0,1,2,4,5,6,8,10,12,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,512,2048,8192,32768,524288,8388608,16777216]
def s25_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T := 783638292533873376
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (43605,4,[1,0,2],false) := mkEqSlice (src := 0) (dst := 3) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[1,0,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,64,128,512,2048]
def s26_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s26_d_3 : List (List Nat) := [[w64,w0,w1,w2],[w23,w1,w2,w12],[w65,w1,w2,w12],[w41,w26,w0,w1]]
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 4 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w4,w0,w1,w2,w12],[w0,w1,w2,w10,w12],[w5,w0,w1,w2,w12],[w22,w0,w1,w2,w12],[w25,w0,w1,w2,w12],[w0,w1,w2,w12,w66],[w0,w1,w11,w2,w12],[w0,w1,w2,w12,w67],[w41,w0,w1,w2,w12],[w26,w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 4) (nx := s26_x_3) (decHints s26_P 34 [1153388866875524880,72446891250424587,12547]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 21 [1162556710596121312,2171216373749216]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 783902244044077808
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(572662306,4,[2,3,4],false),(2290649224,4,[2,3,4],false),(4294901760,6,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,21,22,23,25,27],[0,1,2,3,8,10,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,2097152,4194304,8388608,33554432,134217728]
def s27_QM : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,1]]
def s27_d_6 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 11 [13696112779472166880]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T := 3087493007303834248
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (2863267840,4,[1,3,2],false) := mkSlice (w := 17) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (2857740885,5,[0,2,4,1],false) := mkEqSlice (src := 0) (dst := 3) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (858993459,6,[3,0,2,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(1145324612,4,[2,3,4],false),(2863267840,4,[1,3,2],false),(4042322160,7,[0,1,3,4],false),(2857740885,5,[0,2,4,1],false),(4294901760,7,[0,1,2,3],false),(858993459,6,[3,0,2,4],false),(3435973836,6,[0,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(0,1,2)]),(2,[(2,0,2),(3,4,3)]),(0,[]),(1,[]),(3,[]),(2,[(0,0,2),(1,0,2)]),(2,[(2,0,2)]),(4,[(2,0,3),(3,4,2)]),(4,[(2,0,3)]),(5,[]),(2,[(2,0,1)]),(2,[(0,0,1)]),(4,[(0,0,1)]),(6,[]),(4,[(2,0,1)]),(2,[(0,0,2)]),(4,[(0,0,3)]),(2,[(1,0,2)]),(5,[(1,1,0)]),(2,[(3,0,2)]),(5,[(3,1,0)]),(2,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,22,23,25,27,29],[0,1,2,4,5,6,8,10,16,17,18,21,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,33554432,134217728,536870912]
def s28_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 24 24 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,0,4,1,2,7,10,14,9,11,12,16,20,6,22,8],[18,24,23,5,17,13,15,19,25,26,21,27,28,29]]
def s28_d_5 : List (List Nat) := [[w0,w1,w68,w45,w12]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 6 [71512545]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w25,w1,w2,w12,w66,w55],[w0,w1,w45,w12,w55],[w0,w1,w2,w12,w69]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 1) (nx := s28_x_5) (decHints s28_P 89 [1156882130216362035,221541779316609281,12985374371504783617,1158748026717812404,4616207279297138945,9835370108791357761,34]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 3 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w3,w0,w2,w12,w55],[w6,w0,w2,w12,w55],[w25,w0,w1,w2,w12,w55],[w0,w1,w2,w12,w66,w55],[w46,w0,w1,w2,w12,w55],[w70,w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 3) (nx := s28_x_6) (decHints s28_P 390 [432915137121618272,2467587775352930818,10419366225156156330,144686317560071943,13517873408662176258,1157442765408287522,1297056484076819456,1009088960024124160,1157442700732924267,795777085591261200,2493634145495485227,7710215545613918363,193754969225241344,9855345271550155,12838455404518388338,16150527680245281845,5121740752696096,4707391912867332353,108664739005838592,1158569700404148238,72410537540498144,5928237209715015937,247733314775425668,1009283793449870882,3472841699219415843,122128851057967152,16262554471178940443,38692860402465]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 6 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 6) (nx := s28_x_7) (decHints s28_P 44 [16950235336271165110,8455081176546941964,4274959738334508662,2173217837647163]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T := 9114861777597660798
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,64]
def s29_QM : List Nat := [1,128]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 3 6 2 4 1365 4095 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s29_d_2 : List (List Nat) := [[w3,w9,w2],[w0,w1,w7],[w0,w1,w30],[w0,w1,w31],[w0,w32,w1],[w4,w1,w10],[w0,w8,w2],[w0,w13,w2],[w0,w53,w2],[w71,w0,w2],[w0,w15,w19],[w72,w1,w2],[w14,w1,w2],[w73,w1,w2],[w47,w1,w2]]
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 15 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w3,w0,w1,w2],[w0,w1,w9,w2],[w6,w0,w1,w2],[w17,w0,w1,w2],[w4,w0,w1,w2],[w0,w1,w2,w10],[w5,w0,w1,w2],[w22,w0,w1,w2],[w0,w15,w1,w2],[w0,w1,w2,w19],[w16,w0,w1,w2],[w18,w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 15) (nx := s29_x_2) (decHints s29_P 18 [802390081202897664,3877659]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 12 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 12) (nx := s29_x_3) (decHints s29_P 12 [196441185604656]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T := 7992322441884626666
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(61680,4,[0,1,3],false),(42405,4,[0,1,3],false),(52428,5,[0,2,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[]),(2,[(3,0,1),(3,3,2)]),(3,[]),(2,[(3,0,2),(3,3,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(0,[]),(3,[(0,0,2)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s30_QM : List Nat := [1,4,16,256,4096,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 16 16 63 10 6 64 18300341342965825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[4,1,2,3,7,8,15,12,16,11,5,10,13,14,20,17],[18,19,24,0,6,9,21,22,23,25,26]]
def s30_d_3 : List (List Nat) := [[w0,w74,w2,w12]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [139]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w62,w0,w1,w2,w12],[w27,w0,w1,w2,w12],[w0,w75,w1,w2,w12],[w0,w75,w1,w2],[w22,w0,w1,w11,w12],[w44,w0,w1,w2,w12],[w76,w0,w1,w2,w12],[w76,w0,w1,w12],[w70,w0,w1,w11,w2],[w0,w1,w2,w57,w12],[w23,w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 17 [9444363570412315425,39696]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 11 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w4,w0,w1,w2,w12],[w22,w0,w1,w2,w12],[w25,w0,w1,w2,w12],[w70,w0,w1,w2,w12],[w0,w1,w11,w2,w12]]
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 11) (nx := s30_x_4) (decHints s30_P 111 [1248816545669526545,4758936056336031298,797720336297754658,1770821752053608629,4786077241998257,9060317851572876087,16969698639648710768,12910468521304740603,4749950644661074]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 5 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 5) (nx := s30_x_5) (decHints s30_P 28 [7399420461464446022,5765650272481469766]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T := 3313573986964352508
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (65280,4,[2,1,0],true) := mkSlice (w := 8) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(65280,4,[2,1,0],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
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
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,4,5,6,7,8,10,11,13],[0,1,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,8192]
def s31_QM : List Nat := [1,2,512,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,2,3,1]]
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 10 [530368660636416]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T := 3232507956702227676
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,1,0],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,6,7,10,11,13],[0,1,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,16,64,128,1024,2048,8192]
def s32_QM : List Nat := [1,2,32,256,512,4096,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2]]
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 12 [4478233198366560736]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T := 3232736586401381580
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (808464432,4,[3,0,4],false) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (2857740885,7,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (858980352,4,[2,0,3],false) := mkSlice (w := 16) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(808464432,4,[3,0,4],false),(2857740885,7,[1,2,0,4],false),(2863311530,5,[1,2,3,4],false),(858980352,4,[2,0,3],false),(2852170240,4,[1,2,4],false),(4042322160,6,[0,1,3,4],false),(4294901760,6,[0,1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,2,0)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,18,19,20,22,23,26,27,29],[0,1,4,5,8,9,16,17,21,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,67108864,134217728,536870912]
def s33_QM : List Nat := [1,2,16,32,256,512,65536,131072,2097152,16777216,33554432,268435456,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 8 8 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,0,4,6,3,2,5,7,8,9]]
def s33_d_6 : List (List Nat) := [[w1,w9,w2,w12,w55],[w77,w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 35 [16439357263874752737,2657230798148771329,9638344734662686]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 2 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 2) (nx := s33_x_6) (decHints s33_P 34 [445301582508988433,3603777135366504969,402032]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T := 12148645368448985240
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (61680,4,[1,3,0],true) := mkSlice (w := 4) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (255,4,[0,1,2],false) := mkSlice (w := 0) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(13107,4,[2,0,3],false),(61680,4,[1,3,0],true),(255,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,7,11,13,15],[0,1,2,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,16,128,2048,8192,32768]
def s34_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2]]
def s34_d_5 : List (List Nat) := [[w0,w1,w2,w12]]
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 10 [279678382799458784]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T := 3377957969107938016
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (2863267840,4,[2,3,1],false) := mkSlice (w := 17) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s35_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s35_B s16_B s16_L (by decide +kernel)
def s35_Z : List SliceD := [(1431633920,4,[1,2,3],false),(2863267840,4,[2,3,1],false),(3435973836,6,[0,2,3,4],false),(4278255360,6,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[5,6,7,9,11,13,14,15,21,22,23,25,26,27,29],[0,1,2,3,4,8,10,12,16,17,18,19,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s35_QM : List Nat := [1,2,4,8,16,256,1024,4096,65536,131072,262144,524288,1048576,16777216,268435456,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,2,3,1,4]]
def s35_d_7 : List (List Nat) := [[w0,w1,w2,w12,w55]]
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 32 [1288082476952989744,154248570203078782,544]) s35_cfg (LevelN_nil true s35_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def stop_T := 4394665496625073152
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,25,29),(3,2,10),(4,8,24),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,3,1,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297641732488560640,4,[1,2,3],false) := mkSlice (w := 49) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1080863910820577280,4,[0,5,1],true) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (251662080,4,[1,0,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (361695345157406720,4,[1,5,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4278190080,4,[1,2,0],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (11529390970613309440,4,[5,1,4],false) := mkSlice (w := 13) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (9838113388281462784,3,[5,3,2],false) := mkSlice (w := 19) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6124988951712235520,4,[1,2,4],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,4,[1,5,2,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2863267840,4,[3,1,2],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574251045037015040,3,[5,3,1],false) := mkSlice (w := 21) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1347440720,4,[3,1,4],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988953138320640,7,[5,2,1,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148820867675914240,7,[5,2,3,1],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,3,4],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297641735351828480,6,[5,3,1,2],false) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (361700864190383365,6,[1,5,3,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12249977903424471040,4,[1,2,4],false) := mkSlice (w := 41) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14757395256390660915,7,[0,1,3,4,2],false) := mkEqSlice (src := 1) (dst := 5) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229764173535182848,3,[2,3,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14757395258967641292,6,[5,0,3,2,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12249977906276641280,6,[5,1,2,4],false) := mkSlice (w := 9) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (9259542123273814144,3,[5,3,4],false) := mkSlice (w := 7) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11574427654092267680,6,[5,3,1,4],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (14106333703424951235,8,[1,5,0,3,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1224997790627664128,3,[2,4,5],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14714328930390887475,7,[5,0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2694881440,4,[3,1,4],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,2,3,1,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (17361641477348724495,8,[0,2,3,1,4],false) := mkEqSlice (src := 2) (dst := 5) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1085086035472220160,6,[1,5,3,0],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,3,1,2,4],false) := mkSlice (w := 1) stop_B s35_B s35_L (by decide +kernel)
def stop_Z : List SliceD := [(5787213827046133840,6,[5,3,1,4],false),(252641280,4,[3,0,1],false),(12297641732488560640,4,[1,2,3],false),(1080863910820577280,4,[0,5,1],true),(251662080,4,[1,0,4],false),(361695345157406720,4,[1,5,3],false),(4278190080,4,[1,2,0],true),(11529390970613309440,4,[5,1,4],false),(9838113388281462784,3,[5,3,2],false),(6124988951712235520,4,[1,2,4],false),(187647121205930,4,[1,5,2,3],false),(2863267840,4,[3,1,2],false),(11574251045037015040,3,[5,3,1],false),(1347440720,4,[3,1,4],false),(2852170240,4,[1,2,4],false),(6124988953138320640,7,[5,2,1,4],false),(6148820867675914240,7,[5,2,3,1],false),(4629771061636907072,3,[5,3,4],false),(12297641735351828480,6,[5,3,1,2],false),(361700864190383365,6,[1,5,3,4],false),(12249977903424471040,4,[1,2,4],false),(14757395256390660915,7,[0,1,3,4,2],false),(1229764173535182848,3,[2,3,5],false),(14757395258967641292,6,[5,0,3,2,4],false),(12249977906276641280,6,[5,1,2,4],false),(9259542123273814144,3,[5,3,4],false),(11574427654092267680,6,[5,3,1,4],false),(14106333703424951235,8,[1,5,0,3,4],false),(1224997790627664128,3,[2,4,5],false),(14714328930390887475,7,[5,0,1,2,4],false),(2694881440,4,[3,1,4],false),(6148914691236517205,9,[5,2,3,1,4],false),(17361641477348724495,8,[0,2,3,1,4],false),(1085086035472220160,6,[1,5,3,0],false),(12297829382473034410,8,[5,3,1,2,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,1),(3,4,0),(0,1,3),(1,5,6)]),(0,[(0,2,1),(0,1,3),(3,5,0),(1,6,4)]),(1,[]),(2,[(0,0,2)]),(3,[(1,0,1)]),(0,[(0,2,1),(1,4,0),(0,1,3)]),(4,[(3,1,2)]),(2,[(0,1,2)]),(5,[(3,1,2)]),(6,[(3,1,2)]),(5,[]),(0,[(0,2,1),(3,4,0),(0,1,3)]),(0,[(0,2,1),(0,1,3),(1,5,0)]),(7,[]),(0,[(0,2,1),(0,1,3),(3,5,0)]),(8,[]),(5,[(1,1,2)]),(2,[(2,1,2)]),(9,[]),(2,[]),(0,[(0,2,3)]),(10,[]),(0,[(0,2,1),(1,4,0)]),(4,[]),(7,[(1,1,0)]),(11,[]),(0,[(0,2,1),(3,4,0)]),(12,[]),(13,[]),(13,[(0,1,0),(0,0,2)]),(14,[]),(15,[(0,3,0),(1,2,4)]),(15,[(0,3,0),(2,2,4)]),(9,[(0,1,2)]),(16,[(3,1,0),(2,3,4)]),(0,[(0,1,3),(1,4,0)]),(17,[]),(0,[(0,1,3),(3,4,0)]),(3,[]),(6,[(1,2,1)]),(18,[]),(19,[(0,0,2),(0,2,3)]),(20,[]),(20,[(0,0,2)]),(6,[]),(15,[]),(15,[(0,3,0)]),(21,[(1,0,1),(3,4,5)]),(16,[(3,1,0),(1,4,3)]),(18,[(2,2,1)]),(22,[]),(0,[(3,3,1),(0,1,3)]),(23,[(0,2,4)]),(15,[(0,2,3)]),(24,[]),(18,[(0,2,1)]),(21,[(1,0,4)]),(19,[(0,2,3)]),(15,[(0,2,3),(3,4,3)]),(15,[(0,2,3),(2,3,0)]),(21,[(3,0,2)]),(25,[]),(16,[(0,3,2)]),(16,[(0,3,2),(2,2,0)]),(21,[(3,0,3)]),(26,[(2,2,0)]),(16,[(3,3,2)]),(16,[(2,2,0)]),(0,[]),(21,[(1,0,1)]),(16,[(3,1,0)]),(27,[(0,3,4)]),(0,[(0,2,1),(0,1,3)]),(0,[(0,2,1),(2,1,0)]),(28,[]),(0,[(0,1,3)]),(26,[(2,3,0)]),(0,[(3,3,1)]),(0,[(0,1,3),(2,1,0)]),(27,[(2,0,3)]),(23,[]),(15,[(0,1,0)]),(15,[(3,1,0)]),(15,[(3,2,3)]),(29,[(2,2,4)]),(15,[(1,2,3)]),(9,[(0,0,2)]),(21,[(0,2,3)]),(21,[(2,2,3)]),(26,[]),(30,[]),(19,[]),(16,[(1,3,0)]),(16,[(2,3,0)]),(16,[]),(26,[(0,2,3)]),(31,[(2,0,3)]),(31,[(0,3,0)]),(32,[(2,0,1)]),(31,[(3,1,0)]),(33,[]),(0,[(0,2,1)]),(0,[(3,2,1)]),(23,[(0,3,2)]),(31,[(3,3,0),(3,5,2)]),(31,[(3,3,0),(3,5,4)]),(31,[(0,3,0),(1,3,0)]),(21,[]),(27,[]),(34,[]),(31,[(3,0,3)]),(31,[(1,3,0)]),(31,[(0,1,0)]),(31,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,14,15,24,27,28,29,34,35,36,37,38,39,42,43,44,45,46,47,50,51,52,53,54,55,58,59,60,61],[0,1,2,3,4,5,6,7,8,9,12,13,16,17,18,19,20,21,22,23,25,26,30,31,32,33,40,41,48,49,56,57,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,16384,32768,16777216,134217728,268435456,536870912,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,1073741824,2147483648,4294967296,8589934592,1099511627776,2199023255552,281474976710656,562949953421312,72057594037927936,144115188075855872,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 114 114 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,13,18,23,4,3,6,15,38,9,21,19,10,45,44,50],[40,28,36,68,30,5,25,27,80,8,54,91,20,53,42,7],[94,62,100,74,89,52,43,83,22,66,109,58,24,34,114,115],[33,61,124,116,120,122,75,126,119,123,141,121,131,153,125,132],[133,35,117,118,128,138,140,156,177,194,200,401,127,130,137,150],[154,158,168,191,195,215,216,72,400,129,134,146,148,155,159,160],[161,162,163,165,166,172,185,196,198,206,211,214,227,338,12,135],[139,142,145,149,170,173,174,175,178,183,186,187,192,193,197,209],[212,218,225,276,329,332,333,369,107,136,144,151,152,157,164,167],[169,171,29,180,184,190,210,226,294,300,336,342,358,359,360,56],[415,435,104,105,26,143,188,189,199,201,202,203,204,217,221,41],[233,235,241,254,258,277,278,280,283,330,334,343,348,350,352,354],[366,368,59,65,81,399,402,404,425,457,147,179,181,182,207,208],[213,219,222,224,229,234,249,250,251,256,259,260,267,273,275,279],[282,284,285,286,287,295,296,307,317,318,321,324,326,327,335,339],[347,349,351,356,357,361,362,363,364,365,374,71,380,396,397,398],[403,407,413,419,423,444,92,176,205,220,223]]
def stop_d_3 : List (List Nat) := [[w1,w78,w79,w80],[w1,w81,w79,w80],[w82,w83,w1,w79],[w82,w54,w1,w84],[w85,w82,w54,w86],[w82,w1,w87,w79],[w88,w82,w54,w89],[w88,w82,w54,w86],[w85,w82,w54,w89],[w82,w1,w90,w79],[w1,w81,w79,w91],[w85,w81,w12,w86],[w82,w1,w92,w93],[w82,w1,w94,w95],[w85,w81,w12,w89],[w82,w1,w96,w97]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [72302854084231391]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 16 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w82,w98,w1,w95,w80],[w82,w98,w54,w1,w89],[w82,w99,w1,w95,w80],[w54,w1,w79,w2,w80],[w1,w78,w100,w55,w80],[w1,w78,w101,w12,w80],[w82,w1,w78,w95,w80],[w82,w102,w1,w95,w80],[w82,w54,w1,w79,w80],[w82,w54,w1,w103,w80],[w82,w54,w1,w104,w80],[w82,w105,w1,w95,w80],[w1,w79,w2,w80],[w1,w79,w101,w2,w80],[w1,w79,w2,w95,w80],[w1,w81,w100,w55,w80],[w1,w81,w101,w12,w80],[w82,w1,w81,w95,w80],[w82,w106,w1,w95,w80],[w82,w1,w79,w80],[w82,w1,w79,w101,w80],[w82,w1,w104,w80],[w82,w1,w79,w95,w80],[w107,w1,w78,w101,w12],[w82,w107,w54,w1,w79],[w82,w54,w1,w108],[w82,w54,w109,w1,w89],[w1,w79,w2,w110,w111],[w54,w79,w2,w112,w111],[w85,w54,w79,w2,w111],[w54,w1,w79,w2,w86],[w54,w79,w2,w113,w111],[w88,w54,w79,w2,w111],[w54,w1,w101,w2,w86],[w54,w1,w78,w79,w111],[w88,w78,w12,w55,w111],[w78,w101,w113,w12,w111],[w88,w78,w101,w12,w111],[w114,w1,w78,w101,w111],[w54,w1,w81,w79,w111],[w82,w1,w79,w110,w111],[w82,w54,w79,w112,w111],[w85,w82,w54,w79,w111],[w82,w54,w1,w79,w86],[w82,w115,w54,w1,w79],[w82,w54,w113,w95,w111],[w88,w82,w54,w95,w111],[w82,w54,w1,w101,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 16) (nx := stop_x_3) (decHints stop_P 85 [13452502615462728784,12325906551666291674,16488915923700200646,5497957926158260912,17589745032697009350,16068858825228922893,14608187100945010688,1924113736233858036,3744760320146320205,4584063950109806412,2515]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w82,w54,w79,w113,w111],[w88,w82,w54,w79,w111],[w82,w54,w1,w101,w86],[w82,w116,w54,w1,w55],[w82,w1,w110,w95,w111],[w82,w54,w112,w95,w111],[w85,w82,w54,w95,w111],[w82,w54,w1,w79,w89],[w117,w82,w54,w1,w79],[w82,w116,w54,w1,w95],[w82,w54,w1,w90,w95],[w82,w1,w90,w95],[w118,w1,w119,w12,w111],[w82,w1,w119,w12,w89],[w1,w120,w2,w110,w111],[w121,w101,w122,w12,w111],[w121,w123,w113,w12,w111],[w1,w101,w123,w110,w111],[w1,w101,w124,w12,w111],[w125,w1,w79,w2,w111],[w126,w2,w113,w12,w111],[w127,w1,w101,w110,w111],[w1,w101,w2,w110,w97],[w128,w1,w101,w2,w110],[w1,w81,w100,w55,w91],[w1,w92,w81,w79,w111],[w85,w81,w12,w55,w111],[w81,w79,w112,w12,w111],[w85,w81,w79,w12,w111],[w118,w1,w81,w79,w111],[w1,w81,w79,w12,w86],[w115,w1,w81,w79,w12],[w114,w1,w81,w79,w111],[w118,w1,w81,w95,w111],[w1,w81,w101,w12,w89],[w81,w79,w113,w12,w111],[w1,w81,w101,w12,w91],[w85,w81,w101,w12,w111],[w1,w81,w101,w12,w86],[w129,w81,w101,w12,w111],[w82,w1,w81,w95,w91],[w82,w1,w92,w95,w91],[w82,w130,w1,w92,w95],[w82,w1,w92,w55,w89],[w82,w1,w92,w95,w89],[w117,w82,w1,w92,w95],[w85,w81,w95,w12,w111],[w1,w81,w79,w12,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 16) (nx := stop_x_3) (decHints stop_P 50 [12488498482443692971,4975915600056238911,2183916034739732703,5476673978254183424,1094647228209828063,1292758870182921875,76609807]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w117,w1,w81,w79,w12],[w85,w82,w1,w12,w86],[w82,w125,w1,w79,w111],[w82,w1,w96,w110,w111],[w82,w1,w110,w55,w97],[w128,w82,w1,w110,w55],[w88,w82,w1,w12,w89],[w82,w125,w1,w95,w111],[w82,w126,w113,w12,w111],[w1,w101,w110,w131,w111],[w82,w1,w101,w110,w97],[w128,w82,w1,w101,w110],[w88,w82,w1,w12,w86],[w118,w1,w132,w12,w111],[w85,w82,w1,w12,w89],[w82,w1,w133,w12,w89],[w114,w134,w1,w135,w111],[w114,w136,w1,w79,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 16) (nx := stop_x_3) (decHints stop_P 18 [11317017969018482937,17675521389099016055,28681761792]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 114 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w54,w1,w2,w95,w137],[w138,w139,w1,w2,w95,w111],[w138,w140,w1,w2,w95,w111],[w18,w121,w1,w101,w12,w111],[w88,w18,w1,w101,w12,w111],[w82,w77,w54,w1,w55,w80],[w82,w77,w107,w54,w1,w55],[w82,w98,w1,w12,w55,w80],[w98,w1,w2,w95,w141,w80],[w82,w98,w54,w1,w95,w111],[w98,w54,w1,w2,w141,w89],[w82,w1,w133,w12,w55,w111],[w82,w99,w1,w12,w55,w80],[w99,w1,w2,w95,w141,w80],[w82,w99,w54,w1,w95,w111],[w82,w142,w1,w12,w55,w111],[w54,w1,w100,w2,w55,w80],[w54,w1,w101,w2,w12,w80],[w82,w54,w1,w2,w95,w80],[w82,w1,w78,w12,w55,w80],[w82,w102,w1,w12,w55,w80],[w82,w54,w1,w100,w55,w80],[w82,w54,w1,w12,w143,w80],[w82,w54,w1,w101,w12,w80],[w82,w54,w1,w95,w55,w80],[w82,w54,w1,w95,w80],[w54,w1,w2,w95,w144,w80],[w105,w1,w2,w95,w141,w80],[w54,w1,w2,w145,w95,w80],[w1,w100,w2,w55,w80],[w1,w101,w2,w12,w80],[w82,w1,w2,w95,w80],[w82,w1,w81,w12,w55,w80],[w82,w106,w1,w12,w55,w80],[w82,w1,w100,w55,w80],[w82,w1,w101,w12,w80],[w82,w1,w95,w80],[w1,w2,w145,w95,w80],[w82,w107,w1,w78,w12,w55],[w82,w107,w102,w1,w12,w55],[w82,w107,w54,w1,w100,w55],[w82,w107,w54,w1,w101,w12],[w82,w107,w54,w1,w95],[w54,w1,w2,w108,w141],[w82,w54,w109,w1,w95,w111],[w54,w109,w1,w2,w141,w89],[w82,w146,w54,w1,w95,w111],[w54,w1,w79,w2,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 268 [8120625791429923044,11034950746579666204,11594751480889101629,18284735188856225216,18066950405043457904,17298075328104226176,14829754135838907520,11361272158229998861,15680082387078746027,17583259255156307347,15330773528677178416,1293952624537756876,1084992941988932822,13378846644866071769,1090431993909040426,14180038410365894081,5497858257266533581,6980788113901470239,1129028143335726879,5740756889612909233,3529014314611200254,12362954184853116194,18286358262296237483,10877072301269929110,1007399902125275503,6049625547814795696,6079386589258081940,12752803883932538175,1360052]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w54,w1,w79,w2,w111],[w54,w1,w101,w2,w95,w111],[w54,w101,w2,w113,w12,w111],[w88,w54,w101,w2,w12,w111],[w54,w1,w79,w101,w2,w111],[w54,w1,w79,w2,w95,w111],[w102,w1,w78,w12,w55,w111],[w54,w1,w78,w100,w55,w111],[w54,w1,w78,w101,w12,w111],[w82,w54,w1,w78,w95,w111],[w106,w1,w78,w12,w55,w111],[w1,w78,w101,w12,w55,w111],[w1,w78,w101,w12,w111],[w114,w82,w1,w78,w55,w111],[w82,w102,w54,w1,w95,w111],[w102,w1,w81,w12,w55,w111],[w82,w102,w1,w12,w55,w147],[w82,w148,w102,w1,w12,w55],[w114,w82,w102,w1,w55,w111],[w54,w1,w81,w100,w55,w111],[w54,w1,w81,w101,w12,w111],[w82,w54,w1,w81,w95,w111],[w82,w106,w54,w1,w95,w111],[w82,w54,w1,w79,w55,w111],[w82,w54,w1,w79,w111],[w82,w54,w1,w103,w111],[w82,w54,w113,w12,w55,w111],[w88,w82,w54,w12,w55,w111],[w82,w54,w1,w101,w95,w111],[w82,w54,w101,w113,w12,w111],[w88,w82,w54,w101,w12,w111],[w82,w54,w1,w79,w101,w111],[w114,w82,w54,w1,w101,w111],[w82,w54,w1,w55,w89],[w82,w54,w1,w104,w111],[w82,w54,w1,w79,w95,w111],[w82,w105,w54,w1,w95,w111],[w82,w54,w1,w95,w89],[w117,w82,w54,w1,w95],[w116,w54,w1,w2,w55,w141],[w116,w54,w1,w2,w95,w141],[w54,w1,w90,w2,w95,w141],[w1,w90,w2,w95,w141],[w54,w2,w145,w95,w149,w111],[w150,w54,w2,w145,w95,w111],[w88,w77,w101,w2,w12,w111],[w88,w82,w77,w12,w55,w111],[w88,w82,w77,w101,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 292 [7407690277857262916,1217848880388306495,18034261234297533686,1296118257665982835,1805734513050056511,15929565137363814036,12365144252004373279,26812629905343472,10525300865159455006,1301291936099876879,1220793198001435167,1366082111282000299,17430787708948642481,11598111609887509329,1252548662945444399,5815815079217179563,9508280739595654217,4824251350348534831,17732469409036849905,3454820276659236613,3742796887525126902,17677987831583036223,4940919017907621762,14669060800212367741,6195028331832796409,4554257636935338303,4990081077323587395,5350174063615370736,10661392568593473342,17752984157572825156,1026828821622678690,1004849234115706779,4354]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w139,w1,w101,w2,w12,w111],[w82,w139,w1,w2,w95,w111],[w82,w151,w1,w12,w55,w111],[w82,w139,w1,w101,w12,w111],[w82,w139,w1,w95,w111],[w82,w140,w109,w1,w12,w111],[w118,w109,w1,w2,w12,w111],[w1,w119,w100,w12,w55,w111],[w1,w119,w101,w12,w111],[w82,w1,w152,w12,w55,w111],[w82,w1,w119,w95,w12,w111],[w153,w82,w1,w119,w12,w111],[w82,w126,w1,w12,w55,w111],[w82,w109,w113,w12,w111],[w118,w82,w109,w1,w12,w111],[w82,w109,w1,w12,w89],[w82,w98,w140,w1,w12,w111],[w140,w1,w100,w2,w55,w111],[w140,w1,w101,w2,w12,w111],[w82,w140,w1,w2,w95,w111],[w82,w1,w154,w12,w55,w111],[w82,w155,w1,w12,w55,w111],[w82,w140,w1,w100,w55,w111],[w82,w140,w1,w101,w12,w111],[w82,w140,w1,w95,w111],[w118,w146,w1,w2,w12,w111],[w156,w1,w101,w12,w111],[w82,w156,w1,w95,w12,w111],[w82,w1,w157,w12,w55,w111],[w118,w82,w146,w1,w12,w111],[w1,w101,w158,w12,w111],[w159,w1,w101,w123,w12],[w160,w106,w1,w12,w55,w111],[w160,w1,w101,w12,w111],[w159,w1,w81,w101,w12,w111],[w1,w120,w2,w161,w12,w111],[w162,w1,w120,w2,w12,w111],[w1,w101,w122,w12,w111],[w121,w1,w101,w123,w12,w111],[w1,w101,w123,w113,w12,w111],[w88,w1,w101,w123,w12,w111],[w163,w1,w101,w123,w12,w111],[w1,w79,w2,w112,w12,w111],[w85,w1,w79,w2,w12,w111],[w118,w1,w79,w2,w111],[w1,w79,w2,w12,w86],[w118,w1,w2,w95,w111],[w126,w1,w101,w2,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 216 [4715302092932149508,363454159424786852,1043277825518092106,2179746938808808433,11646590390167948047,12267244515194063273,6727533467401198084,4615040744369752832,13102609451192836212,563213925549611526,8133613950981899872,15929183434962939968,9651689268024169458,4586635501612296960,14674685589644629014,17358744427541315999,6730144374731372128,17358106496031147206,2601]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w121,w2,w113,w12,w111],[w118,w121,w1,w2,w12,w111],[w1,w79,w2,w113,w12,w111],[w1,w101,w2,w110,w12,w111],[w1,w101,w2,w110,w111],[w1,w101,w2,w164,w12,w111],[w88,w1,w79,w2,w12,w111],[w165,w88,w1,w2,w12,w111],[w1,w157,w101,w2,w12,w111],[w118,w163,w1,w2,w12,w111],[w85,w1,w101,w2,w12,w111],[w1,w101,w2,w12,w86],[w125,w1,w101,w2,w12,w111],[w118,w1,w166,w2,w12,w111],[w118,w125,w1,w2,w12,w111],[w129,w1,w101,w2,w12,w111],[w167,w1,w168,w2,w12,w111],[w167,w169,w1,w2,w12,w111],[w106,w1,w81,w95,w12,w111],[w1,w92,w81,w100,w55,w111],[w1,w81,w79,w12,w55,w111],[w1,w81,w79,w12,w111],[w114,w1,w81,w100,w55,w111],[w118,w1,w81,w12,w55,w111],[w1,w81,w101,w95,w12,w111],[w153,w1,w81,w101,w12,w111],[w121,w1,w81,w101,w12,w111],[w81,w101,w113,w12,w111],[w88,w1,w81,w101,w12,w111],[w88,w81,w101,w12,w111],[w170,w1,w81,w101,w12,w111],[w1,w92,w81,w101,w12,w111],[w171,w1,w81,w101,w12,w111],[w1,w81,w79,w101,w12,w111],[w118,w1,w81,w101,w12,w111],[w118,w1,w81,w12,w111],[w165,w1,w81,w101,w12,w111],[w114,w1,w81,w101,w12,w111],[w82,w1,w81,w12,w55,w91],[w82,w1,w92,w81,w95,w111],[w82,w1,w92,w12,w55,w91],[w82,w130,w1,w92,w12,w55],[w82,w1,w92,w95,w55,w111],[w82,w1,w92,w95,w111],[w114,w82,w1,w92,w55,w111],[w82,w1,w81,w12,w55,w89],[w1,w81,w79,w95,w12,w111],[w82,w1,w81,w95,w12,w89]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 214 [14687354881462549114,13822760917319434510,15549653854252478492,10807707406553627839,11817497972248890159,7281035884257804609,11514325445379361582,17577830943832413201,18041357371006447695,17402459132668756256,17429201510483513108,1010702078889246865,14642600740024905931,512486157007133815,15489972609985883927,14664273162155934543,16642847974319161849,8057783333141496032,17656345807586788607,5265178194007621655,11521036325911297792,4920728658751794947,3407611914485037343,78]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w117,w82,w1,w81,w95,w12],[w114,w82,w1,w81,w95,w111],[w167,w1,w81,w12,w111],[w82,w106,w1,w12,w55,w147],[w82,w172,w1,w12,w55,w111],[w82,w106,w1,w12,w55,w89],[w82,w106,w1,w95,w12,w89],[w117,w82,w106,w1,w95,w12],[w114,w82,w106,w1,w95,w111],[w85,w82,w1,w12,w55,w111],[w82,w1,w79,w112,w12,w111],[w85,w82,w1,w79,w12,w111],[w118,w82,w1,w79,w111],[w82,w1,w79,w12,w86],[w82,w115,w1,w79,w12],[w114,w82,w1,w79,w111],[w82,w1,w110,w12,w55,w111],[w82,w1,w110,w55,w111],[w82,w1,w113,w95,w12,w111],[w82,w1,w164,w12,w55,w111],[w88,w82,w1,w95,w12,w111],[w153,w88,w82,w1,w12,w111],[w82,w125,w1,w12,w55,w111],[w118,w82,w1,w95,w111],[w82,w1,w101,w12,w89],[w82,w126,w1,w101,w12,w111],[w82,w121,w113,w12,w111],[w118,w82,w121,w1,w12,w111],[w82,w1,w79,w113,w12,w111],[w82,w1,w101,w110,w12,w111],[w82,w1,w101,w110,w111],[w82,w1,w101,w164,w12,w111],[w88,w82,w1,w79,w12,w111],[w165,w88,w82,w1,w12,w111],[w82,w1,w157,w101,w12,w111],[w118,w82,w163,w1,w12,w111],[w85,w82,w1,w101,w12,w111],[w82,w1,w101,w12,w86],[w114,w82,w1,w79,w101,w111],[w82,w125,w1,w101,w12,w111],[w118,w82,w1,w166,w12,w111],[w118,w82,w125,w1,w12,w111],[w82,w129,w1,w101,w12,w111],[w82,w1,w112,w95,w12,w111],[w85,w82,w1,w95,w12,w111],[w82,w1,w79,w12,w89],[w117,w82,w1,w79,w12],[w82,w1,w133,w95,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 272 [561789927117421407,8004103847253392912,1829903058680989435,5749956513676785355,11991275470194001509,17508409209426744570,5065507683426488927,2262678675164885583,1109658360439794278,8732203795823892766,12258521071626976439,4826927519715234607,443600931884632863,1028531869087388944,3436803160631475247,4596801355690421829,18104413101485640621,2261165805753311540,14684947497655254197,18361117758805487775,549284109199652407,6152197534484142502,13103888552156962998,14651613348095115360,5042596655673439567,8211363172343649009,9942292413626513567,13111186046577165663,17628395796800282847,116]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w82,w98,w1,w12,w89],[w82,w173,w1,w95,w12,w111],[w82,w167,w1,w168,w12,w111],[w82,w167,w169,w1,w12,w111],[w174,w0,w54,w95,w111],[w0,w54,w1,w175,w2,w80],[w0,w1,w175,w2,w80],[w114,w102,w1,w176,w55,w111],[w114,w134,w1,w176,w55,w111],[w114,w54,w1,w135,w176,w111],[w153,w177,w1,w178,w12,w111],[w0,w179,w1,w175,w2,w80],[w114,w180,w0,w98,w1,w2],[w114,w181,w1,w176,w95,w111],[w114,w136,w1,w176,w95,w111],[w114,w1,w79,w176,w111],[w114,w1,w92,w176,w55,w111],[w114,w136,w1,w100,w55,w111],[w114,w136,w1,w135,w12,w111],[w114,w1,w79,w135,w176,w111],[w153,w182,w1,w101,w12,w111],[w153,w88,w1,w178,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 114) (nx := stop_x_4) (decHints stop_P 65 [6144269595196041039,13027421760079211850,17756672322512931514,7261602230335570373,7368142207038255390,135271567280333119]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 262 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w138,w77,w54,w1,w2,w55,w111],[w98,w54,w1,w2,w10,w95,w111],[w138,w98,w1,w2,w12,w55,w111],[w99,w54,w1,w2,w10,w95,w111],[w138,w99,w1,w2,w12,w55,w111],[w54,w109,w1,w2,w10,w95,w111],[w146,w54,w1,w2,w10,w95,w111],[w54,w1,w2,w183,w95,w111],[w138,w54,w1,w2,w95,w55,w111],[w138,w54,w1,w2,w95,w111],[w105,w54,w1,w2,w10,w95,w111],[w54,w1,w2,w184,w95,w111],[w138,w105,w1,w2,w12,w55,w111],[w138,w1,w185,w2,w12,w55,w111],[w139,w1,w2,w186,w55,w111],[w138,w139,w1,w2,w12,w55,w111],[w139,w1,w2,w10,w95,w111],[w140,w109,w1,w2,w10,w12,w111],[w146,w109,w1,w2,w186,w12,w111],[w138,w146,w109,w1,w2,w12,w111],[w138,w109,w1,w2,w95,w12,w111],[w98,w140,w1,w2,w10,w12,w111],[w138,w140,w1,w2,w12,w55,w111],[w140,w1,w2,w10,w95,w111],[w138,w146,w1,w2,w95,w12,w111],[w138,w98,w1,w2,w95,w12,w111],[w138,w105,w1,w2,w95,w12,w111],[w114,w98,w1,w2,w10,w95,w111],[w114,w105,w1,w2,w10,w95,w111],[w1,w2,w95,w12,w137],[w114,w1,w2,w184,w95,w111],[w70,w1,w2,w187,w55,w111],[w105,w188,w54,w1,w2,w95,w111],[w18,w1,w101,w12,w111],[w77,w54,w1,w2,w55,w141,w80],[w77,w107,w54,w1,w2,w55,w141],[w82,w77,w54,w1,w55,w111],[w98,w1,w2,w12,w55,w141,w80],[w82,w98,w54,w1,w12,w55,w111],[w98,w54,w1,w2,w95,w111,w141],[w82,w98,w1,w2,w12,w55,w111],[w82,w98,w1,w12,w55,w111],[w99,w1,w2,w12,w55,w141,w80],[w82,w99,w54,w1,w12,w55,w111],[w99,w54,w1,w2,w95,w111,w141],[w82,w99,w1,w2,w12,w55,w111],[w82,w99,w1,w12,w55,w111],[w82,w54,w1,w2,w12,w55,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 357 [6124989012932330496,6134492106336191505,7354830232813046194,8218496615574492416,12988581111247409510,13381395706283102384,14431769875351289369,15040947937023954451,348882153105595908,18450934771615559,5588235468927419477,4426546217652408461,12981876798762394084,1028304096712153520,13063171364873376145,9513633755130442832,1114376672891633920,460570448089073272,8894916558716786014,11087257093096968345,1128594208728289033,9074099293979209104,5375630060636082442,11137412127789787508,11139373439425025369,1227953213702994381,43065991849975568,2446950936893262249,1143030314593693967,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w82,w54,w1,w12,w55,w80],[w54,w1,w2,w95,w55,w141,w80],[w54,w1,w2,w95,w141,w80],[w54,w1,w2,w12,w144,w55,w80],[w82,w1,w2,w12,w55,w80],[w82,w1,w12,w55,w80],[w1,w2,w95,w141,w80],[w82,w107,w54,w1,w12,w55],[w107,w54,w1,w2,w95,w141],[w82,w107,w1,w12,w55],[w82,w54,w109,w1,w12,w55,w111],[w54,w109,w1,w2,w95,w111,w141],[w82,w146,w54,w1,w12,w55,w111],[w146,w54,w1,w2,w95,w111,w141],[w54,w1,w100,w2,w55,w111],[w54,w1,w101,w2,w12,w55,w111],[w54,w1,w101,w2,w12,w111],[w82,w54,w1,w2,w95,w55,w111],[w82,w54,w1,w2,w95,w111],[w82,w54,w1,w78,w12,w55,w111],[w82,w1,w78,w12,w55,w111],[w82,w102,w54,w1,w12,w55,w111],[w82,w102,w1,w12,w55,w111],[w82,w54,w1,w81,w12,w55,w111],[w82,w106,w54,w1,w12,w55,w111],[w82,w54,w1,w100,w55,w111],[w82,w54,w1,w12,w143,w111],[w82,w54,w1,w101,w12,w55,w111],[w82,w54,w1,w101,w12,w111],[w82,w54,w1,w95,w55,w111],[w82,w54,w1,w95,w111],[w114,w82,w54,w1,w55,w111],[w54,w1,w2,w55,w141,w89],[w54,w1,w2,w95,w144,w111],[w105,w54,w1,w2,w95,w111,w141],[w54,w1,w2,w95,w141,w89],[w117,w54,w1,w2,w95,w141],[w54,w1,w2,w145,w95,w111],[w82,w105,w1,w12,w55,w111],[w82,w1,w185,w2,w12,w55,w111],[w82,w1,w185,w12,w55,w111],[w77,w1,w101,w2,w12,w55,w111],[w77,w1,w101,w2,w12,w111],[w82,w189,w1,w12,w55,w111],[w82,w190,w1,w12,w55,w111],[w82,w77,w1,w12,w143,w111],[w82,w77,w1,w101,w12,w55,w111],[w82,w77,w1,w101,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 1130 [17500105183957684188,68360594402463555,17479276753525001557,2257901065215492000,2097886751614148849,2099562889652255443,6048968665728760605,2474078115723486783,5695888093738365660,5814878457978215487,13990220084502929589,3398292678081512189,2689356997346414769,16813382215924394386,10759707700043385632,15254741778723320293,3590251076917744175,2602842261803049501,2685568306221359701,2376052418584452688,2964205635238295919,11024980789105170018,7353860991795961190,3675050112700276547,13905339815466327961,13362016915478846267,7394312914150712982,837739938593713673,3414275022076901264,17344561663655450435,12030453943866836034,17667367447142732620,837680532674646370,14673930945452767504,17323008033153944267,9435990099603289616,3414122672132350305,517655774825426793,16261279177782661296,221015311136015858,1273132427076845808,10527473724821877163,1087970423342231876,3390672168765953525,1852099021042556698,6127710935622489113,2860315118036520464,17397952698045690361,15271882301621133776,17403581184202110245,10478472192821665744,13335520296538465271,1014821853621647607,2166769157533471135,16236027242206741495,1536043306355628400,17334365511044110654,4510148937257104868,14675280256657100879,14338175887575395019,12968465931794619183,2189059003922379489,17344240681164258490,1510992219441400707,16281622218929583713,11959750483327967472,1081022922456172868,7059186366201307385,10689609636691324825,2179480316591599902,17578481302788740593,11326272592565670185,17131966908047971314,15488416928322744809,16543134342522539929,6227932175675671539,16642304567225128197,2257445067936706372,818264615049002585,6058380647163040693,5561730023481680453,15298568523581048788,1030602093974658631,9153549630422785602,8498824661626998337,6565772235197269855,1241621715306365963,1004832240282303951,8177151685825835746,41980937039725737,11103361071674464151,682577469637921034,11837308787140497493,459481169315679179,7234042579851124603,11030544840601560598,1706957760222020625,382929144083519262,6127429427095240215,12284895718007936112,11028778024158853632,12731702237626868198,1229026846353357568]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w82,w139,w1,w2,w12,w55,w111],[w82,w139,w1,w12,w55,w111],[w139,w1,w2,w95,w111,w141],[w139,w1,w2,w191,w55,w111],[w140,w109,w1,w2,w12,w111,w141],[w82,w146,w109,w1,w12,w111],[w146,w109,w1,w2,w191,w12,w111],[w109,w1,w100,w2,w12,w55,w111],[w109,w1,w101,w2,w12,w111],[w82,w109,w1,w2,w95,w12,w111],[w82,w1,w119,w12,w55,w111],[w82,w121,w1,w12,w55,w111],[w82,w106,w109,w1,w12,w55,w111],[w82,w109,w1,w100,w12,w55,w111],[w82,w109,w1,w101,w12,w111],[w82,w109,w1,w95,w12,w111],[w153,w82,w109,w1,w12,w111],[w109,w1,w2,w12,w141,w89],[w82,w146,w140,w1,w12,w55,w111],[w98,w140,w1,w2,w12,w111,w141],[w82,w140,w1,w2,w12,w55,w111],[w82,w140,w1,w12,w55,w111],[w140,w1,w2,w95,w111,w141],[w146,w1,w100,w2,w12,w55,w111],[w146,w1,w101,w2,w12,w111],[w82,w146,w1,w2,w95,w12,w111],[w82,w156,w1,w12,w55,w111],[w82,w163,w1,w12,w55,w111],[w82,w146,w1,w100,w12,w55,w111],[w82,w146,w1,w101,w12,w111],[w82,w146,w1,w95,w12,w111],[w82,w192,w1,w12,w55,w193],[w1,w101,w2,w12,w111,w193],[w82,w1,w101,w12,w111,w193],[w82,w1,w158,w12,w55,w111],[w159,w82,w1,w123,w12,w55],[w159,w1,w101,w2,w12,w111],[w82,w160,w1,w12,w55,w111],[w159,w82,w1,w81,w12,w55,w111],[w159,w82,w106,w1,w12,w55,w111],[w159,w82,w1,w101,w12,w111],[w82,w194,w1,w55,w111],[w82,w195,w1,w12,w111],[w1,w120,w2,w12,w111],[w82,w1,w196,w12,w55,w111],[w197,w82,w1,w12,w55,w111],[w82,w1,w122,w12,w55,w111],[w198,w82,w1,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 950 [1535480284681669471,651185145558441879,10394195212498194576,17866614750483439646,8455355568053961731,16188039026881641518,4716528852073586546,2162017035932663977,126235625244718154,17506618822442922490,8198647536914909044,16664561032651408975,17833919196165508608,17603105989131888439,3255445215998159481,1878704320006963578,2024111087993031281,7397849451488075895,8862233525886846367,12223311383676815866,17975063384169945344,42255830808629251,8133513062806671252,10379169798927970528,3405859361216399113,2276374204834848323,16203691958956236970,1648562764752359684,10772496925284884703,5805149857261384704,6456647900853139717,18057739764363166741,761459400063468713,16088162854516822432,7492311958119384288,11666462634052487680,8867589650801916717,14389247296143417156,3305094513188427009,9142552726955783981,16203689189910271239,1007252778153729943,11592734099218538958,12249985257884248604,2152965949892831867,10668634206844750490,3407335998024710564,5794855846399967380,16172584656537874441,800416290220933296,12701916790909165771,13164315352099587952,6705297652911640048,7336874776800049757,12732280154012825099,72432592161388208,6125089010261172843,379430468097613344,1011347803037434009,7052654656062475019,792645630840321604,16099054753466549856,1004503586898584304,3136090648106303,6120637544821772299,1177322211609873904,76755480552106763,818922907378692272,7713274208770383627,7592326830132066288,2163613347943508886,12695612800313091433,679490929999443638,17721910437233453406,451592378101952269,1945667482980057406,14627886554562961376,1168086468317442816,13598021164982080779,1636792395623549708,572202372492268053,8493951938593687952,10685071681661438208,10511570215235925472,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w101,w123,w12,w111],[w1,w79,w2,w12,w55,w111],[w1,w79,w2,w12,w111],[w118,w1,w2,w12,w55,w111],[w1,w101,w2,w95,w12,w111],[w121,w1,w101,w2,w12,w111],[w1,w101,w2,w113,w12,w111],[w88,w1,w101,w2,w12,w111],[w163,w1,w101,w2,w12,w111],[w1,w79,w101,w2,w12,w111],[w118,w1,w101,w2,w12,w111],[w118,w1,w2,w12,w111],[w165,w1,w101,w2,w12,w111],[w1,w79,w2,w95,w12,w111],[w82,w98,w1,w2,w95,w12,w111],[w82,w105,w1,w2,w95,w12,w111],[w167,w1,w2,w12,w111],[w106,w1,w81,w12,w55,w111],[w1,w81,w100,w12,w55,w111],[w1,w81,w101,w12,w55,w111],[w1,w81,w101,w12,w111],[w82,w1,w92,w81,w12,w55,w111],[w82,w1,w92,w12,w55,w111],[w82,w1,w199,w12,w55,w111],[w171,w82,w1,w81,w12,w55,w111],[w82,w1,w81,w95,w12,w55,w111],[w82,w1,w81,w95,w12,w111],[w200,w82,w1,w81,w12,w111],[w114,w82,w1,w81,w12,w55,w111],[w153,w82,w1,w81,w12,w55,w111],[w82,w102,w106,w1,w12,w55,w111],[w82,w201,w1,w12,w55,w111],[w82,w121,w106,w1,w12,w55,w111],[w82,w202,w1,w12,w55,w111],[w203,w82,w106,w1,w12,w55,w111],[w82,w106,w1,w95,w12,w55,w111],[w82,w106,w1,w95,w12,w111],[w200,w82,w106,w1,w12,w111],[w114,w82,w106,w1,w12,w55,w111],[w153,w82,w106,w1,w12,w55,w111],[w82,w1,w79,w12,w55,w111],[w82,w1,w79,w12,w111],[w114,w82,w1,w100,w55,w111],[w82,w1,w103,w12,w111],[w82,w1,w113,w12,w55,w111],[w88,w82,w1,w12,w55,w111],[w118,w82,w1,w12,w55,w111],[w82,w1,w101,w95,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 1297 [61357832896311519,17429040809969709279,7369127100696027255,5977421160925633280,6503560999606043812,16115115756664274501,7369602351064022256,17754422714172720687,3332917707379459719,1486438627491603558,17603197933973692644,5052562277910373479,651129891077095750,1053642262912984160,12446328707166897182,2158431487976872970,12292569114130558992,18027339738285281052,8848332994962558733,18211633077752822439,13519542679998876426,14647396896702594236,13596870854338202468,17603638612038109964,12086740016377655325,18211628490857910219,14553665731532914717,45284074065803979,12249985259094799434,8924429873345690235,2157417369412958138,7016894395579767424,463028395757182982,9797198661126545728,5621019874983366244,14698043179888829956,7657915286805393355,135049913955666047,9797095434720509119,3342874220360384998,8866257535964177124,7052654656127938315,30276280930907716,5350590824896135179,17628237146429349796,16457356197883046633,212496088419132512,2160795614038790308,4928628070626085665,7928099376899285094,1691028057254624774,1869242132873053425,5062409368030728433,2053410621486526689,535936064717262449,1265825936272552048,1015517698648905135,11491408935608350383,7707716208672076050,1234513469435404039,2157349711318641521,2440742219424247602,1636703730366543541,1305474893880564399,1266107392320057153,727174195979359257,12834684055058247840,16072816151459393792,8142791555942911521,754247749555668135,11938791369848529375,17446375412176648004,1015648681796179819,11665433409746907615,1500294549243558468,16074224417821032852,1243870845100560945,4912889631564329072,18063876491196781825,12501716613041938973,7733557907342467824,10686505015110630161,16247585924509734833,1040381035663787888,11975598370006768173,17356641666374914076,18014585721313389314,9579584053777756957,17303394110320976865,10600901990979654037,3255261198331092465,5788534288397309713,361874694158546006,8810757832700559114,11144608744212214239,5506047470660329617,16793382802655123020,3593773963582465552,6728683985324137212,17518428425527694941,14338042939652038506,14177415228656752228,1756234619111458804,1194791235101586625,10383410994185062686,10419434001056155913,8074553926978121225,16696804783540994507,4746552243286179056,6125184669470771011,2063054215094668272,14627914881859273931,8002557303251619857,13596859477155006972,4746644247108201468,6125336399809419688,17609524318731050480,10850571867310233993,10705337882373625494,11072693354664821065,16795164673046062586,10672978683493983296,658925461119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w153,w82,w1,w101,w12,w111],[w82,w121,w1,w101,w12,w111],[w82,w1,w101,w113,w12,w111],[w88,w82,w1,w101,w12,w111],[w82,w163,w1,w101,w12,w111],[w82,w1,w79,w101,w12,w111],[w118,w82,w1,w101,w12,w111],[w118,w82,w1,w12,w111],[w165,w82,w1,w101,w12,w111],[w114,w82,w1,w101,w12,w111],[w82,w1,w12,w55,w89],[w117,w82,w1,w12,w55],[w82,w1,w12,w104,w111],[w82,w1,w79,w95,w12,w111],[w82,w98,w1,w95,w12,w111],[w82,w105,w1,w95,w12,w111],[w82,w1,w95,w12,w89],[w117,w82,w1,w95,w12],[w114,w82,w1,w95,w111],[w82,w167,w1,w12,w111],[w98,w1,w2,w12,w141,w89],[w1,w2,w145,w95,w12,w149,w111],[w150,w1,w2,w145,w95,w12,w111],[w204,w0,w54,w19,w55,w111],[w0,w15,w54,w19,w95,w111],[w0,w1,w2,w19,w95,w111,w80],[w205,w0,w1,w2,w19,w95,w111],[w0,w54,w109,w2,w19,w95,w111],[w0,w54,w2,w19,w206,w55,w111],[w159,w0,w54,w2,w19,w95,w111],[w0,w54,w1,w56,w19,w95,w111],[w0,w54,w1,w2,w207,w95,w111],[w0,w98,w54,w2,w19,w95,w111],[w0,w54,w1,w208,w19,w95,w111],[w0,w54,w1,w2,w209,w95,w111],[w174,w0,w54,w12,w55,w111],[w0,w210,w54,w19,w95,w111],[w99,w0,w54,w2,w19,w95,w111],[w0,w54,w2,w19,w95,w111,w80],[w114,w0,w54,w2,w19,w55,w80],[w205,w0,w54,w2,w19,w95,w111],[w0,w54,w56,w19,w95,w111],[w211,w0,w54,w2,w19,w55,w111],[w153,w0,w54,w2,w19,w95,w111],[w0,w54,w208,w19,w95,w111],[w211,w0,w54,w2,w19,w95,w111],[w0,w109,w1,w2,w212,w95,w111],[w0,w1,w2,w212,w206,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 877 [12685233535092198913,15560183417902534144,3106750628749419,2063143163402713628,2159019632926191839,16907914307255185588,14661380062162302192,13401794061439271287,8899659229890411131,6862356344825957323,12754388418081246063,17055635441598184636,14627885860014388832,14676280309026846895,14684870542177401467,8871665621233284287,5899546881956752799,2160223391268408068,8909917665986994005,1319451611469881455,12727366675370875494,17395819240637490710,16126119004150531357,2157236363410696529,14685029980255654210,14656427235656159711,11897943649348884061,7833402554155646923,6995803389626015505,16599526474463469846,12682575305123761666,16171254116737472096,16577926907696562081,819855292164531728,17294209604358922246,6946515411967801056,2158930603929898758,6144290826865534067,16429260027213246692,4972062928800728400,2180277339015888976,1288103023776019168,17960893047772584222,4941625905411343554,3593671606635415872,7780608588075058192,11137845323821130383,10691801742701103439,7052383663042107327,11530333977999743505,4677530977865603369,11616505212344813817,10563767556560798889,10682795408378603785,3593697616705052921,3333947465412849224,4629771060609174895,2158667739684945950,17502275808744496931,7281759730311554104,10740532493243786597,12623196344553352985,6435649709180736783,7125049881354363024,14667094444324421910,1156029828648999359,306356925032497510,5258548808757716128,17369811866200920548,1373032940320330843,4832779354271391967,4936811242008445716,12335419110871735603,1750408424005520566,1734241549376238795,3544580395507993393,4049139670257971480,3723125717583737923,4950354395384918955,12362631005510242612,4950356359558830769,12913619221442375988,71290170138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w159,w0,w1,w2,w212,w95,w111],[w153,w197,w0,w1,w19,w12,w111],[w213,w0,w1,w19,w95,w111],[w114,w0,w1,w2,w209,w55,w111],[w211,w0,w1,w2,w212,w55,w111],[w153,w0,w1,w2,w212,w95,w111],[w0,w98,w1,w2,w212,w95,w111],[w211,w0,w1,w2,w212,w95,w111],[w214,w0,w1,w2,w95,w111],[w153,w214,w0,w1,w2,w12,w111],[w114,w0,w1,w2,w207,w95,w111],[w114,w0,w1,w2,w209,w95,w111],[w0,w1,w2,w215,w55,w111,w80],[w0,w1,w2,w215,w216,w55,w111],[w114,w0,w1,w2,w217,w55,w111],[w0,w1,w2,w218,w12,w111,w219],[w220,w0,w1,w2,w95,w111],[w153,w220,w0,w1,w2,w12,w111],[w114,w0,w1,w2,w218,w95,w111],[w16,w0,w1,w2,w95,w111,w80],[w16,w0,w54,w2,w95,w111,w193],[w0,w54,w1,w2,w217,w95,w111],[w16,w105,w0,w54,w2,w95,w111],[w16,w221,w0,w54,w95,w111],[w16,w0,w54,w2,w95,w111,w80],[w114,w16,w0,w54,w2,w55,w80],[w211,w16,w0,w54,w2,w55,w111],[w153,w16,w0,w54,w2,w95,w111],[w211,w16,w0,w54,w2,w95,w111],[w16,w0,w1,w2,w95,w216,w111],[w114,w0,w1,w2,w217,w95,w111],[w0,w54,w1,w2,w95,w222],[w148,w0,w54,w1,w2,w95],[w0,w1,w2,w223,w95,w111,w80],[w205,w0,w1,w2,w223,w95,w111],[w0,w54,w1,w56,w223,w95,w111],[w0,w54,w1,w2,w224,w95,w111],[w0,w54,w1,w208,w223,w95,w111],[w225,w0,w1,w2,w95,w111,w80],[w153,w0,w54,w1,w185,w2,w111],[w77,w0,w226,w54,w1,w2,w111],[w153,w139,w0,w54,w1,w2,w111],[w114,w99,w0,w98,w1,w2,w111],[w0,w98,w1,w2,w95,w111,w80],[w227,w98,w54,w1,w2,w95,w111],[w0,w98,w54,w1,w2,w111,w89],[w211,w0,w98,w54,w1,w2,w111],[w114,w146,w0,w98,w1,w2,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 190 [13818736170578005,1080888164267122756,3521552817172242454,1153235416540795139,582284977355685955,9457893563801381713,3537766259050869524,10496672000564181682,2465726383917214635,13453747468851495464,11205487375607555146,4949471362182742084,4884999645856870685,12497508575349095601,4234870018739109971,416059]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w99,w0,w1,w2,w95,w111,w80],[w99,w227,w54,w1,w2,w95,w111],[w114,w99,w0,w109,w1,w2,w111],[w228,w0,w1,w2,w12,w55],[w0,w229,w1,w2,w95,w80],[w0,w54,w192,w2,w95,w80],[w0,w54,w1,w230,w2,w55,w80],[w0,w54,w1,w231,w2,w12,w80],[w232,w0,w54,w1,w2,w95,w80],[w0,w54,w1,w2,w95,w233,w80],[w0,w54,w1,w2,w95,w234,w111],[w105,w0,w1,w2,w95,w111,w80],[w0,w54,w1,w2,w235,w95,w80],[w0,w54,w1,w2,w236,w95,w111],[w0,w192,w1,w2,w95,w80],[w0,w1,w230,w2,w55,w80],[w0,w1,w231,w2,w12,w80],[w232,w0,w1,w2,w95,w80],[w237,w0,w1,w2,w95,w111,w80],[w0,w1,w2,w235,w95,w80],[w0,w54,w1,w2,w238,w95,w111],[w205,w105,w0,w1,w2,w95,w111],[w205,w237,w0,w1,w2,w95,w111],[w0,w239,w54,w1,w2,w111],[w0,w54,w1,w2,w108,w111],[w227,w54,w109,w1,w2,w95,w111],[w0,w54,w109,w1,w2,w111,w89],[w211,w0,w54,w109,w1,w2,w111],[w146,w227,w54,w1,w2,w95,w111],[w0,w54,w1,w2,w95,w240,w111],[w0,w54,w1,w2,w241,w111],[w0,w54,w2,w241,w111],[w0,w54,w1,w2,w242,w95,w111],[w243,w0,w1,w2,w95,w111],[w0,w54,w2,w196,w95,w111],[w197,w0,w54,w2,w95,w111],[w0,w54,w1,w2,w244,w95,w111],[w0,w1,w2,w244,w95,w111],[w245,w0,w1,w2,w95,w111],[w0,w54,w2,w122,w95,w111],[w198,w0,w54,w2,w95,w111],[w0,w54,w246,w1,w2,w95,w111],[w0,w54,w247,w2,w95,w111],[w0,w54,w248,w2,w95,w111],[w0,w54,w1,w249,w2,w95,w111],[w0,w1,w249,w2,w95,w111],[w0,w179,w1,w2,w95,w111],[w0,w54,w1,w175,w2,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 503 [5920458770316653365,12370018851192381619,5952388931552162739,14010419642135980902,16515757731168434867,5427748564329780480,815726625792503819,2464510970997050146,17637047101341584422,15914607328789023798,6535624036946676491,12748201070740288779,840803047338358515,2089769961073062754,803084051880655540,1009427930280240307,4157866033798657061,3847819373521207326,3811509028218335717,17654188635537371365,3718710201237347189,3928344228449681476,3790753226746200931,16386832903125201950,3774920854442554465,1027745706651451620,14642270577907205067,7226793835454038243,3703722762590008342,4159130613955900296,4994503783824647187,3703704486573068292,7226090175678593464,9454932779137188267,6144073733972833179,4693456850224720811,12761707546904603477,28726576315183379,12683934326191952725,3594219289771193684,10613918846667391078,15140043449]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w54,w1,w2,w250,w111],[w116,w0,w54,w1,w2,w55,w111],[w0,w54,w1,w2,w95,w251,w111],[w54,w1,w2,w252,w95,w111],[w54,w1,w2,w95,w111,w253],[w105,w227,w54,w1,w2,w95,w111],[w227,w54,w1,w208,w2,w111],[w254,w227,w54,w1,w2,w111],[w0,w54,w1,w255,w95,w111],[w0,w54,w1,w256,w95,w111],[w0,w54,w255,w95,w111],[w0,w54,w1,w2,w187,w95,w111],[w0,w1,w2,w187,w95,w111],[w0,w54,w2,w257,w95,w111],[w258,w0,w54,w2,w95,w111],[w0,w54,w1,w2,w95,w259],[w115,w0,w54,w1,w2,w95],[w260,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w261,w2,w95,w111],[w0,w54,w262,w2,w95,w111],[w0,w54,w263,w2,w95,w111],[w0,w54,w1,w2,w95,w264,w111],[w0,w1,w2,w95,w264,w111],[w0,w54,w2,w95,w265,w111],[w266,w0,w54,w2,w95,w111],[w116,w0,w54,w1,w2,w95,w111],[w0,w54,w267,w2,w95,w111],[w268,w0,w54,w2,w95,w111],[w0,w54,w1,w269,w95,w111],[w270,w0,w54,w1,w95,w111],[w0,w54,w1,w90,w2,w95,w111],[w0,w1,w90,w2,w95,w111],[w114,w54,w1,w176,w55,w111],[w139,w0,w140,w1,w2,w111],[w139,w0,w1,w2,w95,w111,w271],[w139,w227,w1,w2,w95,w111],[w114,w0,w140,w109,w1,w2,w111],[w272,w0,w1,w2,w12,w55],[w0,w109,w1,w2,w95,w216,w111],[w153,w109,w1,w178,w12,w111],[w0,w140,w1,w2,w224,w12,w111],[w0,w140,w1,w2,w273,w95,w111],[w114,w0,w98,w140,w1,w2,w111],[w0,w140,w1,w2,w95,w111,w274],[w0,w140,w1,w2,w12,w234,w111],[w0,w140,w1,w2,w95,w111,w271],[w227,w140,w1,w2,w95,w111],[w275,w0,w1,w2,w95,w216,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 590 [17370628955005065233,17659571301031547149,7224313321878578406,1252766066315649302,7072456336640153186,13277756472182906390,4820565064363679409,16580255010645218916,12963123474701660593,12962550573841885978,4294257581304267699,3459666402066250043,12977880625081369630,1923340818207320858,9531950777083607729,5308418717985780665,6124967182808073033,7369203642356959283,9454854709516651329,306851851615384376,3613685990997357904,16068918905147713054,3693814694571539968,4948236851132773256,3675008985518539622,17513162921377835947,6125007922818445581,13454050036485775155,3895132893467665482,63977504729337331,1302147371055379748,4928702346303525957,9378859114048301995,4909629631131593762,1239165290585325619,64212656179620612,11205857543292798037,4842584771082580891,16544351524169451108,13811403582585496976,13212645778882371163,1032578975324916596,8336167614252808311,10379397523036833536,6128843880780505824,1056281146175410328,804073132116941371,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w0,w98,w1,w2,w95,w216,w111],[w237,w0,w1,w2,w95,w216,w111],[w0,w1,w2,w276,w95,w111],[w0,w277,w1,w2,w95,w111],[w0,w1,w278,w2,w95,w111],[w0,w179,w1,w230,w2,w55,w80],[w0,w179,w1,w175,w2,w111],[w114,w1,w2,w252,w95,w111],[w114,w1,w2,w95,w253],[w139,w0,w1,w2,w279,w95,w111],[w114,w105,w0,w98,w1,w2,w111],[w280,w0,w98,w1,w2,w95,w111],[w139,w0,w1,w2,w95,w111,w281],[w139,w0,w98,w1,w2,w111,w89],[w114,w0,w98,w1,w2,w95,w281],[w282,w0,w1,w2,w12,w111],[w180,w0,w98,w1,w2,w12,w111],[w114,w0,w98,w1,w2,w89],[w0,w140,w1,w2,w283,w95,w111],[w0,w140,w1,w2,w95,w111,w284],[w105,w0,w1,w2,w95,w111,w274],[w285,w105,w0,w1,w2,w95,w111],[w114,w105,w0,w1,w2,w95,w284],[w114,w1,w176,w95,w111],[w114,w181,w1,w176,w12,w55,w111],[w114,w136,w1,w176,w12,w55,w111],[w114,w1,w100,w176,w55,w111],[w114,w1,w135,w176,w12,w111],[w153,w286,w1,w178,w12,w55,w111],[w153,w182,w1,w178,w12,w55,w111],[w153,w1,w101,w178,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 262) (nx := stop_x_5) (decHints stop_P 343 [4698269824025932416,18333815820058726,7690657307675005269,7142167769025695750,11039663469391245318,6128942465809820587,4997093882478285284,2186029597950629460,7360379581934297366,5787236924390774377,12948891164635867728,9583912177362476676,5789956031572362325,6441662939111359413,7052524138641380950,5734865054519062815,7320136471939522204,7230071125754691397,17614105045441343967,7262448353288997992,7365388636960803916,1627143396395381953,6968769983401387596,13783018106829999713,1615753663439918444,18014486816699208934,4749937488169979,11592371616202416139,12725203304288055775,7680]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 415 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w77,w54,w1,w2,w10,w55,w111],[w98,w54,w1,w2,w10,w12,w55,w111],[w98,w1,w2,w10,w12,w55,w111],[w99,w54,w1,w2,w10,w12,w55,w111],[w99,w1,w2,w10,w12,w55,w111],[w54,w109,w1,w2,w10,w12,w55,w111],[w146,w54,w1,w2,w10,w12,w55,w111],[w54,w1,w2,w183,w12,w55,w111],[w138,w54,w1,w2,w12,w55,w111],[w54,w1,w2,w10,w95,w55,w111],[w54,w1,w2,w10,w95,w111],[w114,w54,w1,w2,w10,w55,w111],[w105,w1,w2,w10,w12,w55,w111],[w1,w185,w2,w10,w12,w55,w111],[w77,w1,w2,w183,w12,w55,w111],[w138,w77,w1,w2,w12,w55,w111],[w139,w1,w2,w10,w12,w55,w111],[w146,w109,w1,w2,w10,w12,w111],[w109,w1,w2,w186,w12,w55,w111],[w138,w109,w1,w2,w12,w55,w111],[w109,w1,w2,w10,w95,w12,w111],[w153,w109,w1,w2,w10,w12,w111],[w146,w140,w1,w2,w10,w12,w55,w111],[w140,w1,w2,w10,w12,w55,w111],[w146,w1,w2,w186,w12,w55,w111],[w138,w146,w1,w2,w12,w55,w111],[w146,w1,w2,w10,w95,w12,w111],[w192,w1,w2,w10,w12,w55,w193],[w194,w1,w2,w10,w55,w111],[w195,w1,w2,w10,w12,w111],[w114,w1,w2,w186,w55,w111],[w1,w2,w183,w95,w12,w111],[w153,w1,w2,w183,w12,w111],[w1,w2,w287,w12,w55,w111],[w1,w2,w12,w288,w55,w111],[w138,w1,w2,w95,w12,w55,w111],[w138,w1,w2,w95,w12,w111],[w138,w200,w1,w2,w12,w111],[w98,w1,w2,w10,w95,w12,w111],[w105,w1,w2,w10,w95,w12,w111],[w1,w2,w184,w95,w12,w111],[w114,w1,w2,w10,w95,w111],[w146,w70,w109,w1,w2,w12,w111],[w153,w70,w109,w1,w2,w12,w111],[w70,w192,w1,w2,w12,w55,w193],[w70,w194,w1,w2,w55,w111],[w70,w195,w1,w2,w12,w111],[w70,w1,w2,w196,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1693 [8895486765997035537,1172147188919423463,382993400352598785,12129753510101690536,76578804926554480,382993435191891435,11914457597100992650,11315882636810519552,754330216855310404,11212683545846042784,9800106026942890465,1018113554992318549,635637572192047515,7194045280014074096,595694659224543510,1537714292600919822,3135413367835411569,1733902918287364883,3731290913735950264,15311976258801316065,809534386282172036,5568684534602522931,3103881484075258344,3527584128039064363,9448228485605601665,461026827633361724,3337823805393346128,8613111566616825924,14780383482557695312,6822972135338676346,9763897454503177909,76636679763522023,382929145973921259,1258789182588274449,2382653046099769383,15149265891487750926,2755377261536473100,12686921711214465254,5796140449127118174,17503117873630013189,8277822885337200865,4681346101598531855,13741638166031699831,17946711754537873841,12974663935879158592,12806015274941379297,12682617154760192176,2262651228975532977,1089589982569451774,4703906117689807166,8080023015892744871,17436433688229173060,16172673037288475392,507721600780337328,1222573367400073998,13069076755803806218,382981924718901118,3521566989006999415,1028327609142404343,4940081218238815003,1964712251660910840,13266209338402464180,12803735617973301425,18324978440756899851,16186204106014253136,11823261954982215953,5332860307757077534,724985535697296712,16160875952451137712,3593983978568184688,16173929972938192211,3596016563569691575,8530721358500202342,7305209566506352131,2212975375525699921,16962338920384741041,858891577934048950,136539902296451925,9963266055901130769,1945567181039484943,289357650783705857,5195762074353408798,1954756145326371851,1011972913788890626,13065427266375261408,4331299574497522625,1253372934165844405,7760179052646116902,13122132933791016482,2427928047544639073,1036420972608037474,7393536224943039074,12803927117680417691,16148621876759999835,12834057866324089692,17928860469124137473,2245850180725207565,16170139732441886735,12687116354836963763,1307840612504023585,16100946964778127374,2450563404666042144,72075212094505216,1969445391518671390,12691624656163963317,1143956509814853121,1054318477307872320,9821686991545180664,18269565081700958442,9289266941686517828,12143908586315186975,1469291096406927374,1986947224518466369,4367234090126582858,4702903375970474812,6594879668679271444,2430377171624082459,12126534750654488475,816546785836774460,7300991563413337686,13065136106080898563,153409705140064208,13045625538702344449,8588453227717272832,15544024266940681841,10841141816355065456,795862763488459127,8605194053883726780,1006331691439433510,5988420975554881219,12746800299276130135,6022128909682029915,7445987539239134773,13195078882980882005,3906647697359862171,10851308280560182203,7167031950935734634,6293563763982759523,1041209230074425783,5868550160769291540,1936021013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w197,w70,w1,w2,w12,w55,w111],[w70,w1,w2,w122,w12,w55,w111],[w198,w70,w1,w2,w12,w55,w111],[w77,w188,w54,w1,w2,w55,w111],[w188,w54,w1,w56,w2,w12,w111],[w188,w54,w1,w2,w95,w111],[w114,w188,w54,w1,w2,w55,w111],[w77,w188,w1,w56,w2,w12,w111],[w188,w192,w1,w2,w12,w55,w193],[w188,w1,w56,w2,w12,w111,w193],[w159,w188,w1,w56,w2,w12,w111],[w188,w194,w1,w2,w55,w111],[w188,w195,w1,w2,w12,w111],[w213,w188,w1,w2,w12,w111],[w188,w98,w1,w2,w95,w12,w111],[w105,w188,w1,w2,w95,w12,w111],[w114,w188,w1,w2,w95,w111],[w289,w1,w2,w12,w55,w111],[w82,w15,w1,w12,w55,w111],[w1,w290,w2,w12,w55,w111],[w82,w18,w1,w12,w55,w111],[w77,w54,w1,w2,w55,w111,w141],[w98,w54,w1,w2,w12,w55,w111,w141],[w98,w1,w2,w12,w55,w111,w141],[w99,w54,w1,w2,w12,w55,w111,w141],[w99,w1,w2,w12,w55,w111,w141],[w54,w1,w2,w12,w55,w141,w80],[w1,w2,w12,w55,w141,w80],[w107,w54,w1,w2,w12,w55,w141],[w107,w1,w2,w12,w55,w141],[w54,w109,w1,w2,w12,w55,w111,w141],[w146,w54,w1,w2,w12,w55,w111,w141],[w82,w54,w1,w2,w12,w55,w111],[w82,w54,w1,w12,w55,w111],[w54,w1,w2,w95,w55,w111,w141],[w54,w1,w2,w95,w111,w141],[w114,w54,w1,w2,w55,w111,w141],[w54,w1,w2,w12,w144,w55,w111],[w105,w1,w2,w12,w55,w111,w141],[w1,w185,w2,w12,w55,w111,w141],[w82,w77,w1,w2,w12,w55,w111],[w82,w77,w1,w12,w55,w111],[w77,w1,w2,w12,w144,w55,w111],[w139,w1,w2,w12,w55,w111,w141],[w146,w109,w1,w2,w12,w111,w141],[w82,w109,w1,w2,w12,w55,w111],[w82,w109,w1,w12,w55,w111],[w109,w1,w2,w95,w12,w111,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1946 [4831028767545905701,1953211373724193076,16404980974635699147,16461632021277799794,3995591519550629681,2474506260697151300,7662209854367421509,4844672196032018005,1225281698078110516,12817654317619828087,7112906410980502905,7016890132578231830,7017001871993131014,12761876535106683918,18092860847625540020,1642038338117970705,1046163398773021691,11172089319581745904,13380246301039926808,1851403350352053193,5808242027250883352,7362927104305813328,1541727579211322624,15016690445671590891,7953750753410441318,2163388385531945313,16142042318994700727,7353815997490530737,16144012716411891968,1202538367250194531,7052654657201630187,1008999839201015364,445294169214091366,16173962948494408528,11181881893850057652,13203993249174351840,13393876738467673707,12803986930779846249,451450970334185026,7225568335740211633,7225568623501370886,6980685250486470240,14438162289610786368,17041878280258757558,9847305628077785632,76636036451613578,14438162182483771626,8613838177864164286,6155324636894745528,699835122563044875,1004584969459275022,2666735232798995764,6125943962119241765,12704853758002106592,409945411516018969,4831806854205228083,12756651416571863092,4470019305647471383,3766097818113609217,7718608011700221664,3676538647345579056,13465825421616494404,4468437533674533128,16181679837125603467,11386065260411478064,4544960047933886481,13219225405202313496,17559640103807565943,767705479878151957,1054891614654845530,14572334733899834655,13903661082741509803,76578804674486075,12273892646579318791,6141683041358031419,3589882523719625275,2689424087341539631,4476911242326429731,16300206208213525807,2530210661447955793,5900372066516142878,2676582985608412709,17343611020314093871,5932663637597640049,16308015090522805515,4540526066567886432,16387229513064397624,17992130768813684320,699097958170473301,2162684610477753598,3487470275111101115,4614568964530577888,1678223780311206816,14960426072098736906,235333782223130140,17295264130583969296,1369149893432766514,10599663067333923646,1015666212284274969,6909631315597455635,11509264678462353689,11960557423771583729,1585183643307774249,2347553145763172911,6846983889766786607,11110171372186893206,9367400265308287993,18013160440594010447,2375382737533200676,817173955076141115,4268185354264187829,13812875681991334975,16209934005661534719,2304500720855628613,1014070450708364057,3387751128103858451,10660902615706366524,4260672558002278907,2287744163648384798,18091277673287368625,17451817972739940273,18091477572002984500,16534127117448950331,5842664280235705957,76636090685936446,13079280838001384055,1268172618658233168,2383903609132621371,6271108235970757662,1114558338461337426,8358970608481187759,382821842693459998,13235920418684958039,17329761305950136179,12683049214167749143,16226506902803086103,11038772483109190515,8150899028303356305,10455547967676948015,2202587068899496863,8111157817810100219,4755713874552987503,16800565682442842345,76636435582132144,1176854576210736055,1674058890973836401,8822570362052178545,5653520587569497863,13219559639763352415,521141831471570803,12747333222405502766,1279435399998611319,5693042520928028444,2237727171894791686,16148909771829146693,16170726279942309809,2033368737447875008,12690295998846050167,18022843517659380229,412676946975123746,12716364549513589360,5733094904024206853,17319452226226597895,12282464597982699717,1270052501117957191,12006502304723715194,12268000269287032655,703204100875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w109,w1,w2,w191,w12,w55,w111],[w153,w109,w1,w2,w12,w111,w141],[w146,w140,w1,w2,w12,w55,w111,w141],[w140,w1,w2,w12,w55,w111,w141],[w82,w146,w1,w2,w12,w55,w111],[w82,w146,w1,w12,w55,w111],[w146,w1,w2,w95,w12,w111,w141],[w146,w1,w2,w191,w12,w55,w111],[w192,w1,w2,w12,w55,w141,w193],[w82,w192,w1,w12,w55,w111],[w82,w1,w2,w12,w55,w111,w193],[w82,w1,w12,w55,w111,w193],[w159,w1,w123,w2,w12,w55,w141],[w159,w82,w1,w2,w12,w55,w111],[w159,w82,w1,w12,w55,w111],[w194,w1,w2,w55,w111,w141],[w195,w1,w2,w12,w111,w141],[w82,w291,w1,w12,w55,w111],[w292,w1,w2,w12,w55,w111],[w82,w1,w11,w12,w55,w111],[w1,w2,w196,w12,w55,w111,w141],[w197,w1,w2,w12,w55,w111,w141],[w293,w1,w2,w12,w55,w111],[w82,w1,w56,w12,w55,w111],[w1,w2,w122,w12,w55,w111,w141],[w198,w1,w2,w12,w55,w111,w141],[w82,w1,w123,w12,w55,w111],[w1,w100,w2,w12,w55,w111],[w1,w101,w2,w12,w55,w111],[w1,w101,w2,w12,w111],[w82,w1,w2,w95,w12,w55,w111],[w82,w1,w2,w95,w12,w111],[w200,w82,w1,w2,w12,w111],[w82,w1,w81,w12,w55,w111],[w82,w106,w1,w12,w55,w111],[w82,w1,w100,w12,w55,w111],[w82,w1,w12,w143,w111],[w82,w1,w101,w12,w55,w111],[w82,w1,w101,w12,w111],[w82,w1,w95,w12,w55,w111],[w82,w1,w95,w12,w111],[w200,w82,w1,w12,w111],[w82,w1,w294,w12,w55,w111],[w114,w82,w1,w12,w55,w111],[w82,w1,w12,w233,w55,w111],[w153,w82,w1,w12,w55,w111],[w1,w2,w12,w55,w141,w89],[w117,w1,w2,w12,w55,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 2288 [5132813922876854500,2478592913264850753,12283317418246555062,13572454045414267659,14586597000907616480,6848583054474086155,721692443082275788,8575153032581669087,7711658585128741279,8290550427363535701,17811982190024011999,6501946677723364877,12715827215090246581,13033604171931080695,1005507441809453319,2163892190246370158,17848170390055058185,8628299711398006285,6560317551008004023,8205570663207985056,9083185270129336079,17294510910632337911,25629659521063347,674132633880953015,2207912437713592473,11538794957187556372,18060485910590695953,840559047501281895,7728477009729960715,7330487157883890449,8609610651963356706,5767716234239609770,3316748572068704258,16174397076384282615,677389213947201200,10439382283508017966,3317347980815667424,9576325526194047,7717798671102636139,16150068655560878960,4774380762883293529,804335067444486880,2329772715303174320,8617959978904408657,185456984319788800,10545548934143871264,2472478738058911241,2451959219399557632,2733930314695975136,157064302706033184,152561929009762385,175374236729221637,652461196840734210,1513805435614739970,10543173096217447922,2472675335918987609,2995661171470688107,370716421551861771,49540362974654687,10520453874490212944,16155221539391669584,6313490553718759475,844953631944663157,8205688688659530606,3594100161606639646,1183054770475513699,12889467513053080320,17950802452492205574,932490511622791385,17441868376382544142,3315178526000154880,89510229096553217,1459463153280479455,1161396403262494688,72424835988407312,18303172050786796560,523605576788243200,121843974522885982,6680492137344009998,16126033481955740853,13459881795762798576,11836357413172338860,16171122278416465411,12807677723149550640,12889324402951359256,3463251479182134792,260649187258794820,3316743284980908286,8493916732257676803,12745313406533588736,13065441560718687745,12745393357795307531,1274765204245192187,16184042159887266155,17428960442465584819,16182639625668260073,16181680378281397749,1014468891075928217,17600770005862773044,10669409108247062103,1445114798495363809,10584607652552401422,4855239119411123782,16180026828159338822,3316425039158759664,18022849013786479263,18302915866218153209,7124800292312341249,2159478080494500320,17937864464472858512,16082088119208668479,17415238346251175664,17352402332458903050,17320949780144153613,1445673510804447383,72075273459155268,4922979823733047775,16170156898329337723,216243426073381185,288305005772472464,1243352905353031172,1157781419200545247,80487557761073426,2450261973331521348,5262809113335251712,667691668794837249,149145530549015556,1225262640004137214,1459447823348011332,1779231777934578912,10021546609432262577,13308571724347142369,1015193839599593464,10308167161833659183,9092619321443568375,13682181341967880671,7709457805801891590,8552769936841748337,17848068442926315951,10022957589509902650,152542813355422091,16073942969838279007,16103467985728434721,12844862014497403681,3255392210394234630,5917156771129682811,13470665722794155359,5697453278912239281,10489181023339351576,16255164069791207825,11515442121120277234,2158035189348830713,1250595042115051426,1049788520960418057,10487503306532741009,13182054458949589785,795736012729065369,689215326354792336,1011261189511491886,16145504744109906321,2440892964336046256,8060895754494803134,6558842538991155612,2160039730161257978,63335297088350626,86095677499318448,6559123462430481153,1981455290626940400,1637255144227441547,2158404958670126955,12992622854484909907,8295057378672315894,3593735192287322591,13166891296097171129,2157743127030521622,5305836268772661586,10381674523728550292,18010169326390409481,17983032144022815873,4614382149948149517,986011282739158932,4103417218764809,2116435291182532873,1955089948528470777,12653149154853425561,10532226261606268863,16111948853054649785,17703809287886312257,13356275373733598237,10496467391873945525,153399026090319897,1162175454408411536,166077601601186048,693001829589880834,2708393552444786990,10745036003922552214,10851031528531499413,6128046554240556639,6127428830666837904,10736747056883240592,1011452368148160656,10838226992397029387,16181603748190138592,2368929550715314320,13105634209825824992,16149513684558519030,14262933631761849842,16492450134754367200,4995658921919124466,4631178177748680768,8514979027345188,5774828604840301028,6137071845851288580,2180270788471293012,12662941326911451616,68186432996365]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w1,w2,w145,w12,w55,w111],[w1,w2,w95,w12,w144,w111],[w98,w1,w2,w95,w12,w111,w141],[w105,w1,w2,w95,w12,w111,w141],[w1,w2,w95,w12,w141,w89],[w117,w1,w2,w95,w12,w141],[w1,w2,w145,w95,w12,w111],[w114,w1,w2,w95,w111,w141],[w114,w1,w2,w191,w55,w111],[w153,w1,w2,w12,w144,w111],[w204,w0,w1,w19,w12,w55,w111],[w204,w0,w54,w1,w2,w55,w111],[w0,w295,w1,w2,w55,w111],[w0,w296,w1,w2,w12,w111],[w159,w297,w0,w1,w2,w12,w55],[w0,w15,w54,w19,w12,w55,w111],[w159,w0,w15,w19,w12,w55,w111],[w0,w15,w1,w19,w95,w12,w111],[w0,w15,w54,w1,w2,w95,w111],[w0,w98,w1,w2,w19,w12,w55,w111],[w99,w0,w1,w2,w19,w12,w55,w111],[w0,w1,w2,w19,w12,w55,w111,w80],[w205,w0,w1,w2,w19,w12,w55,w111],[w0,w54,w109,w2,w19,w12,w55,w111],[w159,w0,w54,w2,w19,w12,w55,w111],[w0,w54,w1,w56,w19,w12,w55,w111],[w0,w54,w1,w2,w207,w12,w55,w111],[w0,w54,w1,w2,w19,w95,w55,w111],[w0,w54,w1,w2,w19,w95,w111],[w114,w0,w54,w1,w2,w19,w55,w111],[w0,w210,w54,w19,w12,w55,w111],[w0,w98,w54,w2,w19,w12,w55,w111],[w99,w0,w54,w2,w19,w12,w55,w111],[w0,w54,w2,w19,w12,w55,w111,w80],[w205,w0,w54,w2,w19,w12,w55,w111],[w0,w54,w56,w19,w12,w55,w111],[w0,w54,w2,w19,w95,w55,w111],[w0,w54,w2,w19,w95,w111],[w114,w0,w54,w2,w19,w55,w111],[w153,w0,w54,w2,w19,w12,w55,w111],[w77,w0,w56,w19,w12,w55,w111],[w153,w77,w0,w2,w19,w12,w55,w111],[w298,w0,w1,w2,w19,w12,w55,w111],[w159,w0,w109,w2,w19,w12,w55,w111],[w0,w109,w1,w2,w212,w12,w55,w111],[w0,w109,w1,w2,w19,w95,w12,w111],[w153,w0,w109,w1,w2,w19,w12,w111],[w0,w1,w2,w19,w206,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1187 [4270603933870342420,16433988071859004490,2788450415573439510,10690213160926949931,1226150235630964916,4268080465513694368,4629770794818384058,12987155232717869120,4297562771647893008,810724558191505588,11534004794102382777,11748218151589853966,18060474710935976465,13565891029415624989,5349045882381967807,639756591828046084,4878711289075600938,8645497497191693359,17502294071366625860,16437612953973482523,18321362649320726591,2162858131509166595,306415328890716388,698666736220828388,11188068353615070212,18032723949758136799,8015180602393354027,1446017368218383437,2962905720967753281,13092214952170496223,4292973418679256213,16156189043592618580,4251697469016314192,1193494935459871641,2666341136718963424,6220075345777468165,1238021596142523990,6200142818293473558,12854775361037538917,16149434808389473616,5814878456841101350,2585227080465514677,8867930370404856032,1382914388069974801,4013957689465910046,250798891006112597,3919234924893499771,7133981136152936115,12754159183145918563,263006596903869345,341675670954181582,216229192298153006,3522151226841502001,9187680889839260913,3678885861736517150,1743177958203765472,4929166213452574,3530841018899886411,16395410598850966290,3612875915671769776,2197497903017315140,3459891617409164355,16070254500628340106,13039912139562904385,12919895029875441504,2158244843348778868,10038366889070829333,12790527635066583752,2026357882074802970,5743248343632647345,4544995875595687098,13767842434169620610,8075538075969773332,1238797834624635744,3711974281586007827,3522104046124092228,15028255981382956051,5899580400609727281,1376502655399978777,16226878770805662081,1228973492787484258,2242259015242918680,1193322114334343564,4691257311400300929,3571214976497593108,1926047139099798520,12761707940686770603,13452374209015230746,16085389480836664858,10308205955969316945,12329362278174104242,17884263726427322385,2167103292267639675,16097555031302684895,2145423580141271377,8072551422263136153,7371850749303657233,8205720190373803793,17830033720698012682,17866114741584498612,143375929408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w1,w2,w19,w12,w299,w55,w111],[w159,w0,w1,w11,w19,w12,w55,w111],[w159,w0,w1,w56,w19,w12,w55,w111],[w159,w0,w1,w2,w212,w12,w55,w111],[w159,w0,w1,w2,w207,w12,w55,w111],[w159,w0,w1,w2,w19,w95,w12,w111],[w159,w200,w0,w1,w2,w19,w12,w111],[w114,w0,w1,w11,w19,w55,w111],[w197,w0,w1,w19,w12,w55,w111],[w213,w0,w1,w19,w12,w55,w111],[w0,w1,w56,w19,w95,w12,w111],[w153,w0,w1,w56,w19,w12,w111],[w0,w1,w2,w209,w12,w55,w111],[w0,w1,w2,w212,w95,w55,w111],[w0,w1,w2,w212,w95,w111],[w114,w0,w1,w2,w212,w55,w111],[w153,w0,w1,w2,w212,w12,w55,w111],[w214,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w207,w95,w12,w111],[w114,w0,w1,w2,w207,w12,w55,w111],[w153,w0,w1,w2,w207,w12,w111],[w211,w0,w1,w2,w19,w12,w55,w111],[w114,w0,w1,w2,w19,w95,w55,w111],[w153,w0,w1,w2,w19,w95,w12,w111],[w0,w98,w1,w2,w19,w95,w12,w111],[w0,w1,w208,w19,w95,w12,w111],[w0,w1,w2,w209,w95,w12,w111],[w211,w0,w1,w2,w19,w95,w12,w111],[w114,w0,w1,w2,w19,w95,w111],[w0,w54,w1,w2,w215,w55,w111],[w146,w0,w1,w2,w215,w12,w55,w111],[w0,w1,w2,w215,w12,w55,w111,w193],[w0,w1,w2,w217,w12,w55,w111],[w114,w0,w1,w2,w215,w55,w111],[w153,w0,w1,w2,w215,w12,w55,w111],[w77,w0,w1,w2,w218,w12,w55,w111],[w0,w109,w1,w2,w218,w12,w111],[w0,w1,w2,w218,w12,w55,w111,w193],[w220,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w218,w95,w12,w111],[w114,w0,w1,w2,w218,w12,w55,w111],[w153,w0,w1,w2,w218,w12,w111],[w159,w0,w1,w2,w300,w12,w55],[w16,w0,w1,w2,w12,w55,w111,w80],[w16,w77,w0,w54,w2,w55,w111],[w16,w0,w54,w2,w12,w55,w111,w193],[w16,w0,w54,w1,w2,w95,w111],[w114,w16,w0,w54,w1,w2,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 976 [1175528051847504352,18027351372935029215,164649388896219272,1288054645131837744,8408529246747628768,17832214824201767710,4472075614501942813,14632197255209345483,14066115489263851711,5625859446115004424,3545210321654824723,16155306879231267040,218055365067415024,11607442406547417902,16213251679467590369,9925667567056249200,10075644995418816794,1010180347573892980,1655091920097050849,13645374556464115587,4235779962811102177,3540639706795773868,72364846891641848,7291634224932679425,5787437787038465792,12857507298329827056,16244502549570172254,16245012743836401920,1999440873256127986,16258305892584046449,78001517122268116,17398603696157417729,2007463763015508155,990626712383805009,12889478136469655822,1274526445882040486,5767582179560232341,11236815451761606805,1162316784238386169,3605455830266933472,16249858504754431809,1236503406165148468,77761004575067667,1878477249400877854,1464197266590580046,11538798110682517520,655591921233631873,5697943698170066879,5972058091559195962,1009091301003550545,5860028749688279825,12889666146157017090,5412786572174098708,1171064895130792161,1017639651303753035,9348679090986464747,11592548052405809216,4217215391645368545,7718624472534693041,76585997604950801,1874623828618924316,1657356179579081009,8623354852024574065,2163646128363043328,76631579242654474,2166324883549589018,1016886318593139147,1401147022348066298,584294642210247089,1454117390940416560,2450646350275288596,7282800473602162912,16160918732002101861,12011910134283411728,721545570633673472,2319441782764501822,2157537603822142863,5438959880908779863,338186762038901644,1374462870774610934,1923901357721327630,5408282953307447723,5411832604740673288,5475237533647930545,72485635379]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w16,w221,w0,w54,w12,w55,w111],[w16,w0,w54,w2,w12,w55,w111,w80],[w16,w0,w54,w2,w95,w55,w111],[w16,w0,w54,w2,w95,w111],[w114,w16,w0,w54,w2,w55,w111],[w153,w16,w0,w54,w2,w12,w55,w111],[w153,w16,w77,w0,w2,w12,w55,w111],[w16,w0,w1,w2,w12,w55,w111,w219],[w16,w0,w109,w2,w12,w55,w111,w193],[w153,w16,w0,w109,w1,w2,w12,w111],[w16,w146,w0,w1,w2,w95,w12,w111],[w16,w0,w1,w2,w95,w12,w111,w193],[w200,w16,w0,w1,w2,w12,w111,w193],[w16,w0,w1,w2,w216,w12,w55,w111],[w16,w0,w1,w2,w12,w240,w55,w111],[w211,w16,w0,w1,w2,w12,w55,w111],[w114,w16,w0,w1,w2,w95,w55,w111],[w153,w16,w0,w1,w2,w95,w12,w111],[w0,w1,w2,w217,w95,w12,w111],[w16,w105,w0,w1,w2,w95,w12,w111],[w211,w16,w0,w1,w2,w95,w12,w111],[w114,w16,w0,w1,w2,w95,w111],[w0,w1,w301,w2,w95,w111],[w18,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w2,w12,w55,w222],[w148,w0,w54,w1,w2,w12,w55],[w0,w210,w1,w223,w12,w55,w111],[w0,w210,w54,w1,w2,w95,w111],[w0,w98,w1,w2,w223,w12,w55,w111],[w99,w0,w1,w2,w223,w12,w55,w111],[w0,w1,w2,w223,w12,w55,w111,w80],[w205,w0,w1,w2,w223,w12,w55,w111],[w0,w54,w1,w56,w223,w12,w55,w111],[w0,w54,w1,w2,w224,w12,w55,w111],[w0,w54,w1,w2,w223,w95,w55,w111],[w0,w54,w1,w2,w223,w95,w111],[w114,w0,w54,w1,w2,w223,w55,w111],[w225,w0,w1,w2,w12,w55,w111,w80],[w225,w0,w54,w1,w2,w95,w111],[w114,w225,w0,w54,w1,w2,w55,w111],[w221,w77,w0,w54,w1,w2,w55,w111],[w221,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w185,w2,w55,w111],[w0,w54,w1,w2,w55,w111,w302],[w77,w0,w54,w1,w2,w55,w111,w80],[w77,w107,w0,w54,w1,w2,w55,w111],[w77,w0,w54,w192,w2,w55,w111],[w77,w0,w54,w1,w56,w2,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 903 [2167091307666857777,16255494331296330008,16115882716085207600,12327549416347736945,13977109563407145649,9563315199195093681,3589229379687486648,12333972803733102072,12326822228498950929,12370010151886891793,1273142242011978417,12329361664228659627,4067277714969009649,12802355714126934495,6995847729968818970,432909695782990611,1166741544876729873,2085690653134675715,14190868511822307073,17315015729782764768,16077921107703881723,6498148294097313633,10344770335325403481,1289170736868425750,15500820988884480032,9348714275363953425,1157450882083365696,9340503021062134318,1761434443576368922,6805466428899129641,1535974876818519638,382814893160587520,4036087494201106193,1946421742403694875,12902955063650038195,9231833952500265009,16155608424090110020,234996697133113921,1023409115732357426,3765915839629506616,3919329366380838987,4909629352354471608,6127147852642504128,16105547690882747840,3918979413056823681,11205487744127855390,1024569479126003780,1374497844660226884,1437789510599643521,3437110941756437379,1023127676811154099,16083235535948298296,5418674987457593985,220697711692809969,23453764435878672,915097697311228383,12443449761927655755,2070725375306096451,1735717501536427841,16234088806458597198,5196577284186407216,12761707292797283147,17399690081592705818,1225877542209144093,9808260670437480694,8205303494822933217,2167552023100330519,12327680947964838219,3846132416968440497,2283661783802674033,1023076548105808675,3765915839629506616,2157588232387171505,5408388534050899095,4284976521127860088,2184907183562772711,6293090927273100578,3119608014205310734,2159319321468228279,6141567535779692456,1390225470950453731,2053298634295153]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w77,w0,w54,w1,w123,w2,w55,w111],[w303,w77,w0,w54,w1,w2,w55,w111],[w77,w0,w54,w1,w2,w233,w55,w111],[w153,w77,w0,w54,w1,w2,w55,w111],[w139,w0,w54,w1,w2,w55,w111],[w99,w0,w98,w1,w2,w12,w111],[w0,w98,w1,w2,w12,w55,w111,w80],[w0,w98,w54,w1,w2,w95,w111],[w114,w0,w98,w54,w1,w2,w55,w111],[w153,w0,w98,w54,w1,w2,w12,w111],[w0,w98,w1,w2,w279,w12,w55,w111],[w139,w0,w98,w1,w2,w55,w111],[w0,w98,w1,w2,w12,w55,w111,w281],[w146,w0,w98,w1,w2,w12,w111],[w0,w98,w1,w2,w12,w55,w111,w193],[w0,w98,w1,w2,w12,w55,w111,w271],[w114,w0,w98,w1,w2,w55,w111],[w153,w0,w98,w1,w2,w12,w111],[w99,w0,w1,w2,w12,w55,w111,w80],[w99,w0,w54,w1,w2,w95,w111],[w114,w99,w0,w54,w1,w2,w55,w111],[w99,w0,w109,w1,w2,w12,w111],[w99,w0,w1,w2,w12,w55,w111,w193],[w99,w0,w1,w2,w12,w55,w111,w271],[w114,w99,w0,w1,w2,w55,w111],[w304,w0,w54,w1,w2,w55,w111],[w0,w229,w1,w2,w12,w55,w80],[w0,w229,w54,w1,w2,w95,w111],[w0,w54,w192,w2,w12,w55,w80],[w232,w0,w54,w1,w2,w12,w55,w80],[w0,w54,w1,w2,w95,w55,w111,w80],[w0,w54,w1,w2,w95,w111,w80],[w114,w0,w54,w1,w2,w55,w80],[w0,w54,w1,w2,w12,w233,w55,w80],[w0,w54,w1,w2,w12,w234,w55,w111],[w0,w192,w1,w2,w12,w55,w80],[w232,w0,w1,w2,w12,w55,w80],[w0,w1,w2,w95,w111,w80],[w0,w54,w1,w2,w206,w55,w111],[w205,w107,w0,w1,w2,w12,w55],[w205,w0,w54,w1,w2,w95,w111],[w205,w0,w1,w2,w95,w111],[w0,w54,w194,w1,w2,w55,w111],[w0,w226,w54,w1,w2,w12,w111],[w107,w0,w54,w1,w2,w95,w111],[w114,w107,w0,w54,w1,w2,w55],[w0,w194,w1,w2,w55,w111],[w0,w226,w1,w2,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1143 [8895937031582480576,8609569101386351799,8146572022598463547,1042665839196067134,9358329647987390283,13022910133928725163,17496217429672770212,3065760935110005509,12830558477289312545,4234706436051437700,4392338312815739682,12949177708703792971,6472222099248228595,945540021045350227,752129981642448377,8825448945245705591,1218938443238795806,13449073101073857162,5452320940314032292,16502600465444589573,5787916072600359618,723402395276496955,13580880150113395641,5812471231296421034,6176960396538151710,1381280730425922186,13190816960756624433,10312826114470114484,3835724964196578491,8822739068205059899,11869980864010718027,11745507189837363112,387842832362132744,2188521679603707120,13146394821695593615,28767189430654259,12922625239479761723,4453429090873128224,4262135405796866866,3112826480575812063,3536238453428826929,16079170111100138371,16299149828437517969,3665046528033368497,15869652793291944483,187213812949048395,6039141485711626719,16072882542348056821,5931946787137858449,2381880144428802620,17548308879742284321,7574476554339945276,12042054009178235474,12838393014066559803,1302570663322726690,16510902281184383455,5899525662273852712,16091452987195989497,14492008944186534801,6128024843794297013,8482779639766236,815347385778506534,2158029211481922597,14024735956637780762,802311484051862061,5931489804208439307,6128082230731475794,2158101985358192418,17560577074583953332,3106961827219501692,11664098404376859314,16078507253428462884,2472517036507747745,5941657559218528828,5414015189386785973,2550764005101872466,3004431045801229086,9381299509631521038,2466937203241655794,5419154721521918524,2157869794330473739,3612420311313238949,2670112449925293349,5815595323155854629,4272566646288491813,17526657510716067643,5931844693944076829,3676737553919357411,3915704319272289200,12949646859231399739,11027637899954464441,16069741110902715195,2159019599498066561,3108363013727676072,3536217632104603874,4435829251066689550,7364392490177870622,5419582505953731328,3726271302919196214,3920862527208445198,71500646088856355,12371757475708298595,4386570247679642299,1090978724320]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w159,w107,w0,w1,w2,w12,w55],[w0,w54,w109,w1,w2,w95,w111],[w114,w0,w54,w109,w1,w2,w55,w111],[w153,w0,w54,w109,w1,w2,w12,w111],[w146,w0,w54,w1,w2,w95,w111],[w114,w146,w0,w54,w1,w2,w55,w111],[w0,w54,w192,w1,w2,w95,w111],[w0,w54,w192,w2,w95,w111],[w0,w54,w1,w2,w95,w55,w111,w193],[w0,w54,w1,w2,w95,w111,w193],[w0,w54,w1,w2,w12,w240,w55,w111],[w159,w0,w54,w1,w2,w95,w111],[w0,w54,w195,w1,w2,w12,w111],[w291,w0,w54,w1,w2,w95,w111],[w291,w0,w54,w2,w95,w111],[w0,w54,w1,w2,w242,w12,w55,w111],[w0,w1,w2,w242,w12,w55,w111],[w243,w0,w1,w2,w12,w55,w111],[w0,w54,w2,w196,w12,w55,w111],[w197,w0,w54,w2,w12,w55,w111],[w0,w54,w1,w56,w2,w95,w111],[w275,w0,w54,w1,w2,w95,w111],[w114,w275,w0,w54,w1,w2,w55,w111],[w0,w54,w1,w2,w244,w12,w55,w111],[w0,w1,w2,w244,w12,w55,w111],[w245,w0,w1,w2,w12,w55,w111],[w0,w54,w2,w122,w12,w55,w111],[w198,w0,w54,w2,w12,w55,w111],[w305,w0,w54,w1,w2,w55,w111],[w0,w54,w1,w123,w2,w95,w111],[w0,w54,w1,w2,w95,w55,w111,w271],[w0,w54,w1,w2,w95,w111,w271],[w0,w54,w246,w1,w2,w12,w55,w111],[w0,w54,w247,w2,w12,w55,w111],[w0,w54,w248,w2,w12,w55,w111],[w303,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w249,w2,w12,w55,w111],[w0,w1,w249,w2,w12,w55,w111],[w0,w179,w1,w2,w12,w55,w111],[w0,w54,w1,w230,w2,w55,w111],[w0,w54,w1,w231,w2,w12,w111],[w232,w0,w54,w1,w2,w95,w111],[w227,w54,w1,w2,w95,w55,w111],[w105,w0,w54,w1,w2,w95,w55,w111],[w0,w54,w1,w2,w55,w111,w89],[w211,w0,w54,w1,w2,w55,w111],[w0,w54,w1,w2,w95,w233,w111],[w153,w0,w54,w1,w2,w95,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1672 [5621932704349037058,5425673245779165218,9739961407364637151,795853297532043520,12425760706973995912,12949969288467264035,17822729039237488115,17560391520621025821,1348861005212080669,3796968531261843489,4605526505781056290,9564168623775188156,3539864040636658616,12914549785807762171,6993565424269801907,3612767205686816774,4279323664596874001,12869919268825414553,4262149293692040041,3113785194996013977,13372232050386543283,1591568786088850019,16588611425018480998,2158730071467256210,2381880569656517370,18157039404214956577,1302439902776605499,6170037086142473583,1525350634666041823,11664085690989359665,2308972372887323174,2466630415229957413,4483812504387367499,12731807002157031434,7381931785170163968,2500115697571673703,3678066471905334062,12914549785842519867,13128945228400769459,7148941806329379219,17886439640129397298,12869919075936377629,11212724176591926121,4294529016974746406,475462240169238054,3885303227279859523,3531103858035834035,3732129857853724416,13823817254917611,14636188980647826379,6788736406845600715,4904888898401874824,4616222829726106470,2177038195264394416,9487453496412222344,12911735547628990943,3106906792203399954,15060969456612531,3797855958101854987,4833979916514341343,16393984662811063908,108106161027461394,3540165211698856200,12731685029755820049,1765748898383637264,12817087597114164512,3718710184929833782,15888949143497212929,9441040842152215516,310384842673467871,16358569869789409297,4085292092450118529,614587692440205374,17885596513918136592,4832648277518424861,12683044438549095604,4484091952534423604,9454554821135724592,7354660250592752539,10318364752156275474,17540146104383019913,2306840394895948573,2158151776035122226,1745199996078199723,5765381240473655345,1013891699863270707,3829502269920580091,1397073046596694291,2526857086535546417,2486517215300370945,9396272513794113604,81770551803259599,12988963332675339278,2473921894805939812,12878920485339013041,12817045676822807076,4767097799825695533,148942474710437892,16960202917891105147,6935558901206818325,1009105473995518177,1238789329929675131,16960190119966531387,12704943046349495829,16213017296390588951,1013523080671553456,1241619196986838707,4251697214419703395,11664125711709387520,4257697250849862849,12761813439531303391,12686932623187197459,12871814450908098583,13143674564722098224,18090417704342249235,12817221578350833889,12398879317658218783,1351607112111428011,1004831792921703345,12186160076956973861,1397973696935791858,13299058994794693150,13007596062829456258,6183173287469446992,16107328705155854613,13065190463412739745,18214662647915953289,16564505395947693826,17907369708314227777,6365061497884101149,6291616893835225950,17561044712295387726,16514952558535626520,3112826481038046000,816490596788495153,3822249390826894667,1374554687935846670,2453957499391489411,4252025878767280427,1235028330578950432,10530473812559075363,8205395740552667145,8527517]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w227,w54,w1,w2,w95,w111],[w0,w54,w1,w2,w95,w306,w111],[w105,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w2,w95,w307,w111],[w0,w54,w2,w95,w307,w111],[w308,w0,w54,w1,w2,w95,w111],[w308,w0,w54,w2,w95,w111],[w0,w54,w1,w208,w2,w95,w111],[w0,w54,w1,w2,w95,w309,w111],[w254,w0,w54,w1,w2,w95,w111],[w237,w0,w54,w1,w2,w95,w111],[w0,w54,w1,w2,w235,w95,w111],[w0,w54,w1,w2,w95,w111,w89],[w211,w0,w54,w1,w2,w95,w111],[w117,w0,w54,w1,w2,w95,w111],[w310,w114,w54,w1,w2,w55,w111],[w0,w54,w1,w2,w311,w55,w111],[w0,w54,w1,w2,w12,w55,w251,w111],[w312,w0,w54,w1,w2,w55,w111],[w77,w0,w1,w2,w313,w12,w55,w111],[w153,w77,w0,w1,w185,w2,w12,w111],[w0,w1,w185,w2,w12,w55,w111,w271],[w153,w0,w1,w185,w2,w12,w111],[w0,w1,w314,w2,w12,w111],[w77,w0,w1,w2,w12,w315,w55,w111],[w153,w77,w0,w109,w1,w2,w12,w111],[w77,w0,w1,w2,w12,w299,w55,w111],[w0,w1,w2,w316,w12,w55,w111],[w197,w77,w0,w2,w12,w55,w111],[w0,w1,w2,w317,w12,w55,w111],[w198,w77,w0,w2,w12,w55,w111],[w77,w0,w248,w2,w12,w55,w111],[w318,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w230,w2,w55,w111],[w77,w0,w1,w231,w2,w12,w111],[w0,w98,w1,w2,w319,w12,w55,w111],[w298,w0,w1,w2,w319,w12,w55,w111],[w0,w109,w1,w2,w320,w12,w55,w111],[w0,w109,w1,w2,w319,w95,w12,w111],[w153,w0,w109,w1,w2,w319,w12,w111],[w321,w0,w1,w2,w12,w55,w111,w219],[w0,w98,w1,w2,w12,w55,w111,w219],[w114,w0,w98,w109,w1,w2,w55,w111],[w139,w146,w0,w1,w2,w12,w111],[w139,w0,w109,w1,w2,w95,w111],[w153,w139,w0,w109,w1,w2,w12,w111],[w105,w139,w0,w1,w2,w12,w111],[w139,w0,w1,w2,w12,w55,w111,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1411 [2287742831535570865,12824868286282988539,11239602316969185506,17343617582280835297,11172089319581776925,8943570415053708824,2159647112356993947,9921853957306548620,2443215008626875196,307286835599643320,625015221966385288,9549962469829511947,2465862844405170497,5425484134820745507,17852796468570436131,14951096958998596802,16106200801912683209,12442413388929414224,9304766142981951711,10143360127361301499,9549965784667339724,9805202338812103368,4749118260222308899,2178502538572612744,4294407130334922825,9553405932088478011,18093250300534363288,5441668949366452865,13555258191719035267,12948385620475126664,9818889201301881923,4293145265725524100,3135781085594224955,9517456341518796820,16735909150228433028,9552666670624180289,12950458129782949960,2610847850782975123,17875212643211606833,17571952776751320093,8655341682370014237,5475284179376549891,3542346415429459443,2098099302570354244,1288895363886740274,4877955978000130433,4268072270671687694,12399554646191156139,1378419456126058905,5419187008192000507,2158547165153045555,9302200638833242989,7224076374229859983,18090417304934814006,9518503018850976785,2238712408687447576,11664123052358636620,9286760276092365592,4256661615267689240,2158206214031684507,16797846081022675853,2158257892134362610,3920827322343836573,2892018094978507057,5742672346353906930,154570123369556212,10973102472423087600,16080878917235188921,2444643098893172177,12889918833121419041,12692185782597390866,1313709215553655299,11034448154746565169,17852052672669392159,4148863347428681501,3653037202178474531,14173727298444729843,2526858810219049798,4845080699096014386,9371487678856568836,5959358718175039058,2189282892049343795,7367417361379701221,13969891052196082997,6011838555040521812,16515547902056097310,137135564174394225,8766825466531774943,8717411680758296727,849352799526103740,3719412434028510368,247143165224564582,10912356381226238718,3701595965533216775,1157442973298052043,4747644273602670595,12264621226735112564,3701595966247829987,1181694353878497720,382981933941973776,9460655881450505267,19173531667279880,4904739410424451659,1014443423893758566,45452771328005376,12759561389753783562,7977217232006637079,553961452223725846,1259633576128545712,1232598053091895219,106680187089479195,12761392914025679627,291049592970961255,6200417708648962673,8079397230000253093,2157456113898938382,16649094295402822718,14373849807396579073,8622044350138263410,17352623355331047546,8129234417781325341,2158005997095317719,78]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w139,w0,w1,w2,w95,w111],[w153,w139,w0,w1,w2,w12,w111],[w0,w140,w109,w1,w2,w12,w111],[w0,w109,w1,w2,w12,w111,w322],[w146,w0,w109,w1,w2,w294,w12,w111],[w114,w146,w0,w109,w1,w2,w12,w111],[w323,w0,w109,w1,w2,w12,w111],[w0,w324,w1,w2,w12,w55,w219],[w0,w109,w1,w2,w95,w12,w111,w219],[w0,w109,w1,w2,w325,w12,w55,w111],[w153,w0,w109,w1,w2,w12,w219],[w0,w192,w1,w2,w12,w55,w219],[w0,w109,w1,w2,w12,w299,w111],[w298,w326,w0,w1,w2,w12,w55],[w0,w327,w109,w1,w2,w55,w111],[w0,w109,w195,w1,w2,w12,w111],[w153,w326,w0,w109,w1,w2,w12],[w0,w327,w1,w2,w55,w111],[w0,w195,w1,w2,w12,w111],[w159,w326,w0,w1,w2,w12,w55],[w0,w109,w1,w2,w95,w12,w111,w193],[w0,w109,w1,w2,w216,w12,w55,w111],[w0,w194,w109,w1,w2,w55,w111],[w153,w26,w0,w109,w1,w2,w12,w111],[w0,w109,w1,w2,w95,w12,w111,w271],[w0,w1,w328,w2,w12,w55,w111],[w0,w329,w1,w2,w12,w55,w111],[w0,w109,w1,w230,w2,w55,w111],[w0,w109,w1,w231,w2,w12,w111],[w227,w109,w1,w2,w95,w12,w111],[w0,w109,w1,w2,w12,w111,w89],[w211,w0,w109,w1,w2,w12,w111],[w114,w0,w109,w1,w2,w95,w111],[w330,w0,w109,w1,w2,w12,w111],[w331,w153,w109,w1,w2,w12,w111],[w0,w109,w1,w2,w332,w12,w111],[w146,w0,w1,w2,w333,w12,w55,w111],[w146,w0,w1,w2,w334,w95,w12,w111],[w146,w0,w140,w1,w2,w95,w111],[w114,w146,w0,w140,w1,w2,w55,w111],[w0,w140,w1,w2,w273,w12,w55,w111],[w0,w98,w140,w1,w2,w12,w111],[w0,w140,w1,w2,w12,w55,w111,w274],[w0,w140,w1,w2,w12,w55,w111,w271],[w0,w140,w1,w2,w95,w111],[w114,w0,w140,w1,w2,w55,w111],[w0,w335,w1,w2,w55,w111],[w146,w0,w1,w2,w95,w12,w111,w322]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 941 [9765928754083201767,9360515389886799985,17845281144991130103,9740208837532278301,8702990161039489223,12151758865225525386,13589464252129149048,8717772655603775420,5409100003947781820,8072830651461471563,17354468024877365104,12733613344556531229,539248605909793732,8627779166903140583,2264780581251364731,4264356922582838784,521078381739654666,2371002395997897998,507675816038637168,8799479227659188030,2307828748923642848,10133100126688030896,839727847956762848,49548262591477515,16165485541855804270,8493917403638752179,16172434212375357184,557894430062241444,8463203040047348510,16155221539388718597,249495903820214639,53445569680376782,8103949354945873230,18016492257327062519,4268855498863513117,1010880026834613846,17738728957225777039,6824619242844868125,4916556435464592384,16157508209421528583,12096846445222256304,14893650989504150340,7366585019814694580,16157643731908026427,7929181009132327344,16187993163458817543,4281940190070708752,8838104569688952394,4933168262807521092,9430739348568546807,9358513058603917496,8703802149553877000,16190582188344574135,1011903191851677585,849524468831995791,6297451798988463600,2675332450828203559,1228920713406234805,9275603602355164080,13559776285867143904,16190452884071661066,52847682957467394,49786371307528300,16193743859732957774,792756730382573684,5409106049355510240,12892268940857803498,12126868947890486180,7934768629942366384,2159667464944844831,5447650020636770238,5421803921598873736,2157458094220364456,16005222980300160206,5436704537964310757,11869883322684429568,12016926654286051915,16114918444537652938,9820991016331950304,11565677620756602753,12430975432434769723,4272698043610474571,12151759621139769482,1005399412378895704,1034950362288809459,6220374257393744720,16169438893056554355,12692466170913087538,176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w146,w0,w1,w2,w336,w12,w55,w111],[w146,w0,w1,w2,w206,w12,w55,w111],[w159,w146,w0,w1,w2,w95,w12,w111],[w146,w0,w1,w2,w95,w12,w111,w271],[w337,w0,w1,w2,w12,w55,w111],[w146,w0,w1,w230,w2,w55,w111],[w146,w0,w1,w231,w2,w12,w111],[w146,w227,w1,w2,w95,w12,w111],[w308,w146,w0,w1,w2,w12,w111],[w114,w146,w0,w1,w2,w95,w111],[w192,w1,w338,w2,w12,w55,w193],[w304,w0,w1,w2,w95,w111],[w0,w192,w1,w2,w95,w12,w193],[w200,w0,w192,w1,w2,w12,w193],[w339,w0,w1,w2,w12,w55,w111,w193],[w340,w0,w1,w2,w12,w55,w193],[w26,w0,w1,w2,w12,w240,w55,w111],[w197,w0,w1,w2,w12,w55,w111,w193],[w341,w0,w1,w2,w12,w55,w111],[w275,w0,w1,w2,w95,w12,w111,w193],[w275,w0,w1,w2,w216,w12,w55,w111],[w198,w0,w1,w2,w12,w55,w111,w193],[w342,w0,w1,w2,w12,w55,w111],[w0,w1,w230,w2,w55,w111,w193],[w0,w1,w231,w2,w12,w111,w193],[w0,w1,w2,w236,w12,w55,w111],[w0,w1,w2,w95,w216,w55,w111],[w0,w1,w2,w95,w12,w240,w111],[w0,w98,w1,w2,w95,w12,w111,w193],[w237,w0,w1,w2,w95,w12,w111,w193],[w0,w1,w2,w236,w95,w12,w111],[w0,w1,w2,w95,w216,w111],[w275,w0,w1,w2,w206,w12,w55,w111],[w0,w1,w2,w238,w12,w55,w111],[w26,w0,w1,w2,w12,w299,w55,w111],[w0,w1,w2,w95,w12,w299,w111],[w0,w1,w343,w2,w12,w55,w111],[w159,w275,w0,w1,w2,w95,w12,w111],[w159,w0,w1,w230,w2,w55,w111],[w159,w0,w1,w231,w2,w12,w111],[w0,w1,w2,w238,w95,w12,w111],[w159,w105,w0,w1,w2,w95,w12,w111],[w159,w237,w0,w1,w2,w95,w12,w111],[w344,w194,w1,w2,w55,w111],[w344,w195,w1,w2,w12,w111],[w0,w1,w2,w345,w346,w111],[w0,w195,w1,w2,w345,w111],[w0,w194,w1,w2,w346,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1019 [5413397652424492039,18311062572303954096,6777553907537805584,3264555244737741947,14893468899158909115,2162772802519610564,16175590706678784123,16187309367532127152,720760339972187810,12268105431685073422,1089300068489405460,11796836307947905574,826281401851529290,5190551026964674571,16734033842669860996,16192165472885953456,1009462865376084912,265746886260142097,1011967636033024085,175728899261173791,216299354888134512,459426768124851762,12878922907347977065,11221731375746003723,4294528604550931232,2524710557702947360,8434663978766545443,2440989344075219531,16163947399678985479,161568973130695857,6191042410467950626,50522573325590763,1157425868973475614,72351318783422720,1059857401086341599,16144877069806092894,16484265678667374628,14280997994395648001,12682333492185849956,7927195165217856273,16942736069751091211,12700329210475077301,2451453680559329440,13885690613557043797,795886018468737571,2314601653085641132,6133904900717944912,1950535967125320162,16144176484367954465,2689865128702119952,9903452986867929684,4905563534218173946,2385519886580260337,168597167453904426,793231716535902465,12409636047148009698,14101811610129494495,16083395842414881578,72351774076183537,2453069978058797579,6129416735004782656,5859431970479886370,1274830002552179525,74884439048698402,1531880578659655681,16960186906888637266,6774333279858012165,802778732770168323,6774370741100891136,16154417107001155660,12927032416235753904,216184936882974208,135849135644027406,1157467580911036980,3323850185086470946,2158369105520401657,8463203040047604874,16155221539388718597,249495903820214607,2197158992308732878,4914515724808172512,8074919191783333943,274160434321547294,3882163215423386526,7133981109153650259,1167697567845]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w194,w195,w1,w2,w111],[w0,w239,w1,w2,w12,w111],[w0,w194,w1,w2,w95,w111],[w200,w0,w194,w1,w2,w111],[w347,w194,w1,w2,w55,w111],[w0,w239,w194,w1,w2,w111],[w348,w0,w194,w1,w2,w111],[w349,w195,w1,w2,w12,w111],[w350,w0,w1,w2,w12,w111],[w0,w1,w2,w12,w241,w111],[w351,w0,w1,w2,w12,w111],[w114,w339,w0,w1,w2,w55,w111],[w0,w352,w1,w2,w12,w55,w111],[w0,w1,w353,w2,w12,w111],[w0,w1,w354,w11,w12,w55,w111],[w355,w0,w1,w2,w12,w55,w111],[w356,w0,w1,w2,w12,w55,w111],[w26,w0,w1,w122,w12,w55,w111],[w0,w1,w2,w187,w12,w55,w111],[w0,w1,w2,w196,w95,w12,w111],[w0,w1,w2,w357,w12,w55,w111],[w197,w0,w1,w2,w12,w55,w111,w358],[w197,w0,w1,w2,w95,w12,w111],[w153,w197,w0,w1,w2,w12,w111],[w213,w0,w1,w2,w95,w111],[w0,w359,w1,w2,w12,w55,w111],[w0,w1,w360,w2,w55,w111],[w0,w1,w354,w56,w12,w55,w111],[w114,w275,w0,w1,w2,w95,w111],[w0,w1,w2,w276,w12,w55,w111],[w0,w1,w2,w122,w95,w12,w111],[w0,w1,w2,w361,w12,w55,w111],[w198,w0,w1,w2,w95,w12,w111],[w305,w0,w1,w2,w95,w111],[w0,w98,w1,w2,w95,w12,w111,w271],[w105,w0,w1,w2,w95,w12,w111,w271],[w0,w277,w1,w2,w12,w55,w111],[w0,w1,w247,w2,w95,w12,w111],[w362,w0,w1,w2,w12,w55,w111],[w0,w248,w1,w2,w95,w12,w111],[w0,w1,w278,w2,w12,w55,w111],[w0,w1,w363,w2,w12,w55,w111],[w0,w1,w354,w2,w95,w12,w111],[w200,w0,w1,w354,w2,w12,w111],[w364,w0,w1,w2,w12,w55,w111],[w365,w0,w1,w2,w12,w55,w111],[w0,w366,w1,w2,w95,w12,w111],[w200,w0,w366,w1,w2,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1623 [4242424332014806579,10644837153436479968,64071470553996201,11140217605900101171,10317802823968754320,3316344773530564205,12878926275894326838,11221731375746003723,7350264242895004448,3674979172637434768,218706202995561392,6220363752406030638,3449868793093125491,6211927711247743792,6211929764315325883,3991972017180218086,6152855413926090102,3718772184128888406,2175444897561785190,10417874026595738368,6932788981801783299,229687085746053126,6293557713051714478,8123090742455712224,16184735735792001054,1080309097894382014,3991934461123436035,11221734274432907232,9922331867202072763,3473119867297315652,1023515247529472479,301811818709419080,3905797368385233028,2193780991609312256,7364368369017107424,16145932503632175159,16145686545878941723,339423960435348503,1990029301116887056,1648342072672982625,1216047344803418080,12701535603339952384,5769112428382007580,12266876558495572741,3837979540343140835,136289977746274272,3674994038543365808,13108604331970529208,4617096196517229406,72083377548756848,1275613722730573909,4236376383447138587,13926274643782840799,153176552484495162,4072157773095363342,12754479240620030147,5765701559921934652,221111848503677360,235109049126962195,11545188880793940002,2175242149172294842,3521874410877235680,15232569133178371,4847684318866381619,171772166461735939,1946429364175483163,13767507476193219656,594478658262544408,13108582411206144067,11386019289698074718,7199933002773368323,17150664162567795910,72184046431714819,3316072106679918748,2377971936535449782,1009103188982281472,4746952341219466758,3718710184929833776,754089125232444417,4482473471418650784,9358513258926027035,76001790044093128,17428713723356461105,12818104366719386436,1170992646130625374,11532087730666627915,1009282481064707408,5238213259164950545,2177974424028852547,16155444433432315904,10024435815023751985,1449599720723854388,3581235820252737574,223826524183495088,4629702755618390288,166103164868182752,76564484113039632,17461900745176428762,76631567283430669,9381691838477372023,3538441402694627807,3084731281949206562,2157976993080086558,12835505301659853919,2787746861376517470,12837543873581457418,16321646558436855332,163301960723795457,2174589767041212433,1419163154493678080,76673828662804785,2158263282826218007,2017716768489922927,3316747512261864967,16229581151308287498,11534015521017102385,1243352976775105092,1648371339923489312,4907199632622138859,5645671674752513,16214454681711652881,12760493775398180785,16186979717198296414,1950534317585244884,11534015527224848609,1243346173546510916,16154726329257886240,1576278562866326292,6160708]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w1,w175,w2,w12,w111],[w0,w1,w230,w2,w95,w111],[w200,w0,w1,w230,w2,w111],[w0,w179,w1,w230,w2,w55,w111],[w367,w0,w1,w230,w2,w55,w111],[w0,w1,w175,w230,w2,w111],[w368,w0,w1,w230,w2,w111],[w0,w329,w1,w231,w2,w12,w111],[w369,w0,w1,w231,w2,w12,w111],[w370,w0,w1,w2,w12,w111],[w0,w1,w2,w12,w250,w111],[w371,w0,w1,w2,w12,w111],[w227,w98,w1,w2,w12,w55,w111],[w105,w227,w1,w2,w12,w55,w111],[w266,w0,w1,w2,w12,w55,w111],[w0,w267,w1,w2,w12,w55,w111],[w0,w372,w1,w2,w12,w55,w111],[w0,w1,w2,w95,w12,w373,w111],[w374,w0,w1,w2,w95,w12,w111],[w312,w0,w1,w2,w95,w111],[w0,w1,w2,w95,w332,w111],[w1,w2,w252,w95,w12,w111],[w1,w2,w95,w12,w111,w253],[w227,w98,w1,w2,w95,w12,w111],[w105,w227,w1,w2,w95,w12,w111],[w227,w1,w208,w2,w12,w111],[w254,w227,w1,w2,w12,w111],[w114,w227,w1,w2,w95,w111],[w0,w98,w1,w2,w279,w95,w12,w111],[w105,w0,w98,w1,w2,w12,w111],[w139,w0,w98,w1,w2,w95,w111],[w0,w98,w1,w2,w95,w12,w111,w281],[w0,w98,w1,w2,w12,w307,w111],[w0,w98,w1,w2,w12,w111,w89],[w211,w0,w98,w1,w2,w12,w111],[w114,w0,w98,w1,w2,w95,w111],[w0,w1,w255,w95,w12,w111],[w0,w1,w256,w95,w12,w111],[w308,w105,w0,w1,w2,w12,w111],[w105,w0,w1,w2,w283,w95,w12,w111],[w105,w0,w140,w1,w2,w95,w111],[w105,w0,w1,w2,w95,w12,w111,w284],[w114,w105,w0,w1,w2,w95,w111],[w0,w1,w2,w257,w95,w12,w111],[w258,w0,w1,w2,w95,w12,w111],[w0,w1,w2,w95,w12,w259],[w115,w0,w1,w2,w95,w12],[w0,w375,w1,w2,w95,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1944 [1225507968461812449,1200660113582461286,229702711251955969,434037753578914192,1157818995956913710,220131099559006238,4251697190127017457,1592310952674474905,10583477335021937376,13028552945247989912,7034061095641724110,1499334525773144086,5480906818623453982,17638332405761704880,1259712739741014557,16947293402594259302,342556676176170060,12817531257558335611,5626791531940360471,135390659440908603,2157571225793269264,3315546531797493391,6919323639254417433,16955185623573857121,7357157846118689612,13970185496463343105,16157620937861226657,720605700661578404,11532165439555004974,16149364968085561568,16147200707795509523,1014507353544859165,1157706789144302664,3677264416929399263,2162079952642523392,666536461119525908,16145880869125555454,100794292794429875,12288812334771470702,12283358049487534760,8478120352045098326,6154019855722759451,11738416338324404086,12989856933113411495,224620544164855296,2355912618552978222,12682337761841186130,13108608654014174464,11387162781790961758,12901670599747382787,16157438478263194032,2157421318666981394,12691712545522758797,5927898267147940113,3508341506342914827,237298846591361247,6968564738098914590,5859710976627442533,4260460271666090498,3674949737196336533,3317473972543199648,11034450214821843125,16150436757779647410,1446014883834368031,1244220680736884766,5063319494288720838,9302576908536267073,1015017750278849579,2158935493589435490,16078899138708726943,7358360770287396545,1590159234486900329,11075022845533883281,7706185776180127266,11680681665190831650,1229001367402703498,5215773504120032932,1421070995418304420,2159492119147725098,13747271572310337039,8613846504043989667,7234517548708795320,7227821887966830948,4939355835401856070,5072291532844188646,1613430389406459438,5063750526016185444,4964685756043107862,16457347538854306918,13052910452770890848,11197462380487422544,5842682424695547237,6968650949377176843,5934321399642804450,7302089375140091403,7281008215810533646,12151181007440059035,9947794124971883595,1913169882028657527,8853828346819802296,16116283188374063738,4300640637075106801,17230203382973561511,17428789832777769002,17909820953080839821,14450539273931722797,18143347634524065414,18383113155183819803,12432372555001491464,11927083236520907496,12378876106401622302,11531919615626547112,12949357240120942780,5405127822558869075,3241837819161052475,13614908344184151611,4264974071835582211,9597221338581426073,4747150804171964897,5206465268777324820,4957370213640040836,1459498646306001121,10468979387088322884,3521563752035103803,9819115681322572553,3459638844661711643,3694284431176255491,16155541337775538992,18070697229634736965,4938328420272050221,5420991578715174987,16069304925641051640,207069418946995202,14572422451038169252,3312250915826437804,16121941887652388704,3312538460887360770,12693117232964396400,2689361977471202227,16069895642402590873,13602629200905394178,3713380319020052963,12258237312501133595,4688265027551884204,221860470367431700,1009282481086586914,8013224542933815692,16395410527665341254,945179003118128129,1946147820509790259,4763544260009009587,5333159169340080676,153160063272219300,16150154692872126528,1946575396052927041,3747997868687033091,3581235858916881248,4198535426379907504,4912615700801651504,1274765261106331699,1226179429823209755,4688284599851812000,15856047284]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w376,w0,w1,w2,w95,w12,w111],[w0,w1,w262,w2,w95,w12,w111],[w0,w263,w1,w2,w95,w12,w111],[w114,w237,w0,w1,w2,w95,w111],[w0,w1,w2,w95,w12,w265,w111],[w266,w0,w1,w2,w95,w12,w111],[w0,w267,w1,w2,w95,w12,w111],[w268,w0,w1,w2,w95,w12,w111],[w0,w1,w269,w95,w12,w111],[w270,w0,w1,w95,w12,w111],[w114,w0,w1,w2,w95,w89],[w0,w1,w377,w2,w95,w12,w111],[w0,w372,w1,w2,w95,w12,w111],[w114,w117,w0,w1,w2,w95],[w310,w114,w1,w2,w95,w111],[w0,w378,w1,w2,w95,w111],[w0,w1,w2,w12,w379,w55,w111],[w0,w1,w2,w12,w380,w55,w111],[w114,w1,w176,w12,w55,w111],[w0,w381,w1,w2,w12,w111],[w0,w1,w2,w264,w12,w55,w111],[w0,w1,w2,w382,w12,w55,w111],[w153,w1,w178,w12,w55,w111],[w0,w383,w1,w2,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 415) (nx := stop_x_6) (decHints stop_P 1175 [11550045363718787355,1225577697275548689,16249458338876300824,9814207465334182256,6709786941054648803,7798768100837491171,3459670718130885684,16149407449912906163,153179852454363408,136072389154522126,2157560535508655664,13048371866237506442,4982459896147575056,1049497254128783664,1275426612260582212,4166356573895209243,12408582593186967043,2450856721817063903,4908942345689436592,153176552248489138,5452203532002320179,1954054127334792691,1226177439653695921,1063566399045764256,2174343476436811810,1226177227313439243,12394260400542271648,12402394552468637378,8583348319230280836,151769644996369186,2315488070035849755,16080177786928505266,289356422123376337,10672971465986621476,1446800351434253312,1482040606166618340,1806299821531868692,4971162486830567950,5280832374166399249,10778685464029512337,5919226711455712581,816367751899337810,3471703878110602533,2613007199560173636,9453366855645537365,16157442405992358811,4847777195169022224,1274830075614863409,5332561988549195827,153176552350370724,3702490086719046707,5261999190302729778,2162575558027817184,226036503913631268,9531872118624175234,17519374538966908992,6030980867091173421,7306357254526413602,13372231904352625235,2694935303896323427,801836872531403621,11172191779945590966,3929723143507354406,13372232050465449577,7607395842707808867,16174361809131368960,6823559130815681569,163609726978754027,2708393552711123470,6438275383616214422,12695068018646948185,6238981822163590649,3310402353637488997,3310402347571172816,16544370538863744400,16390321401981647729,8516504215674565472,11051998840040810873,825974467270686566,16191389220754995942,2688931579533738002,13317670812259779072,12924968002339033264,1157537480728380128,13065139354402292309,1009384668472148144,206987500865523201,16069382163207206590,5311748884007393,6321744717961628014,12889466595080921175,205635956227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 648 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w54,w1,w2,w10,w12,w55,w111],[w77,w1,w2,w10,w12,w55,w111],[w109,w1,w2,w10,w12,w55,w111],[w146,w1,w2,w10,w12,w55,w111],[w192,w1,w2,w10,w12,w55,w111],[w1,w2,w10,w12,w55,w111,w193],[w159,w1,w2,w10,w12,w55,w111],[w291,w1,w2,w10,w12,w55,w111],[w1,w2,w186,w12,w55,w111],[w1,w2,w183,w12,w55,w111],[w138,w1,w2,w12,w55,w111],[w1,w2,w10,w95,w12,w55,w111],[w1,w2,w10,w95,w12,w111],[w200,w1,w2,w10,w12,w111],[w1,w2,w10,w294,w12,w55,w111],[w114,w1,w2,w10,w12,w55,w111],[w1,w2,w10,w12,w233,w55,w111],[w153,w1,w2,w10,w12,w55,w111],[w70,w15,w1,w2,w12,w55,w111],[w18,w70,w1,w2,w12,w55,w111],[w70,w109,w1,w2,w12,w55,w111],[w146,w70,w1,w2,w12,w55,w111],[w70,w192,w1,w2,w12,w55,w111],[w70,w1,w2,w12,w55,w111,w193],[w159,w70,w1,w2,w12,w55,w111],[w291,w70,w1,w2,w12,w55,w111],[w70,w1,w56,w2,w12,w55,w111],[w70,w1,w123,w2,w12,w55,w111],[w303,w70,w1,w2,w12,w55,w111],[w70,w1,w2,w12,w233,w55,w111],[w153,w70,w1,w2,w12,w55,w111],[w188,w54,w1,w2,w12,w55,w111],[w77,w188,w1,w2,w12,w55,w111],[w188,w192,w1,w2,w12,w55,w111],[w188,w1,w2,w12,w55,w111,w193],[w159,w188,w1,w2,w12,w55,w111],[w291,w188,w1,w2,w12,w55,w111],[w188,w1,w56,w2,w12,w111],[w188,w1,w2,w95,w12,w111],[w188,w1,w2,w294,w12,w55,w111],[w114,w188,w1,w2,w12,w55,w111],[w15,w1,w2,w12,w55,w111,w141],[w18,w1,w2,w12,w55,w111,w141],[w54,w1,w2,w12,w55,w111,w141],[w77,w1,w2,w12,w55,w111,w141],[w109,w1,w2,w12,w55,w111,w141],[w146,w1,w2,w12,w55,w111,w141],[w192,w1,w2,w12,w55,w111,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 4128 [16220834473712824545,9859737153996701617,13885653423123132544,18091517369773994163,11351566115572421297,2166990844857170995,3102437745043378963,11239599264194629627,12766439946561749421,1386126903205867826,8205870164732872462,8102112993224764187,1369951290330738975,3102438989040285470,3110601355613642353,16225080985512915425,18092080204700676784,1374362127327698843,79964379843162899,10205633606268858800,25632876493478423,8582455469329670327,1112635789533502747,126201034556094209,6589249219380764700,1971292798502066971,795548343802135823,8880540183946125323,12804139948717375857,17812297616870395249,1009007574588087056,8613025553657300919,1945756251179581711,17417073952939858796,1945655212080478112,12752511063453036635,50911833842408192,1215985209997373854,4301131964513005792,843546408228435555,12539057115628975006,33538662848726711,2309822004545518855,4326570215142318128,2666329991197799717,13884968964344991781,5860240868214091779,50947019402908171,5929334959967056,5845871445259932085,815350673019583521,4326645372865130507,50947018030005282,819095489367639151,50947019383317820,5773808252453135653,12817344706187578885,7202133226005856449,16667270743574557408,1010054734733009713,265153235067199675,3106095176117984158,14096532579202050833,3106106239954400195,12767172277753262363,12745662766458974481,1957800352031642047,12907122136206879515,12732151734932190145,12683747401916281264,12803833912137288453,2164173159426164738,6564940985079106587,8356429940562899035,410073904125074176,12803939468391940143,10313720386717659570,13092547895968711103,1144462046028065541,16154447056882364421,17294983120683010227,1232580107892294149,5681517052578814491,797040411634804868,5629892552035083,16145457510210355220,9300412703698956721,4577260000464345947,13092262874988413191,16191566634423452657,12970725026167852544,1239338447776252128,12830623491467321267,1386048973767251922,18091825216686861099,3102437748936021279,3870201851363982099,6557560960223228872,9633674983266715056,1950369805053733723,3106077126871945515,1950816966131322971,12754200680406779313,270463071703215616,6908565672324956220,7138206234469314576,1360150721898349334,6918479783983273696,1319924958646763857,13050869547790349659,17513185081711137104,382818063142315568,3508688964567433761,5764806583237631823,2517709051565068299,7926618262269725440,49786120096666907,5988383419476336651,13842664133408852822,5755654062594977280,54529042414436528,16145651002207744286,4540686308149121465,5887678177706409476,16157963286724259851,1316655352396263756,1216451497739866477,3750959940217898056,12973537107707511619,16256890067642173504,5058501449936548672,7234017077093615214,12768026186268886068,4846226431173463573,7080330726154177347,1216451497739884307,1014231518218318920,5059626250130436508,5063814057119911491,8175216829369955395,9635218697915363698,13212169830568581979,8331853610851463872,8270607927524684193,8662428359086947343,824358531413231500,8620426732580356343,6590785695595412410,818371708723444666,12733671928340378207,8182133666744816496,2356356480619039937,9635394619775892263,13212169830572776283,8991275543422532800,13477966849513682808,12734977394300448951,12734977273334901680,3112587018923719600,2747391533653897483,2998184262930673843,7017559169815488187,834119625890554721,7148957959710281910,1019536638304039734,4135309300800349750,815755668918735846,5931897258970403298,2821344032881714453,3974186041839408503,5990444053325460194,16308957179046601297,2676557847099232592,2455910012999061685,2400737816801780307,2675789867552297554,16504375290723706149,4075626766433146144,16078503920100487650,2689224387381308464,8170063147460351246,3900809631251180323,7017366015792518678,821256792383369011,3630436982547528505,7761841513175918135,8319946446122399538,16585685262612522905,10657268668031186578,1347466980429771113,1016479890123545393,1372304908258756625,1455897376755758179,822545349963104668,3752646603262608907,12767216082941591828,4914612768517393216,1302719738753205827,4775419866216800578,12758164636652073761,17524740983910769739,3765925268442968946,4846476152979276987,13492982444068127041,13478784690047631638,7233964364928270870,2676592979935007844,16078512923053544881,2676287254832499280,5931892810026471605,1031523386859238689,12845431693760603474,4923892647214495056,4996253770059964754,803342035265594085,6174630057834860883,815350890723871570,13045612431990469477,3739770414424961888,7302036307161691413,6968567882283554102,2356802123249050966,12836707385968997669,10546226524130005330,12849492466374775121,16288202796805988944,17533166824884341585,804334795946443789,11036446441776435807,2996399031054577842,2356830823348015701,1491002960859843345,1014067615790534987,16256863355215617579,12878094996332220544,4326189872957130436,12790752359182187531,13022304249141988882,17878755856083044793,14030991137702707602,3105709892057515510,8149742674880438171,12718694243624924955,17037241080152294130,8174325453244021767,3102437745255115793,9925847733519954615,8154627047317795297,9358932422225009438,3134929318862853471,4357709394166754161,25615351385099783,7759899935751518987,10232379429712673718,13144241208330751489,11169769341500393913,818475403572632032,2666734869174946640,15492863295388471333,666258968454577158,28693113174098101,4326570215142121483,13048401604938697472,3184188712681760,95056196084478133,1518288462624656174,12733095967739040706,6724119482013649744,154595781532930059,2466851886611834149,16069042482247109436,12685002993597153344,6125470538812567040,12683738668079363808,738479417108569600,2193500082007989038,842344359503033312,16099816401201240974,12761822421562818624,12721291444139793153,1639463214782356226,11247108607631386268,17347894081351322624,45869834199590546,3318096708637842267,1181642676228589062,3103537689087947259,1237103074299548344,11239601251041422331,6857804623534588184,9922489675081232660,13265380958490362124,12876243900666852789,1976530144437851129,1615579506427365056,11168993062881861787,11213400882137832294,5887712222181855968,817884967069991346,50997553979722166,1156106467960468766,12778413431125655775,11169226153012503129,49540393585764127,16167929285105999957,819848703120219026,16146495469316478208,17776235885926277168,13105532378787987465,603372407461687574,124377043435609603,1166397329034698768,703370893940875355,229128402615956547,1455047521639308526,3594157336580186179,4301774781245813424,13182602379263935408,18123030971054999282,12768234043832656235,4268028154077711890,12763130645352493647,12759281666940084159,4292493111622499103,3103740666891218731,3103308973788506898,4322067882502726193,12696176244951265970,17800204783725569010,2168121494794799078,1017320021659039415,2285355977414701355,1234322135114185585,12718160910743482875,1346877632393188019,18091267529668498097,11529674035804449575,13704310521029819183,8175923384714162181,8164761489466485617,13190532520461666107,16209877759223260928,11482835402299766198,49733821570240420,409833844116250459,3173636646045683503,17363346987517403227,13704301518297067835,8175923384822050821,8338173850146597745,8073669926736421623,6590374704744476702,801546310342931888,8250413100888532400,411804174968534455,1009243930754771979,3683381961306123779,3148825813661528934,218037257548729266,3300598131077726]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w2,w12,w55,w111,w141,w193],[w159,w1,w2,w12,w55,w111,w141],[w291,w1,w2,w12,w55,w111,w141],[w1,w11,w2,w12,w55,w111,w141],[w1,w56,w2,w12,w55,w111,w141],[w1,w123,w2,w12,w55,w111,w141],[w303,w1,w2,w12,w55,w111,w141],[w82,w1,w2,w12,w55,w111],[w82,w1,w12,w55,w111],[w1,w2,w95,w12,w55,w111,w141],[w1,w2,w95,w12,w111,w141],[w200,w1,w2,w12,w111,w141],[w1,w2,w294,w12,w55,w111,w141],[w114,w1,w2,w12,w55,w111,w141],[w1,w2,w191,w12,w55,w111],[w1,w2,w12,w233,w55,w111,w141],[w153,w1,w2,w12,w55,w111,w141],[w1,w2,w12,w144,w55,w111],[w204,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w384],[w297,w0,w1,w2,w12,w55,w111],[w0,w15,w1,w19,w12,w55,w111],[w0,w15,w54,w1,w2,w12,w55,w111],[w77,w0,w15,w1,w2,w12,w55,w111],[w0,w15,w1,w2,w12,w55,w111,w193],[w159,w0,w15,w1,w2,w12,w55,w111],[w0,w15,w1,w2,w95,w12,w111],[w0,w54,w1,w2,w19,w12,w55,w111],[w0,w54,w2,w19,w12,w55,w111],[w77,w0,w2,w19,w12,w55,w111],[w0,w109,w1,w2,w19,w12,w55,w111],[w159,w0,w1,w2,w19,w12,w55,w111],[w0,w1,w11,w19,w12,w55,w111],[w0,w1,w56,w19,w12,w55,w111],[w0,w1,w2,w212,w12,w55,w111],[w0,w1,w2,w207,w12,w55,w111],[w0,w1,w2,w385,w12,w55,w111],[w386,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w19,w95,w12,w55,w111],[w0,w1,w2,w19,w95,w12,w111],[w200,w0,w1,w2,w19,w12,w111],[w114,w0,w1,w2,w19,w12,w55,w111],[w153,w0,w1,w2,w19,w12,w55,w111],[w0,w1,w2,w215,w12,w55,w111],[w0,w1,w2,w218,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w387],[w0,w1,w2,w300,w12,w55,w111],[w16,w0,w54,w1,w2,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 3532 [5694520765590825840,2440994244714833158,9164490028714745888,153124728624730115,2672075099533870373,50949513595183122,5859836384605373008,1307451357320315218,5919149731529171477,2170853127737135442,6056761115588362251,11470107508608422432,17509135543089242119,6134471484157993609,154532305024704546,526694520291188768,18136805790162377518,7927309937512814093,13475330844193538271,8516885252399104319,2162010455952449635,16149369365953842689,16073875226780229650,693290734166476000,124377034843586049,2163945394472541966,1255200289274781852,6565368857321791595,12713627173814448608,302096411245172725,12245533793624637854,11483619691304347632,3521836764535831303,215613328410262240,1010000399259721659,7714105109575308337,14844442720264958176,2612683730755388849,17439342943056963040,5913472892865095181,12793346315427644453,12816696917770311093,16135849876816694024,9651216961415876576,17374341085245675697,14982613960057135094,626557868003946511,1004455573453473151,16107971107302715598,1158252894763872496,1006752363841269251,13309809118559308623,1006537883842973173,14847796995818490767,13093264873377216799,1439075143654547957,18428060465000741791,9799760156429111053,3431761632449060699,14047781736590621515,6558842242637445956,25633305456062970,3463321165959004180,17356609472301293584,4899935364924962224,13407249008387811826,12996005000006596275,810670314096689414,2319430435743006905,1229376438013734944,1240094851023745371,17488886786246249203,1295684444428636468,2283626359640232955,1034642639544062459,18118014231063420707,2499818574384202207,12831512982170698207,6582888290114536114,1226580745017024555,12760298779344704176,17367482543196143877,3103016485650116365,2316222790545529617,18303210689959191040,12875230587195879945,7067873146676576770,1585326602284509664,1247696237274259477,1163436212977054245,792645776799101441,16167929259955979600,12870708151251379494,94578212114275824,171793881979035905,3536207860029502750,13501557560622911851,1295648224835007925,6562062627217990027,12767618542166043483,2390104163132451618,16155013407938912945,9079450410305152561,9795523390235956491,3629341708383162592,13609996869991533397,76001052654961152,10537866436364382846,18303285456763285545,5919383717571064323,12692516056177969445,7716904439825499830,12731776203668261643,7711764208698175488,6560350029502341259,794240677081733995,818259876448874507,12905911008386670635,4688726990324318897,4818873677421751089,1945596975088147976,4835462040244982193,1959356224948515604,17523521663551868931,3677101170037674013,4827916378939867360,12961449565859219008,1947156051973727521,16151562094095762096,16150999118869696545,12817344664845688851,1864643138011660977,6570204307582476331,13524785636117967584,15997690100636847025,4458564859287582307,626486064812405728,10023624848004198683,11248585091751612849,14950558852202601488,134879362344089776,12631275375098334220,5466086199214698770,12754476108796269023,16154694970446116870,16942173647311417634,3110632951210581553,17523834980902244368,12701331977203339293,576605316610886420,8882280520421257267,16938578188543427430,34682651474673889,3542981586299400968,3536301034751687454,13194897591318853491,2315044066974647111,12690776423355592928,534639101014576646,4846721257652216027,5408276356405900000,16180031256863463600,794041438085268529,1010691842390229506,12687166876540601090,216308082208268036,1165080024365210400,1946429364175483163,12902867101378155592,4830184281325047857,144681450539664136,17547229419374096147,4629770799374615684,1946508590538154048,1004607697694101937,3544365964035035478,9172408263890337559,8205894839203613452,18281196692023672241,1634575893980386138,1015754658537411352,6779431325037107631,2166233748387225823,17906630835561370384,3756528970547536413,16226504510021695457,9447337530768741875,986817195855651295,16653661795641319681,6779712803941088690,18309984479073427679,1980213704762725123,8198551821779145137,16145810435570932766,8135179885163423729,986419783550427248,8582871818076020599,824281909197414879,1274573530405674480,1281258563671294385,8228603189133390303,7748714416763745975,12831282024693545103,15839755814927535622,2159120532978206576,2159108944190991171,17812263215144042595,1950533703660438301,1232597730974571265,10023624092088830747,8952613862777031680,16216529279829179392,21974702236896259,16213257730260013057,79676878378704368,12761813419030191131,74504805218457777,626486061925253403,9159769901442494656,550035051477343741,10019606489869545584,16145698447925711040,30135419492834833,16154694970455039480,1013794667871799232,1780577215244132635,2161080075693402942,1392489685269055714,1161558181295427088,2157523366218567184,9448463430500605939,12803753192977482207,1953173671510585784,10023776995450231569,1989483400210264080,2165588599185145995,8132217638172563119,1157706652460659167,2211163925775450128,11704856398777939742,16073373183499018242,1279053013860615489,3098951923520110876,702585594515435776,16155368657539619726,220115416127507891,5859663936854295454,1518062747880069969,5899756340167910656,148817821405615371,1513408487024301345,12831072070758717890,1157542774074028032,5909039379602478048,12761812669372760101,13656006001496169233,9775046361371890657,10313769889351957239,17887752434223225544,4689406851717120797,11608099847942385176,148634283963060415,8935424246994178318,18308140704007839505,16229549309138418945,17404989433260273971,16228494618989355434,9286885312640065009,1014069545618240225,13040227129933041171,17415439207182048787,558447455192011789,12817270659273982224,12803753192974261009,1274819621726302481,558460926066102529,590498699333001233,423652829862887649,2025265307240762896,5769396410628813281,3166033931356149281,3537209261453873920,2169520170354999555,18082200104616451856,3463549949704218134,1294776379691246869,6845770508310413584,16145719134837933838,13050114182531263472,16072791489771736566,12682191387511093537,2602500101251296006,483820420591217561,1013794668414586626,17573480457234211099,2167285932726747404,4089639955911903372,82173306651861249,17861558837853610241,1950537223065055563,1274994281031604993,13914742625150284209,705307138385818041,14916356341809396161,17371709473358028288,10307187036749714717,1157443796218021040,2166864335200059648,11730469714954149835,1159606575332040706,2331721647696531935,2672078246668207397,1968113878016786469,12831072070763918613,6247058199006982144,4504965443825154,382825760107331605,3186247545984290,7926647681728184357,7363667050439400193,7147213433809657905,74588676505338678,12877446778317570830,16225112741943184914,1275382999562664944,16213262884299792667,21136733447849137,16234102337120759883,13777840040104105905,2157471856250139831,22]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w16,w0,w54,w2,w12,w55,w111],[w16,w77,w0,w1,w2,w12,w55,w111],[w16,w77,w0,w2,w12,w55,w111],[w16,w0,w109,w1,w2,w12,w55,w111],[w16,w146,w0,w1,w2,w12,w55,w111],[w16,w0,w1,w2,w12,w55,w111,w193],[w159,w16,w0,w1,w2,w12,w55,w111],[w16,w0,w1,w2,w95,w12,w55,w111],[w16,w0,w1,w2,w95,w12,w111],[w200,w16,w0,w1,w2,w12,w111],[w114,w16,w0,w1,w2,w12,w55,w111],[w153,w16,w0,w1,w2,w12,w55,w111],[w0,w1,w301,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w388],[w0,w1,w389,w2,w12,w55,w111],[w18,w0,w54,w1,w2,w12,w55,w111],[w159,w18,w0,w1,w2,w12,w55,w111],[w26,w18,w0,w1,w12,w55,w111],[w18,w0,w1,w2,w95,w12,w111],[w0,w210,w54,w1,w2,w12,w55,w111],[w0,w54,w1,w2,w223,w12,w55,w111],[w225,w0,w54,w1,w2,w12,w55,w111],[w221,w0,w54,w1,w2,w12,w55,w111],[w77,w0,w54,w1,w2,w55,w111],[w0,w98,w54,w1,w2,w12,w55,w111],[w0,w98,w1,w2,w12,w55,w111],[w99,w0,w54,w1,w2,w12,w55,w111],[w99,w0,w1,w2,w12,w55,w111],[w0,w229,w54,w1,w2,w12,w55,w111],[w0,w229,w1,w2,w12,w55,w111],[w0,w54,w1,w2,w12,w55,w111,w80],[w0,w1,w2,w12,w55,w111,w80],[w205,w0,w54,w1,w2,w12,w55,w111],[w205,w0,w1,w2,w12,w55,w111],[w107,w0,w54,w1,w2,w12,w55,w111],[w107,w0,w1,w2,w12,w55,w111],[w0,w54,w109,w1,w2,w12,w55,w111],[w146,w0,w54,w1,w2,w12,w55,w111],[w0,w54,w192,w1,w2,w12,w55,w111],[w0,w54,w192,w2,w12,w55,w111],[w0,w54,w1,w2,w12,w55,w111,w193],[w159,w0,w54,w1,w2,w12,w55,w111],[w291,w0,w54,w1,w2,w12,w55,w111],[w291,w0,w54,w2,w12,w55,w111],[w0,w54,w1,w56,w2,w12,w55,w111],[w275,w0,w54,w1,w2,w12,w55,w111],[w0,w54,w1,w123,w2,w12,w55,w111],[w0,w54,w1,w2,w12,w55,w111,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 3662 [215627484789650657,6980401393360170515,1337305519834071317,1390264412237695051,3537286006190948286,8422068720965461752,1950370011454709233,630512406686142481,16247599302225984396,8902506036277522801,18308009979501295544,1337305266939368196,12543505229335214203,18308927847593828575,13914846432402047749,14419531352640003089,8043921906564450497,16267313091820849920,16149051804132427968,13312944722859319664,5406413043296831415,14176134787210705804,13218540860850091192,49363105086926849,1009282481033775882,5404820606700466193,13174356805782319227,12716766458402600711,8574894725903676599,644022105366536811,7884515481336284496,13765094007369329515,2163892121658718135,12823469929502863617,1249668290713128727,121898129171442507,1246102936185039630,2689330104777067404,5404437802455558912,1038951559910807216,5434444757138323599,13865311137932297392,9529071461014287544,9236342155792486721,1225296398446629121,16266302431977130011,5439090185105116115,75927361921584113,1157641673682977505,8205421250121635776,2157472178045968691,2006601234045788487,17908776179614203326,3666383032001058589,13799899843322760895,8939646871445561663,15280134849251250432,2162145712333849776,16216901170912893723,79676866038992904,77037358168518939,13839858579971971857,1157430282069205255,7067609483261842144,12919449772003275537,16226482991092797495,13767893708374545744,2166324923576811540,17372105530079908203,8205320055643181334,2788256007939227927,12703248342189191648,6132545899631422983,4980411188541849627,16099029487366615776,3959349070000950336,1958506675561172159,1963924249531584945,3580416349081809681,12902955525466698052,2166246900702588977,229824356521620528,3755448222593848334,6774540022405538816,3747912984448333876,1963012102473048118,121697253248357970,4468201960329437227,144552802427732481,12686887244531440622,3919006191328434949,244940267449994755,4458617370195319614,12840320072335506144,2559033260036537874,4843764211709504306,38122864505847860,7382603843364729608,7718669972603633891,3765921946233910960,12691706748485005792,12961416343881649670,12912949330932953092,1009722521928537137,12696122365427581060,229125098144063793,3550017043007910670,3472753671156008987,14640205545898820,1130739623061241923,4828756062472647089,3751545851328611080,1959101160531369459,5195750010434621873,3581223932473227284,17547229285172777728,301744680587269917,4612607272605200516,16938798165942993763,16374546428583943857,2157843811409075697,17387066339666113191,3677189659647029532,5423515995641681072,18005706034456265574,1490996457439843853,8205303091094753743,584891769313606846,4472832961119617503,2890732485375364627,1234322203938255585,2157471990086402527,4319481127056367976,1246193157898809729,1711157710293295435,5438129480835779403,5409728810235665939,1380777555779944927,3110636378043593211,16947647395497316579,14710608765329073,9486865597198177457,3787268562892294144,17886061546979843908,6561229116885153821,16707078872594821815,13316501145704148208,3133165550078229367,16426733968174820215,17849934319917149051,13028715034502211613,16656835616028993780,8079417550872638642,14481243029571696567,5450676204977331703,10805460085866018010,3191698718839572555,1045717148245594591,14432678133700129247,13299656620926192518,5442682935475827636,13371714282597333774,10511203245030032564,5450676757195266987,9956416038666558090,3432788280665219786,14492003749836539067,7852637815434150305,9240025439984880236,7821112666776451711,4272519795250130856,4287886301707411944,17560318055530660554,1335545604753336861,12903150159156774945,3523137283049766324,5425554396411114274,16072930077067398092,7852672241086283633,13021210402781693112,1030066796748742131,13021491878033111867,11646767933373152452,12727934189505616411,14173286037446990356,4263260338323378086,7803472592899908784,1055754143016600762,9190277059064773484,9844018641891984571,16734051897005292140,10144986589790111905,12258221752911111880,2390060081693108392,16299542154596561595,12935387192496427315,16664955000873779,16357129690276842299,4441076152972654176,193684495219613726,3631645391586507552,244950163446049760,16301995266503017470,2455043312788317121,2652399736476671475,17459129872962589151,3611306509911378461,16079175371007943135,2531887391987347105,17343888973365223903,2500024812804643613,2157900360416635729,2356830821079851595,5814399066635051602,5859663761337938469,12817867684673951003,16308983071475021136,12889867373328933553,2788254994948732240,8871511488840356176,154552981433541205,370708090559221941,1234885711867481637,1019135689442062883,16082884492148327717,2645113480892690817,4764238523176104530,12817045588636918347,2428870754428670506,5931489207818257714,13052879837684518992,12746635161809080864,16299860205899162960,810126017639567537,12816975219903302485,12768301232512968027,3702540951460979487,14930297741319934763,4445579752550204218,11212620698305608483,4219594882277418483,2157869772329123899,7256253001963201435,2158319245399929059,1954005546596283387,116533599055962155,16081797585214829342,2585271982455914945,16177476024018347619,15997561991472571957,1329044693220290051,5713743205863513362,37637567962985649,5451449139986989473,49733784161682864,3202388189082882952,2158106256206107103,4272658529217104785,14174151572498099259,1235606837568216562,1665696031696957058,8194047949174360875,12848571050833431453,8044756528126429316,15780807367046744837,4268150998938715979,18213881490022812620,3437110779616328733,12948380659225858739,76036396627791417,4251463145718220384,3611890361584002224,13411142657880679185,5433089594804646787,7143354678309016051,3004497130529176371,3630784441089210011,3632638781149033062,3897340096465298994,17466007823901127523,16579463694294116893,16587717753895477552,10874209252858541714,2676995692793586531,2455043310727603141,17294000550249412272,8934494198767323677,1302439902776619559,2689260039174888946,2507412017142442833,5959019743050534440,12763818248158326801,16306171031073006098,12690620115607900752,5910042145234552502,2645212960165743442,13969967179788077838,2500115697571811885,14930297741319934766,4522140946215502650,4259905736809064227,16737879206540187,12931637055846490171,12908638377816462269,2532768335972277747,1597391445317215758,12869919075939358262,4261291879707063145,7149010461119978393,16581732915440467379,945179449390151315,13157660169366365078,3542981586299513630,14710611678140446,16083676783709376991,1779247436848444369,795740757012115459,2158151441027685168,4841741362964984669,2526854814535909876,3950184092839149874,9231851130708496702,1391075826539171344,7787149137524208402,11532055840653447236,4013905193975460016,16248175981905841683,12903409631879831024,9455746338392290095,17554219839244219291,1009858677794647325,3468343461331660817,15933158563596071899,1383210278963130643,1261997375026835755,4598702448559882467,1301859018908965662,12686928639683590926,2675376703989210903,13881424763617333,7138546491655086305,2170155448365093395,320031734977809]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w303,w0,w54,w1,w2,w12,w55,w111],[w232,w0,w54,w1,w2,w12,w55,w111],[w0,w54,w1,w2,w95,w55,w111],[w0,w54,w1,w2,w95,w111],[w114,w0,w54,w1,w2,w55,w111],[w0,w54,w1,w2,w12,w233,w55,w111],[w153,w0,w54,w1,w2,w12,w55,w111],[w77,w0,w1,w2,w390,w12,w55,w111],[w77,w0,w391,w1,w2,w12,w55,w111],[w105,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w185,w2,w12,w55,w111],[w0,w1,w185,w2,w12,w55,w111],[w392,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w2,w12,w55,w111,w302],[w0,w1,w2,w12,w55,w111,w302],[w393,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w394,w2,w12,w55,w111],[w0,w1,w394,w2,w12,w55,w111],[w77,w0,w109,w1,w2,w12,w55,w111],[w77,w0,w192,w1,w2,w12,w55,w111],[w77,w0,w192,w2,w12,w55,w111],[w159,w77,w0,w1,w2,w12,w55,w111],[w77,w291,w0,w2,w12,w55,w111],[w77,w0,w1,w56,w2,w12,w55,w111],[w275,w77,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w123,w2,w12,w55,w111],[w77,w0,w1,w2,w12,w55,w111,w271],[w303,w77,w0,w1,w2,w12,w55,w111],[w232,w77,w0,w1,w2,w12,w55,w111],[w77,w0,w1,w2,w12,w233,w55,w111],[w153,w77,w0,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w319,w12,w55,w111],[w321,w0,w109,w1,w2,w12,w55,w111],[w0,w98,w109,w1,w2,w12,w55,w111],[w139,w0,w109,w1,w2,w12,w55,w111],[w139,w0,w1,w2,w12,w55,w111],[w146,w0,w109,w1,w2,w12,w111],[w0,w324,w109,w1,w2,w12,w55,w111],[w0,w324,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w12,w55,w111,w219],[w0,w1,w2,w12,w55,w111,w219],[w298,w0,w109,w1,w2,w12,w55,w111],[w298,w0,w1,w2,w12,w55,w111],[w326,w0,w109,w1,w2,w12,w55,w111],[w326,w0,w1,w2,w12,w55,w111],[w0,w109,w192,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w12,w55,w111,w193],[w159,w0,w109,w1,w2,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 3634 [16077886039340855586,12837146464497349345,2657650768915340797,16960187964034519331,14916221325650551349,17600649008240396325,2729708599156827740,72815028617483602,12754484286387527153,5409225234803727860,9302714853440533217,1275392676891136364,1241604973116186907,4251463021161940579,14191525210234352,2441286445310566625,6785571009679193009,9811984053501350584,13270843537808809771,13560104536612716770,9562410704104043186,13682462369916569675,488648018201801917,801064270172212059,13645760602516966155,2157480251032636404,14442062973768555486,13969949695529579702,9714791262085952698,16275876913808328812,16275872381866097536,1089294660756435902,16336464734305105608,3110631773355292631,9358435074344923983,11033251197347175925,5700982868671721951,17848292105806258655,5758729515381533469,2159967747745745656,17428753665292885911,5700986421041372662,2160533613684769247,17428663505443217372,14924361756434177529,17717687729497559519,16136148966413680157,3311644038346440689,4446591026688382224,6004234252724155216,3121560648763302367,2526328429500060203,3410757572253930795,17762723609541159773,3034857228336338973,17655142009891053397,11165285157810023197,13969938922308762543,5828596022361584980,5886738205147733493,1347473159663531291,4363710070353271611,816471724704788483,3822243743663169539,3800391336278942464,3311608854291354470,2689547217860768064,18091543209403646770,2322452390838542930,5985604634564342713,2464070091105246706,10530473531141109019,2157885156586384137,2675314116365449913,11034504710369313717,3718068234196718047,2891967515764585394,1706885278841533409,16228642932273171323,8350015786507638709,1514018019891798395,16279124979311842071,8878773760186938432,3112826480878618624,2166995711143124529,8296254724621013879,8206515385151200689,8865204413486536475,14823436390041629041,8871651715329142898,8626623626403626199,17363483142135924684,9060599766256708731,13203286127839509944,9779750735335372925,9491401836540512891,17494100314795440762,13226085572669044524,8269144567739150707,3979906091236225294,3202748790877636369,13193043519767502711,14035235331515056497,4317842028872104050,8266176208462210807,14443834744842453360,8702990618712608370,8187670334587672330,9255638789052544812,11797302566644578846,14386814446585280300,16166534943160328110,535708316429627825,8133659454053833518,7196193061588951070,16308987668451025014,6751968040350092336,4324073728833124549,14469415933340533218,2819590082279185960,206903980193878827,2453144935550841466,6128007464698925605,12904250343377162834,13065138104245041357,5859748460450959904,816571131496639266,6134485455468635474,16501792757269221858,5887649816230514866,2400735617875661137,2472675228592180768,5931844487349426007,8309794787663172178,2482986917371258747,2689224387381307221,13484310707757536526,12937719334459302587,3543684684514045955,16400767468859765499,7365228391652553568,13218963289760020087,1216177695736346483,7364051706341688752,3919044279099252786,18303488711210152928,1979080445691560710,13219392047402154103,1663806331286128397,8147987182216463047,16684841729708724524,207015140685637504,12696498791961529131,12903378219821972276,12818259567810097967,3679778519487035827,15128518462755257207,16386103649640887862,2249041559424834336,3703680893116300093,2532820856144619058,1036710987951741243,3933496669539033441,7175985858941103715,2536125902214306110,8935950313422136081,2643731088586986791,13970794987580555483,16318544917868425763,7054631698783450976,3292808186332657267,7017002082497869351,3907263648524276494,4283897838774138723,3932740002977003417,16963252088482271718,206946505289165585,3467491410091815805,3437110734787485706,16381271973707322035,1692793667691852656,8531000777191858655,3564338667660185911,1184462165944361278,16247605446663082673,1172320265216008500,1156029866938825473,1475898516140292894,12762832876694541108,4030772190545736782,37076563166888923,2390060081692549640,3967171785062413091,13326458066199350491,1762933928087675956,13065421017585290801,16068978812126299745,1518083611727038210,2283572543230971907,3904873861158408881,1328864797241075473,2789733817794699376,2872014680721849106,8584442682297999244,17298612379803627800,9359096117393916508,2383079587657486626,72641295043006478,1597386022107339633,17357201915828573809,3311184896794374445,76673460102443329,2166268819998749051,8867923119093993695,1950377364702684694,521448900727806805,45039343513589952,12911735547091768586,3906530668021758738,3680306293142616263,5781217250109351714,2520628287951106082,1310849012153662329,12725232274459013665,1009855411984991926,13858992236737725151,3961797539438272035,10645105303480537567,8150127408856310585,126636373896010524,5849597435692171376,2193359868574885649,17830252057726027520,51517619324809517,8582613141496009439,2057050473524092955,1274829859300837114,1661267282355686940,3310333244685664369,5425617095146015393,16882670291872608698,8078362654598145201,18053242815145376423,14928441196497490221,12950858489488931495,11870383467571912356,2017866626541254427,12715263121715341063,8269144567734759536,14445151711984666503,5654488391890106226,17378811415798609708,13193021447853928887,17492123277387586418,14341691032489897084,4262420379353963266,3202836424021253744,13745240240825009964,14379000144577023859,9133554222743756274,8280000712018046455,17018121918528485511,13275253266808185567,16659428496497916803,8896781191897736627,5437008992582024631,8626054974288503519,8626465296578228495,13219691900870048783,16103312540031231413,8410326583250234642,12742855737260422987,964383812174198727,13842757965290349279,3317528946892913154,265856276784415243,737295826627472880,1432331933641268999,12734965896911193520,13691799825710710971,7365602216110514187,17822810523948023299,8194047781593927612,8868395850605228256,2162387056438812274,3310638792124035079,796706639576954786,12743910805187863263,5917767342352717680,167284145683321426,774460896885952949,6184055749028049522,9079822195363264258,382843352293441557,5773615478507640098,13218542253295075339,10091300883642732033,13052882517707655947,1359821018011841712,8239054844512608422,1012089458451951088,5846481674213347765,5814800371937333249,5917767342352388322,167284145683321426,792645758435976688,2306447603708986704,3178134354842899714,12682919669360165488,16072790377362566643,9081292045312590130,17450868507313399355,2534949210163278048,1009564644015804896,3593919892779896322,16649254147383833311,7367291093990456833,15997839230887747079,3171015382044188850,818255789083046112,8071774028093120544,589409369508163056,586276152829599803,4255346716850762672,16698498386830389472,483870908653613233,2163223219001139679,512855136092535799,9761326652690980636,8120231433830690999,411810126033024795,832052678493936750,9089072236509638667,207364271010817319,13022371785376230158,2158687529875953408,10090156957572484050,3595]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w291,w0,w109,w1,w2,w12,w55,w111],[w26,w0,w109,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w12,w55,w111,w271],[w232,w0,w109,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w95,w12,w111],[w0,w109,w1,w2,w294,w12,w55,w111],[w114,w0,w109,w1,w2,w12,w55,w111],[w153,w0,w109,w1,w2,w12,w111],[w146,w0,w1,w2,w334,w12,w55,w111],[w146,w0,w140,w1,w2,w12,w55,w111],[w0,w140,w1,w2,w12,w55,w111],[w395,w0,w1,w2,w12,w55,w111],[w146,w0,w1,w2,w12,w55,w111,w322],[w0,w1,w2,w12,w55,w111,w322],[w396,w0,w1,w2,w12,w55,w111],[w146,w0,w1,w397,w2,w12,w55,w111],[w0,w1,w397,w2,w12,w55,w111],[w146,w0,w192,w1,w2,w12,w55,w111],[w159,w146,w0,w1,w2,w12,w55,w111],[w26,w146,w0,w1,w2,w12,w55,w111],[w146,w0,w1,w2,w12,w55,w111,w271],[w232,w146,w0,w1,w2,w12,w55,w111],[w146,w0,w1,w2,w95,w12,w111],[w146,w0,w1,w2,w294,w12,w55,w111],[w114,w146,w0,w1,w2,w12,w55,w111],[w192,w1,w338,w2,w12,w55,w111],[w159,w0,w192,w1,w2,w12,w55,w111],[w159,w0,w192,w2,w12,w55,w111],[w304,w0,w1,w2,w12,w55,w111],[w323,w0,w1,w2,w12,w55,w111],[w291,w0,w192,w1,w2,w12,w55],[w0,w192,w1,w2,w12,w55,w111,w193],[w0,w192,w1,w2,w12,w55,w193],[w0,w192,w2,w12,w55,w111,w193],[w0,w192,w1,w2,w95,w12,w111],[w200,w0,w192,w1,w2,w12,w111],[w159,w0,w1,w2,w12,w55,w193],[w291,w0,w2,w12,w55,w111,w193],[w0,w1,w11,w2,w12,w55,w111,w193],[w26,w0,w1,w2,w12,w55,w111,w193],[w0,w1,w56,w2,w12,w55,w111,w193],[w275,w0,w1,w2,w12,w55,w111,w193],[w0,w1,w123,w2,w12,w55,w111,w193],[w232,w0,w1,w2,w12,w55,w111,w193],[w0,w1,w398,w2,w12,w55,w111,w193],[w399,w0,w1,w2,w12,w55,w111,w193],[w0,w1,w2,w95,w12,w55,w111,w193],[w0,w1,w2,w95,w12,w111,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 3135 [51512951643158272,9452479130207010311,8070787940818989280,8603629550611136542,4253368857876738784,13093965720804507872,2034010136225324049,12727174471123847287,14415490319570895024,16220855358817623937,153258157761114240,14447578423948195868,367977650425106049,13842757966048047552,1309973965822709250,12961377367279132795,12685007235110188807,198633397181874352,3665826608153753374,4251446984563164940,3310392407799706335,17301703944436383971,13142550313436996621,4268851423008917427,3216345988136607968,16874049010559744650,12883261606384053744,17555287133240184739,9424394250992320813,1353380808722356779,2462891538135329818,16105781744688619322,15825905120199626529,17560312063530753836,17503425263433442093,16107787465854067501,12882612160452075586,508345049858452979,8854282729534004059,16085562897907976736,2512760122699023906,16072790377363090950,1948701875724354370,8512002424833095468,2018658752670345043,12687816561989312523,3173720874789067520,1359806784481397563,17560207531112788924,13024936811242943021,809241048440111283,794897431823270623,49614560003382286,12685990031556554224,16072007923722465280,13092056673043546434,13226803244673141669,14681836459791420160,17505685428588232885,11532189422386699275,3615826532375447759,3665649429741767424,13969898583657148418,49733866633284549,795780376204086208,1260357465844814256,5404820606700466656,15543922814120079483,8624401497164396470,13133305386600214651,16069037743103703943,13020161714700990274,5425671551342983053,8193100730923754207,5425654799865804571,556107144763848015,746195318679948151,12450284203251075851,13349478315509433055,16479035092121203124,13289079278436147073,7803555573877212868,6482703923955911560,602157624501955659,12718529398834137112,589043760751365565,3310211062424078024,13279949270026597060,4768736676224228228,16734052245389929608,16099467634056375798,13603188011776380482,2164045057881288179,16143997474378220977,1008897435098950425,7364297993573238895,217296514777473079,15784470940771242654,12715107464312998690,16191765231295276413,535940470536892850,12777520812189053104,63252752354323952,153321421033402379,2666329991631152418,15780984407467970597,12683582266918445131,2473004901691883696,2386909279440347227,2472847969221746690,166633963635346177,16148590298572071504,5918100593154543906,2453142758087610546,5767791718679335456,15814151636998160978,6773978989968427776,845319955416219682,7183769308860824331,12713902571950224310,3317943122749292981,12719256548028383415,13524516049344216579,16153006345447083520,145730234035364661,125552905824920382,12732448016741303054,4280173633347783456,16171302241841700939,12718974636269482928,16172672875608358403,12745217143828513712,807602220086001847,13164268161705904896,382818386337520390,5425671166902356747,1203678118270730416,13237051374878307351,13220230625194899137,12685244913007198439,9531780723648868625,9779582512314457211,9801996661061221229,7472562614734391419,8142708102040661494,6559261962905247760,16144122498190327835,13321659839640055284,13186780991083326967,9358615295784235013,6561189759639290060,1950369802676465888,13496733601716745184,554471324976942576,1880861989771705118,9340874842852878378,6267350605787483299,18213017252587686444,3311181753293243437,12153748702463435285,16072974106613570319,18031230557932804434,18054297228982095281,16126449793100736598,3313175682951448257,6137828948249819973,14428278158054359992,7926917160661545916,4280173427211837515,13842757966853710559,3310228682886036230,16176994999000752226,12931559342669702992,8120471400901689776,12682331026987090871,12947867680556523744,17594987296222831203,1004496596034331359,17561718436248894260,16072004626528891437,796583027440401234,16154658260822768384,7364262851238738872,7149711545934733363,2173514794091425974,5826252870846390752,153128044341502128,7070093340846457454,2184281966258544678,16150565931121487904,1656764282687905826,12768573742921195010,6918481973881215845,15232650082910561,2535732386553931286,13524313744878219779,11664094555517628937,16150475268215223915,5971556748493193312,12805387844192710669,6561183966373682690,845460674615425248,12734371855752760251,9380417737647185419,25620811422392288,7148303454905032923,7364473926310560630,2315044078464196663,5694535656123213088,16163452188206428198,7070103098590502946,2450005339389681702,14208283989231674912,17509274202327617010,2266008118999688717,2195856043762835318,5754225947166245090,8247410793123216829,12714471195351740423,3410033062810874806,2694598082888673138,17153453618471262688,2317067246245142018,3148596867197022995,13527005348550095035,1017868706168333097,13344316535956574256,3311049594117513987,3727172551605170389,17441938255329673695,433199897662121261,9214424443166219782,193684495219875888,3631645391401913120,3810099023803590112,16568196927745898083,3337820787357626913,2675713576892062498,12818664070518559314,8031982430684937079,1019311099294199332,720015074111054421,6476217380455187890,442850460994297886,2453901054761566846,445283525791232480,16150999120490139120,95103453016154148,2368929859144520222,12829439574647112740,6125740377717749622,16299411149304369680,231567160675279809,2378237057601510914,2314892187279822369,50399422618207490,138237954934898864,4467765308353293815,3310341302377120514,4662404534276579398,7710361574233388256,75257181576945776,16941979632899462430,1206085138313060017,291403991357940447,2368928728765958958,17798765719410708000,16149947709281826349,4756502703652396836,153123164721963074,7124448329053797127,16187676423204048393,16144877036188524320,16150436166789435825,360901524087382055,2161976319590662667,2369017010742801131,3315213542178694112,2462910599422664741,50069925585662549,12961934917651202224,1009376651431185952,16307557410599013154,2170930871438873105,2466859194795472165,17814956591528653083,12397014919867968541,12732638248004755515,5774177741235957232,4778923160305084933,3310749710372962946,3310720900221117638,16302008277605949654,13811468094004929477,16080880596240490302,2539518173350079425,2387873377237808051,16287037102901371150,1216554740108157570,926386]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w200,w0,w1,w2,w12,w111,w193],[w0,w1,w2,w216,w12,w55,w111],[w0,w1,w2,w12,w240,w55,w111],[w159,w0,w1,w2,w400,w12,w55,w111],[w159,w0,w1,w401,w2,w12,w55,w111],[w0,w1,w2,w206,w12,w55,w111],[w0,w1,w2,w12,w299,w55,w111],[w159,w0,w1,w11,w2,w12,w55,w111],[w159,w26,w0,w1,w2,w12,w55,w111],[w159,w0,w1,w56,w2,w12,w55,w111],[w159,w275,w0,w1,w2,w12,w55,w111],[w159,w0,w1,w123,w2,w12,w55,w111],[w159,w232,w0,w1,w2,w12,w55,w111],[w159,w0,w1,w2,w95,w12,w55,w111],[w159,w0,w1,w2,w95,w12,w111],[w159,w200,w0,w1,w2,w12,w111],[w291,w344,w1,w2,w12,w55,w111],[w291,w0,w1,w2,w345,w55,w111],[w291,w0,w194,w1,w2,w55,w111],[w0,w194,w1,w2,w12,w55,w111],[w0,w194,w1,w2,w55,w111],[w291,w0,w1,w2,w12,w346,w111],[w291,w0,w195,w1,w2,w12,w111],[w0,w195,w1,w2,w12,w55,w111],[w0,w195,w1,w2,w12,w111],[w291,w0,w1,w2,w95,w12,w111],[w200,w291,w0,w1,w2,w12,w111],[w0,w1,w2,w58,w12,w55,w111],[w339,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w402],[w340,w0,w1,w2,w12,w55,w111],[w232,w0,w1,w11,w12,w55,w111],[w114,w0,w1,w11,w2,w55,w111],[w0,w1,w403,w2,w12,w55,w111],[w0,w404,w1,w2,w12,w55,w111],[w0,w1,w2,w405,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w406],[w0,w1,w2,w407,w12,w55,w111],[w26,w0,w1,w123,w12,w55,w111],[w153,w26,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w196,w12,w55,w111],[w197,w0,w1,w2,w12,w55,w111],[w213,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w408],[w409,w0,w1,w2,w12,w55,w111],[w232,w0,w1,w56,w12,w55,w111],[w0,w1,w56,w2,w95,w12,w111],[w153,w0,w1,w56,w2,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 3605 [12834703714737458000,5765258436870799392,5917767342352717579,13048365526410396242,16070856815179923793,6043866038387674962,2472847969221681153,12831348104595104337,16130543537129136417,3323692869594791777,5633352981944655835,17343559106989924640,144878446544315949,18186343582445732066,2356795982162827053,1968272210849303503,50947019393578261,2157339631577419957,512848186490431436,3310180933320798219,819093328985653286,16071959535020630751,154535603918081378,2382969360949072464,2454780518140609792,2676578679297018624,16171101811198003982,2688843256716880672,16943110589461302046,2451398561850518306,2315044066147828292,339655497292456160,175079643899102384,1304669656012947998,16083447443980624306,2499746360165187889,16071952391631057375,2171051822017291090,3311801758903218355,16285827695944794679,2365812512476123742,5859663650416840927,815163970791216411,2643695595464687797,6560349728486206962,6125089763421773579,12682506005689336320,13048396165827387408,147211787252576544,2440991838881075285,5837278707661582368,163292732719226896,2368928728765956638,144338321489473026,1517152452383474222,1950369874031490081,154321061714927840,12829439578943729136,5778125674936232758,3603841921608196869,3318784720826925568,801080005947682827,801081374497704112,50399422618207488,17315174045702881456,16154450209030554397,12754391919641026617,12817262179162960158,2306038585501807680,12745304621926010882,482412974756987398,1291133908126924976,4764259066002407659,144690254134239268,16175223556922278414,16149946609755798960,3310180919081689124,172865081134095238,15781211231669322270,9740707651458565296,2164387398266433760,4468149182829486594,2666431009092868866,2681662655462474766,2450662082848510987,2674611178209206027,5413955721574265013,17343565309639605051,3940767322685326637,6125493659541375755,1302915047465426976,9287040434765443554,13483197715675214050,14259025951373468178,13313639349488950819,16346973675740591027,14352395023074790902,166832200201844450,1309986418865806160,154567236108222485,2440963095617929397,2453142736528605707,16068884311340896800,16069494389428500529,1010304813979666512,16211579733698161595,17501088405314002737,7148303454914537261,17789279440209838966,2441227103769452614,17501118940124938283,8133509920472495917,3737428547768410142,16155502883702323046,12817481131993456694,12541874062936274683,1009513161545581279,3675216580061914675,5111655809224303478,1376801187631409888,2319972883385492915,3403509889320285035,226060259528031011,99466225836581555,220117292413565230,229930035178387035,12683189553011797235,6774363832121827843,16069703307926387513,7727617735961830786,13505002454306207599,535764957848976235,18136176000806383547,277880462870821748,9430256660904128563,3665656003409686584,859639215503028232,11385293401058566235,108894746331000307,3692390836374892302,7927309937714149222,8277541202352276591,25629652277730830,17518440162608668891,7148303455015151661,3991934873472205686,16153006394927674080,10645299919385374738,13487727207051737977,10232756721011438576,17328043489296965691,4252521807956939565,13474918500805915360,13478067227177091807,3712926180852546159,9726574939582246843,16085501130407357936,7723121968190522242,18280351903548043371,3602935974608437460,3462743312233986835,13271536601436000272,1396964170040817968,2535605952400724011,11041454311405761211,226059807133703099,18166943909181850416,1018658917385575923,16168028423953273055,9430324329010170261,1720427902402235916,1864525441674633307,16649250932083777579,7149429462016343553,1994540828406449014,1953156079167738289,1232597730964740881,872309649271950363,504530569242153184,1157443796218023351,1153222635441493472,16145687307348869646,1360116890748432818,8940173567391174702,12687116354802753792,1950369873909586705,16144308524063326220,5421789641792556560,72140083950537472,16072801785333505537,12961449565859220866,1947156051972678929,16150999075406086832,98519197857878035,12755880799863963998,1012659968070589957,626314815476761311,12745459821690510126,78356813157833489,16147144039443358174,661463859191615503,79676912731625184,16145798365262315822,13691415663615239709,28365529056830284,14893430219424697091,973585707769843380,1663826066691710734,6571052796440424887,4937969685389054740,2167372809158989441,5059626250066477876,4630053649010213184,4630371395572875336,7234017077093615214,3580860551613072436,4833228891585516587,3560117805379568689,1453276471444464412,4630618789413666868,1779274118552635456,7472677066736808974,7220470071690151475,1945866276852491364,12805338001550881203,9345835930173582129,223826524566040592,3311231164261436176,229859546682831897,72128237995561998,4846227105175842832,4827915975752286225,5787778644014138944,5765260995095175435,2428865327755513867,76661392328168747,12827747121810318402,16158919862849262166,4612057653911228450,168076028938562337,815186719927178532,7926653245118752000,4913708853149850369,17355621761530847281,1224944138735069485,13033476558770155744,1446135079143152433,4626323177866273348,1959540902915146338,12684020783232785155,10583230439243188657,153263160055509043,3459680488078246208,16151067153634714628,2162292974678032817,5916360882025336321,6776007258579602259,12817282189213565702,16150999597914971910,872304263049212338,13957061728198046128,1945568350519630704,1009019307731939452,8319505171045289143,16202668172175198171,13105527898846003568,10051391235983748605,17870333565812699616,12889358223592675629,3315126177896378801,12685516222225309643,16108270940548103349,17296281841071601298,2002724146860161325,872291784720494795,1945568350788432307,16144308992430878844,5404531533692140720,5467420494078005727,5419569712487661692,38612616561754880,10583186174320509820,6562608060155763465,3808694276248777140,3521833887528653824,1274521315549857200,4913902395942699291,882566004969315121,3466419172307835697,292174532666995779,3760752185885917248,16169052148475702776,1963012102472871984,121697253248357970,144834278983983147,16150999141963203582,12817344665382559763,13343586119507116721,906031880362203616,50015348100991870,7367291065270999870,143555802996014595,1275891279624770271,7363860976810983707,3919114681084796977,1950546685312645856,194536316133814785,1446923974040820481,1959350698442988673,9884824321496657923,11838327468150689840,3459661935500140019,4828162335199937283,2319539822914703379,4629722615496323104,4612709946687021104,16180147074435515235,11385295230446395450,11037750804016947995,11386056643039654112,327171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w275,w0,w1,w2,w95,w12,w111],[w114,w275,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w122,w12,w55,w111],[w198,w0,w1,w2,w12,w55,w111],[w305,w0,w1,w2,w12,w55,w111],[w0,w1,w123,w12,w55,w111,w271],[w0,w1,w123,w2,w95,w12,w111],[w0,w410,w1,w2,w12,w55,w111],[w411,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w95,w12,w55,w111,w271],[w0,w1,w2,w95,w12,w111,w271],[w200,w0,w1,w2,w12,w111,w271],[w0,w1,w2,w412,w12,w55,w111],[w0,w1,w2,w12,w413,w55,w111],[w0,w1,w247,w2,w12,w55,w111],[w0,w248,w1,w2,w12,w55,w111],[w0,w1,w2,w414,w12,w55,w111],[w303,w0,w1,w2,w95,w12,w111],[w0,w1,w354,w2,w12,w55,w111],[w0,w366,w1,w2,w12,w55,w111],[w0,w1,w230,w2,w12,w55,w111],[w0,w1,w230,w2,w55,w111],[w0,w1,w231,w2,w12,w55,w111],[w0,w1,w231,w2,w12,w111],[w232,w0,w1,w2,w95,w12,w111],[w200,w232,w0,w1,w2,w12,w111],[w227,w1,w2,w95,w12,w55,w111],[w0,w98,w1,w2,w95,w12,w55,w111],[w0,w1,w2,w12,w307,w55,w111],[w308,w0,w1,w2,w12,w55,w111],[w105,w0,w1,w2,w95,w12,w55,w111],[w0,w1,w2,w235,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w89],[w211,w0,w1,w2,w12,w55,w111],[w117,w0,w1,w2,w12,w55,w111],[w114,w0,w1,w2,w95,w55,w111],[w0,w1,w2,w95,w12,w233,w111],[w153,w0,w1,w2,w95,w12,w111],[w227,w1,w2,w95,w12,w111],[w0,w98,w1,w2,w95,w12,w111],[w0,w1,w2,w95,w12,w307,w111],[w308,w0,w1,w2,w95,w12,w111],[w105,w0,w1,w2,w95,w12,w111],[w0,w1,w208,w2,w95,w12,w111],[w0,w1,w2,w95,w12,w309,w111],[w254,w0,w1,w2,w95,w12,w111],[w237,w0,w1,w2,w95,w12,w111],[w0,w1,w2,w235,w95,w12,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 4417 [1223590531694268699,9223725050955399182,5647097139303467,1950536930538096577,1244261990272146177,53228530444812571,5175162750739415265,16174447118673445140,1011062531646554432,16802350853001584129,2011713823574069328,74594215425651169,1157437542494110846,2162036648091586784,3310169778350579457,12714144549639872745,1952058766279160001,13199894063842268955,1993395922774524097,2161080073152684044,988259177916217293,13841444025021815664,13898121659553886256,8156440668942310919,12857792016276768731,251075722946805805,12806860415362588723,5404344504107794865,1886437327576486367,3310154267496578123,13482575634104627830,12901716722573164976,8942741537070382001,13164268053407988656,16108306991980785670,17296009154263298066,9646763388307207725,3315546766677549791,12996002114562011931,14877712150814513,14669719619507220,3580381156119422484,36507171602236187,3463549801882229531,2452210560621531615,3312455104329695456,1963013359582511162,16151426834060300725,16151705063479247294,16152687967223017615,13813403938295845307,3610534166858478369,4835629136323742095,3311042940946678548,5188446044759651082,153178758727988100,1387962194154684960,76625162693513259,2315135257982550083,2162681372752338960,1302103426975423233,10232668748832248800,3703703840093310465,12817344723369877472,16154658260820951729,16154805700034392445,217859447821905935,144925879076789182,3098957786409603088,1017241462566952432,1226477591270206961,1226190769115655904,238129208451522576,16213487524432117776,2369176074650198273,1157472443895505152,17391263456444997377,16226471794170011165,1162216801694712577,1369939682816757776,1591477120731721758,13050198076092915728,1648340987450482769,1612638322840765872,16145422668090316000,12689742628902673938,72618349638520834,17150007539134763009,3581452770225143297,121697250027025765,3919114681084928043,12686991856769216736,8194047768164240896,12803759145800375067,16100851813469041078,11893427929284196944,30245230214867824,8072662141701840859,12682535772415386224,8968556996285050358,2368930886183514592,2864297759123824688,12804027426639053344,12803745951392665777,16078328317774049718,11893427929284196944,7716552787996928800,3312029331919122433,2308031801327315850,16089954555069858062,21129512397972705,17896745276343722059,12889339527600052781,12803770793750240017,1971205621824105249,2380182090444575810,2468613276088402459,1009405000748909163,2513078977998094356,162657812816601312,2595234479308104256,1950334693834743846,17447079294187612962,595047180379658797,1274829929388769602,13264299486279840176,1225016147303285793,154325123651355776,72624959285100578,1657995639881064481,10020527980458129175,628142257399204017,1360240042459569168,13186662886205665310,12262736292787330573,8205763227663692257,10583193054773444827,12745425736790904848,3310159619786743304,13912096174467252698,1779204547856634289,626503653436100747,1432297636497497104,8871555674359398430,12817459141643510495,16151230405024558583,12683464421766340112,6773696474262253575,79707927236239163,7017365899691876401,12745470486409961755,1225044080457769320,1591615777570754064,7019389842397138353,2450996152155430673,16085478179466207456,1585291648949945010,1827900010610679846,12889021818260873019,13915065132907495780,12793337428913467665,14537911796671126536,7723094011507837105,8443668815868264720,76570483135753712,111233124745273147,12689737590819708977,10642485170634042882,13840371492497439513,16202594714323471881,3318645908840223665,16145651211050701535,13915170676572139727,1779214052330511377,14537911796151029899,12334778878883989681,4696675084178227472,4264356286149570032,3317942221352907487,1130932372388053249,1228535877312098785,3312425082726429407,6990346243471380683,1169579041713302289,12754846014415838739,220131098701470099,13699370879807062288,1157716681009664358,9880336900509668870,15793547612563833609,12780653904887394528,15721486719806807557,16153027441255641312,1274829916544884497,7354853610249786080,10232580780649340945,9636093620970526129,10572300229875708203,3313032032550992651,2159752196219241707,9549024488734606542,1478465666386570746,1446926603922969732,813947641421411476,6560482465322582201,10973505654698494228,14603098929382405180,11727631328279994018,12250090346669461278,5188745784097278700,12144704658043733128,12153115880754686090,9746325650817124972,13266329568177506427,8379076540244902210,9546352012932921240,10211787667709118683,1441966153803528260,6595602226576888836,10706327660148294676,4652570825800255556,12792504722910102162,4630483830543253829,4701829206568635160,4807737755071236161,5409682921987654288,16736651931866443999,9549963404036834369,9967274685569598536,4937234398586319801,4880077443422505288,3218386053083369755,12288636870445395082,13901081198251714540,5225435864381726380,12140484724432707064,8680840568050788490,801837041766337260,2306599589273147104,3310386527720384099,49768157793157132,2453142736541188942,5767791718679466528,5958855296005611298,16078000227756612433,1176411710967521,2674062796245699339,49542911683834405,4612056287566365198,168076028938586913,5909285801503495460,5919172475257795083,5887712222088704434,95015412817017746,13043872638429766958,13042465364211008032,2361279006804092160,1454082902703727071,3467930065567419136,6127463963440450304,2163329938462999040,14041957615129340699,3133948657557151234,4914058316122628320,6773697372027740210,16156347211609814083,13355718629834165079,5899816120278341891,815350935034268418,12827010450366550539,49586922767210835,815350601050950482,17559577956790165248,4818582475340589597,5815605005598591746,792827256770203141,13042462530803936752,2355417927110393936,10642572318473237003,1203027513868660921,226059660114931635,7354129648879010608,3310343375664394291,6944727165776703564,831254842687098928,216896849192298795,6642229678686908771,1018710720328196112,4251646605261934635,185493113492713506,1805946280960666496,4332531150505243136,2493061510517104674,11544729126397025824,11033570540047145167,2346551366610198562,1164507060785813216,2283743022814310907,16112496018031971883,14042084105860618434,1365117540735252617,16107603195751215793,1851790663863507906,11212622259425753112,11647049553369739953,3176720583541047714,3214494746779888172,14033409556500613676,9341006784248211618,949682057917947811,11681543532889431852,15195013806539944882,10511169516920770178,10152852934652774537,13279476972564023867,16114955749199473795,6714290568668349650,4994737919472504312,1046033479294796264,4296354983358770050,9548426017421936926,9531571603703455518,4858901566731111454,10990058839017079617,13264372025499600020,3758575192385356946,9811980749009684516,9517351956633629740,1466915948681047539,14092399384335659396,4749121159074169320,5225451315277830276,17906063596732997512,5276876881952804637,10681298382825801838,16729212465501682052,16114866422788518816,16126454778732662722,3725218775192284738,12448180334748158477,12448189900552842442,14703496448117034152,18171455522557897866,5700990641613172968,13507104163266088072,4289013299582503075,4308963772613971656,1954581690647892703,3580379481469877041,3312416498011276059,223826495779576764,3525524608712045360,17556238817873223440,4841373104976731933,17451502059239191569,1445143052940279085,220116747569677064,2166291017735222302,16232132029407567380,12745644006772392626,12618507281412199571,17371531782527181124,4704032435396488749,9553282773898117441,1446803457654199105,90794661936599369,194272370472595890,352089131089846067,217088680718832691,12905910372932977154,14042084086407868465,13989155986223548,3768371454249566225,301883292330767107,244109188908048436,4675105513594335457,8940000488775500056,4747147917722199057,4737010639789180033,5544457920183812321,4883922895805296916,9516459518045798721,2620582546623472801,18100426499105098282,3006884180459172642,14355439399675491,11747607601345650483,2450862468056955545,435170213944689408,415139527454694918,7160776360851464243,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w1,w2,w95,w12,w111,w89],[w211,w0,w1,w2,w95,w12,w111],[w117,w0,w1,w2,w95,w12,w111],[w114,w0,w1,w2,w95,w111],[w1,w2,w294,w12,w415,w55,w111],[w0,w1,w2,w12,w416,w55,w111],[w417,w0,w1,w2,w12,w55,w111],[w114,w0,w1,w2,w294,w55,w111],[w330,w0,w1,w2,w12,w55,w111],[w310,w114,w1,w2,w12,w55,w111],[w0,w1,w418,w2,w12,w55,w111],[w0,w378,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w311,w55,w111],[w1,w2,w12,w233,w55,w419,w111],[w0,w1,w2,w12,w55,w373,w111],[w374,w0,w1,w2,w12,w55,w111],[w312,w0,w1,w2,w12,w55,w111],[w153,w0,w1,w2,w12,w233,w111],[w331,w153,w1,w2,w12,w55,w111],[w0,w1,w420,w2,w12,w55,w111],[w0,w421,w1,w2,w12,w55,w111],[w0,w1,w2,w332,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 648) (nx := stop_x_7) (decHints stop_P 1748 [2892509583643918818,2477012715484357698,5742672421017296425,16080247896361895048,16347830400835669745,3765934952166867528,12550954044006474724,2356717609565824020,2964539686128882313,2606213377869884914,1306486663917159858,2466725903041702395,14041980178611638809,2576790360257061526,13813933764949191058,16080730949090671167,4148845647684542449,10561516828475169066,12768585182422313106,16009719638579683599,3463285915788374832,14065885313377698340,226077986748773125,2319991742201021570,229736574183404443,2320273000587560008,3459609214706532354,3702876996798525920,1093796515351093983,2446262954458472226,3110618842012001059,12876392701780238514,2511933203968371488,2161586199610327519,15194928793923744631,2548524961831789116,18315562633696060210,2383009355183170784,2417873013474144224,8088429827454951958,8246779350007705630,4354983525929654043,8246689513481495152,2368936286829874690,8225226662377619488,8080023017954026097,1019784008629940959,3315126591404319712,135690802494968338,2306372974878257694,13979276735464349726,12961930059232436739,144693540319178756,5971806229251498590,6557854612157965650,148335135800959712,16166534941870068990,16145651130286792736,15997394534017277482,2332829646714841490,3608831517975010784,134863976198894303,7084921035976233562,2477931222153781843,1252305309755553061,13065138396907888422,7013624309761856864,7085586278723524181,1958628116874220130,3991793556558799539,13229670747471029810,12926305245867423593,1019897749387306557,7453232397365108838,7346179387647464289,443065829280121744,16589400180679676646,1956166497444718995,2525218333878477491,12734371814925808227,1591466176162181737,434938444944639494,3905571273238930361,7053309615113713251,17500771793494042942,5931919738848819553,13045615660631198544,1525325110824710481,50959409199710389,3905577590256239408,5767703795929403573,16147093604184121349,6126596438669790041,2315378064864846416,49551750715552480,12686921488030567230,6968567305638972928,6293504493286897376,6615518522976701264,1968272048955372811,3184963085251861,13186552315606927031,6043883686411447808,4336386662986723329,815528608655084288,16151315687226540299,13048358702426509909,795817725745901057,5899756740017172817,5815566589069950987,16071954336192334672,13042436962127666512,12712372021117367552,49733112912462644,16072043062230910288,12745280406911190210,13048382890529786624,6968535420669090576,1009410146005245955,10437664072642571,6220350909639053906,13045608755125859595,3703718309653590016,6919233293481869323,792734886798792160,15997351154334826678,4469019028368346626,2162403118311367970,5958305051068850187,5899872939320279634,7782784957214238098,16145651130286792736,431787299529988393,3315405905740680706,844311934439283457,267851182526825134,16185706110451179739,12731641541804698385,12105280951275011,12869382435456622770,16157523487962086923,18303670920192176175,12688575420319152903,155816328302697221,16069574783163040254,16166618650311001410,16357050413096]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 358 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w2,w10,w12,w55,w111],[w70,w1,w2,w12,w55,w111],[w188,w1,w2,w12,w55,w111],[w1,w2,w12,w55,w111,w141],[w0,w15,w1,w2,w12,w55,w111],[w0,w1,w2,w19,w12,w55,w111],[w16,w0,w1,w2,w12,w55,w111],[w18,w0,w1,w2,w12,w55,w111],[w0,w54,w1,w2,w12,w55,w111],[w77,w0,w1,w2,w12,w55,w111],[w0,w109,w1,w2,w12,w55,w111],[w146,w0,w1,w2,w12,w55,w111],[w0,w192,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w193],[w159,w0,w1,w2,w12,w55,w111],[w291,w0,w1,w2,w12,w55,w111],[w0,w1,w11,w2,w12,w55,w111],[w26,w0,w1,w2,w12,w55,w111],[w0,w1,w56,w2,w12,w55,w111],[w275,w0,w1,w2,w12,w55,w111],[w0,w1,w123,w2,w12,w55,w111],[w0,w1,w2,w12,w55,w111,w271],[w303,w0,w1,w2,w12,w55,w111],[w232,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w95,w12,w55,w111],[w0,w1,w2,w95,w12,w111],[w200,w0,w1,w2,w12,w111],[w0,w1,w2,w294,w12,w55,w111],[w114,w0,w1,w2,w12,w55,w111],[w0,w1,w2,w12,w233,w55,w111],[w153,w0,w1,w2,w12,w55,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 3124 [890405458644011788,1106578795892779837,13898864981138309367,14462665549256241840,12877404179574868144,12740613963836145605,6614997259586162629,13699716493031317339,12877398481607270898,16338995344416551605,12877395182374340017,1124945809700275634,17599886319246500533,17429692792765095908,14285309156106394544,12030208299702071993,13170133645588909915,13818652035147744965,14245645064835413426,14540372528645649862,13093582800469849079,14132159227627107781,6582861833542218423,6871539190475824220,2245925065978131889,11250824980179829429,17734941321929166748,17739488665955687218,9439480728388853618,17997991292828396331,14249329614489885765,7347974620038415807,13492550991827286575,14246500597714633714,17705265589897982655,12686124874425129737,12736938133288235442,13956826887618255618,17996862450523226544,17996520566379256640,868069827561659170,867047599577444544,1869007072790250928,1048181995581931712,13837251783708504256,6774261563114077959,14042279728199546616,3103414556398001169,13898542850325026225,11245991575758090697,16767336698923289372,18280421361135956161,18282008334484721537,1017267164684577572,1637253675529243531,10021266919567331691,13308519027943100299,17920340747432874742,17396032549332873200,1346975514245902599,12757725274273329499,15920553517019502776,2175110368365951153,14168161197804710795,10020943584039083025,14537931964516253921,10022964043395669009,17373584737346572171,12700006347735126002,12793352249453552118,13935529774646651672,8965293357998893559,18184141231264019327,65498675136279984,11471424900414049292,866872950462090247,13668909337098124528,13956668555527915969,12682349534070446896,13835271068742059969,12913877915144349872,13838541149434808269,558692695959089200,3675918061615839262,13092213386750636768,3110707493306880994,16203683839663583839,14474814992577067190,7811487640231342768,16000723093867424859,17361622845762756831,17356660818052177783,18041357406618717684,17689926217701744452,1006537884128014093,14919860003278659471,7812768926541934815,10948534230329585887,13042951233956134815,14339988065913534178,3124106346178289142,13331181618303216475,9163431748652547512,6623770221578400437,135068200747139551,3097825709518757374,3120218472231080415,1021017435537420222,15804537571859348271,17072166466175205163,18281430145623031771,18360833809431014343,3137592423203307354,3236964560024481662,3196248601535404843,6641838973190351963,13771826431591722075,3672037633605088709,2440683250282880044,16072358107193145521,16080995458396713761,17711917759637353505,18023933002374688682,2440900549321667101,8002324541056808910,13899715685754285100,16069720877010245109,12622512767289389361,4836294003663418828,6585140021558370172,2158006188475440219,3593692579404459139,12877693376802506169,15819917465058390245,12879381995411242123,17711586271393870525,3593849402962959573,2602517286843448767,14343783859146742636,17705556369568282054,6587741571668269891,287588011007722543,17712020501258362843,12916850789754756053,4746737710911917053,8943013913871889861,6655013497366495935,6583362052059385804,12978799887657229148,6557999037024025596,7746468095554468715,12912208119337148639,18135997215003108603,99325187446255864,12685530059628673615,3116456715558619912,12707763620063163056,12683840790997483269,9165874145473267382,3755421612080347130,5738980926955803103,16085553861113110283,16155259952417473617,1005108706719959842,3598625648692825078,2455289394365861362,6567007123218048559,15826209563400151730,795733186506271903,8008736198465019867,644121261282753968,5899597992727957983,7778316406028808378,10050891711755895439,16305547098560787343,3108239256392703475,17463596781048373771,8063147517414147101,11885758471128361760,10059898909046471503,12843999995520022706,6560590110393510690,6980305584821155250,1005038337975782191,11597018518183349222,2487096066733116914,2661714440388290351,16089938896502520607,13040822583706038577,13772759661714278130,2516383813782457339,5695688553491461519,18136752211236695596,1007598713400141597,17730091808675539718,2157237452971638976,3652466762405770208,12614511462173667807,17319443138727763725,17340861847407920925,844068373512904693,17775714386274422715,1007598226975688205,12925255081963225094,1004420824209690107,16125135937103519695,647884336383656497,16085553861112163663,12889358221997771633,18161991569522105105,1948962449987087131,12804491420403609643,3106220339730952194,16653732903308561408,1237095724851724480,13800469551856516139,54091071842594826,8205277872806801499,194412382350478351,2157470564427018539,17522116447663470616,1563046123837335581,2158221558852377483,3110602515657830712,17535633434973747377,10022340816488454173,10019965742049926643,3106405182421930673,1347079594806350273,17487779380535069459,17965385808389048522,1381245070007276475,3136951966758728467,10961189958252047233,6564888185278935475,409874897353571340,1959278799767669787,13956826772285362011,872452536744146377,2157446880652168192,867146473396027576,6629400429831862399,411428509775633904,13308186321790087948,346496521986903048,13874189332053164803,3873110108658404864,12803735872462521136,18184280870045790904,558599287924789936,8935899409044036443,13874191600592144560,10023758343742099895,626486062215639472,1155368715786240432,6553054052202840459,1156791080899575900,8936752103167668240,1159043635003044064,12734802861749044687,12736938133288235442,10311849084464421634,1959278799682924745,12717069134804549051,10307626841486870011,7740281210695184588,558454932977740272,3512820955043590543,12685521473980510251,3512961138595748613,558692696080899888,10511270345003421579,1302153833492234248,11244952468224838416,626734893309626546,13308895547061113520,17370667295051897602,153153105007075178,2157377159685545456,12712809295307083945,16120949295237073672,16068879760732720273,17501035468293873297,10019389526797299798,1971186603653182128,729009953702619916,54254413932835008,13846912930244899340,13310582745411377920,872304262941618353,872400844314689968,54526014822030080,8969747867900491440,14042276552173976576,10157910800982903552,10021269896077409280,12694287851038243931,2159679088621385912,12878238345170825306,706900343479413506,17919922997657383051,13915010740035488285,1006757589399678993,626503653436100662,1225132053638454288,23395376993270256,9358198932796015295,626247364399271953,17560204410297561227,220706763786201629,3527928584823581486,12878143747878562603,9811984577879471541,3135270661599734619,7346975941515291483,16105575890365917995,2159733435766668705,9272677552486473722,9640063982714925752,16084874041858415708,13262125326764588897,10341892419156389512,9634809543713218443,12817105665474112299,12878125726559564722,3135546270473202565,9705784118699220795,4479775992224627548,17717926958125165517,17748658624064793506,16117008649743715853,16335965281378433969,16098382270695808497,2161360446196415345,9880319113451134971,14031705570541343199,2158000335457481397,6637727381811486524,6569444929399642923,3124472693716179804,6569446028911258460,12876549032837339947,12876554063762862773,18406066933094654965,5257198158750645353,14397863002740948047,13487069351743462903,6567004732291873712,2715686153952346591,1133499916479423019,483767535623467522,2157923639536520688,16080984466295484556,54045534489413425,2729234290515689611,12707752637018324623,3115131031120895749,12747705012493363968,2157887368264293890,3742736630469647292,3297161810992218591,13731229813101343500,16072039912638410530,12829383913095507649,12745797314848940528,4549288667818699554,17488582295680068396,13272634953337823261,2890733932518043824,2465104017394707234,2720701232345953203,12838406355047033611,13164222580822946482,6659422824947452672,17703846606978200331,12694341314628353053,1083966460457762997,134833895551385789,15122818971261924151,26136422672887984,54096178256588892,1953989257613852811,4263504572649777931,49733340802494943,6558848201401376240,3124413680358125660,1136513294465871915,2157889554640925227,12721262398902497284,17305964134137990152,13092065534331092253,6638603865651546917,12683758282828045344,1724884991620548032,152544216044471167,2451583000751759196,13835092180976206336,2720182635467582981,6558842208876757536,92]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 31 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w12,w55,w111]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 31) (nx := stop_x_9) (decHints stop_P 69 [3115923783054785579,3104965804345618655,14030332904667303182,8133267216381688021,13461276456910913473,14785587806467969714,3110617342964461855,17434858421793911055,13060334410470323263,13132263404795393474,6387947841266]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4394665496625073152
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 24) (p1 := 56) (p2 := 60) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127054__k13

theorem PEqualNP.Outside.V_meta_127054__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394665496625073152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394665496625073152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127054__k13.upper, PEqualNP.Outside.V_meta_127054__k13.lower⟩
