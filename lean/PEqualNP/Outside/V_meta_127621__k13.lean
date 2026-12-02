import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127621__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12153149036796881064
def w7 : Nat := 9838263505978427528
def w8 : Nat := 2459565876494606882
def w9 : Nat := 11574427654092267680
def w10 : Nat := 13889313184910721216
def w11 : Nat := 3472328296227680304
def w12 : Nat := 5787213827046133840
def w13 : Nat := 18420003542893920160
def w14 : Nat := 6845575888801652480
def w15 : Nat := 18014673391583296000
def w16 : Nat := 70369817935872250
def w17 : Nat := 723401728380766730
def w18 : Nat := 18374966859414961920
def w19 : Nat := 17364456273855836410
def w20 : Nat := 17316604797659443280
def w21 : Nat := 12295014589755599520
def w22 : Nat := 6147507294877799760
def w23 : Nat := 18085043209519168250
def w24 : Nat := 12249977906276641280
def w25 : Nat := 18422818335611355050
def w26 : Nat := 47851476196393130
def w27 : Nat := 6124988953138320640
def w28 : Nat := 17294086455919964160
def w29 : Nat := 18442521884633399280
def w30 : Nat := 67555025218437360
def w31 : Nat := 1080880403494997760
def w32 : Nat := 16204198715729174752
def w33 : Nat := 1012762419733073422
def w34 : Nat := 7378697629483820646
def w35 : Nat := 10995706271387654296
def w36 : Nat := 17216961135462248174
def w37 : Nat := 16927600444109941482
def w38 : Nat := 4340410370284600380
def w39 : Nat := 144680345676153346
def w40 : Nat := 14468034567615334600
def w41 : Nat := 12587190073825341102
def w42 : Nat := 9259542123273814144
def w43 : Nat := 578721382704613384
def w44 : Nat := 3038287259199220266
def w45 : Nat := 18374403900871474942
def w46 : Nat := 9982943851654580874
def w47 : Nat := 10127624197330734220
def w48 : Nat := 4919131752989213764
def w49 : Nat := 17940362863843014904
def w50 : Nat := 14178673876263027908
def w51 : Nat := 3674993371882992384
def w52 : Nat := 18226345803934399728
def w53 : Nat := 14699973487531969536
def w54 : Nat := 57421771435671756
def w55 : Nat := 15914838024376868060
def w56 : Nat := 18446462603027742720
def w57 : Nat := 4539697694678990592
def w58 : Nat := 5497853135693827148
def w59 : Nat := 3472275313511104512
def w60 : Nat := 17361376567555522560
def w61 : Nat := 3689292520605548544
def w62 : Nat := 14974187289516638208
def w63 : Nat := 264913582878960
def w64 : Nat := 6872211557990727680
def w65 : Nat := 18229445395933298688
def w66 : Nat := 280375465148160
def w67 : Nat := 18432388630850633676
def w68 : Nat := 18432107379212156928
def w69 : Nat := 1081144286285725440
def w70 : Nat := 67818908009165040
def w71 : Nat := 1084258154755919628
def w72 : Nat := 5787390436101386480
def w73 : Nat := 1374442311598145536
def w74 : Nat := 18374686483949813760
def w75 : Nat := 11574532107696930720
def w76 : Nat := 15914873346187918588
def w77 : Nat := 1085086035472220160
def w78 : Nat := 12297641735351828480
def w79 : Nat := 12152963597288865792
def w80 : Nat := 216453157629263616
def w81 : Nat := 17362220992485851136
def w82 : Nat := 1084522862180368332
def w83 : Nat := 17361377598347673840
def w84 : Nat := 11574251045037015040
def w85 : Nat := 18229670572478745804
def w86 : Nat := 18442520853841248000
def w87 : Nat := 17578658688232845552
def w88 : Nat := 18374950366740541440
def w89 : Nat := 18446727516610621680
def w90 : Nat := 14754017507706719424
def w91 : Nat := 18407390563972427824
def w92 : Nat := 13527405908887011328
def w93 : Nat := 14739098509303860224
def w94 : Nat := 18427602680072109824
def w95 : Nat := 14738254668489084040
def w96 : Nat := 18445898553562562304
def w97 : Nat := 14738254084373531648
def w98 : Nat := 3707644469189030656
def w99 : Nat := 14738817764471524522
def w100 : Nat := 18445619054270742732
def w101 : Nat := 18445898759720992560
def w102 : Nat := 3707644950225367920
def w103 : Nat := 18432387754677305088
def w104 : Nat := 18445618178097414144
def w105 : Nat := 14751765948410678520
def w106 : Nat := 14719113785952750592
def w107 : Nat := 18389041707765399552
def w108 : Nat := 3688504376926679856
def w109 : Nat := 18398892232440938240
def w110 : Nat := 18442240478376099840
def w111 : Nat := 8607635631699687168
def w112 : Nat := 14757170082422194176
def w113 : Nat := 70932776479359228
def w114 : Nat := 18393826782370594816
def w115 : Nat := 52635820657147904
def w116 : Nat := 18443366378283204608
def w117 : Nat := 72056494543077120
def w118 : Nat := 18394107449893519172
def w119 : Nat := 14758239683897969868
def w120 : Nat := 18378063084159500032
def w121 : Nat := 13524309684142473216
def w122 : Nat := 4900196771185098496
def w123 : Nat := 18427546604979080192
def w124 : Nat := 18393901841219077188
def w125 : Nat := 4919337361663655748
def w126 : Nat := 14758238807724641280
def w127 : Nat := 13527611517561453312
def w128 : Nat := 14757394382794312704
def w129 : Nat := 225176545447116
def w130 : Nat := 3708432819026329600
def w131 : Nat := 3675217672255110912
def w132 : Nat := 3491693771193908476
def w133 : Nat := 18446687487515413640
def w134 : Nat := 18229498670707650676
def w135 : Nat := 224884487670920
def w136 : Nat := 70931694147600384
def w137 : Nat := 18375530908880142336
def w138 : Nat := 71776119077928960
def w139 : Nat := 71209853409623292
def w140 : Nat := 3708488894119359232
def w141 : Nat := 18229722472863562752
def w142 : Nat := 18229446478265057532
def w143 : Nat := 18422537230001766400
def w144 : Nat := 18205801497884098560
def w145 : Nat := 3688504170768249600
def w146 : Nat := 18432108255385485516
def w147 : Nat := 18228319496026193920
def w148 : Nat := 18228597638108347640
def w149 : Nat := 57646071807790284
def w150 : Nat := 18229710309516177648
def w151 : Nat := 3472540227093983472
def w152 : Nat := 3490342969619263600
def w153 : Nat := 3694133670303773440
def w154 : Nat := 18445899584354713584
def w155 : Nat := 13511829677408496
def w156 : Nat := 14757170958595522764
def w157 : Nat := 19365474966228172
def w158 : Nat := 3688505201560400880
def w159 : Nat := 18413248332429852620
def w160 : Nat := 18444492278190309376
def w161 : Nat := 38281473014890700
def w162 : Nat := 6148820867675914240
def w163 : Nat := 18422818704978542592
def w164 : Nat := 18398330742776266836
def w165 : Nat := 14738254960546860236
def w166 : Nat := 18398610757464162048
def w167 : Nat := 71212069612748544
def w168 : Nat := 18374687566281572604
def w169 : Nat := 6076762174109581056
def w170 : Nat := 3688729501932519408
def w171 : Nat := 4919056694140731392
def w172 : Nat := 9838113388281462784
def w173 : Nat := 876173328588
def w174 : Nat := 18427322304606961664
def w175 : Nat := 3707644967405237108
def w176 : Nat := 19140590478557252
def w177 : Nat := 57420895262343168
def w178 : Nat := 3732415143318664140
def w179 : Nat := 18408182006186180608
def w180 : Nat := 8607561071067411248
def w181 : Nat := 4919131460931437568
def w182 : Nat := 18393882857463624448
def w183 : Nat := 18443647801720373236
def w184 : Nat := 18379188984066604800
def w185 : Nat := 18397203674638057284
def w186 : Nat := 18446742978492890880
def w187 : Nat := 18446743270550667076
def w188 : Nat := 18443631291866083568
def w189 : Nat := 280667522924356
def w190 : Nat := 3096224744538112
def w191 : Nat := 795729759346294784
def w192 : Nat := 13474770088229863424
def w193 : Nat := 3689348595698578176
def w194 : Nat := 1083976628239535872
def w195 : Nat := 18442505391958978800
def w196 : Nat := 18443635707092464884
def w197 : Nat := 795741853974203136
def w198 : Nat := 18229723503655714032
def w199 : Nat := 17651014267118616564
def w200 : Nat := 4222124651642880
def w201 : Nat := 14738029784001413120
def w202 : Nat := 18422593451123684130
def w203 : Nat := 19421550059257804
def w204 : Nat := 17365019232399323388
def w205 : Nat := 18228584409609072880
def w206 : Nat := 218143107001548800
def w207 : Nat := 18389322083230547712
def w208 : Nat := 14956397775490632840
def w209 : Nat := 14758014507352522752
def w210 : Nat := 58266196366000332
def w211 : Nat := 17362780626724650236
def w212 : Nat := 18444773735987216380
def w213 : Nat := 9838338564826909900
def w214 : Nat := 18227471703841504496
def w215 : Nat := 47288878430159100
def w216 : Nat := 18446463479201071308
def w217 : Nat := 1081708335750905856
def w218 : Nat := 14753792382700879872
def w219 : Nat := 3602876266761420
def w220 : Nat := 3529750067663352060
def w221 : Nat := 17197820544983690922
def w222 : Nat := 3746713415867891712
def w223 : Nat := 18210582964716764344
def w224 : Nat := 18172301783759649840
def w225 : Nat := 13310666861054590204
def w226 : Nat := 18374967735588290508
def w227 : Nat := 18374742559042843392
def w228 : Nat := 23644258826453076
def w229 : Nat := 18446463685359501564
def w230 : Nat := 23643898049200128
def w231 : Nat := 1082331758844
def w232 : Nat := 18423006352099748522
def w233 : Nat := 18445619260429172988
def w234 : Nat := 18422724877122972330
def w235 : Nat := 23925373025976320
def w236 : Nat := 6076481798644432896
def w237 : Nat := 18158513701785698304
def w238 : Nat := 6148632851187520768
def w239 : Nat := 23736617803207764
def w240 : Nat := 6076574157621187584
def w241 : Nat := 6076482159421685844
def w242 : Nat := 2488276762212442760
def w243 : Nat := 1244138381106221380
def w244 : Nat := 18394107157835742976
def w245 : Nat := 3694133962361549636
def w246 : Nat := 1139130107186577612
def w247 : Nat := 18393827074428371012
def w248 : Nat := 17364754267276836864
def w249 : Nat := 18389042583938728140
def w250 : Nat := 38281180957114504
def w251 : Nat := 3745926148362351612
def w252 : Nat := 8594050066023723776
def w253 : Nat := 14699749187159851008
def w254 : Nat := 70932724939751664
def w255 : Nat := 3732638567517454080
def w256 : Nat := 13527405883117207546
def w257 : Nat := 18445674459348874032
def w258 : Nat := 4919338169117507584
def w259 : Nat := 19422065455333444
def w260 : Nat := 14738179901698377864
def w261 : Nat := 18432332555757604044
def w262 : Nat := 3688501078391795760
def w263 : Nat := 14355223815585792
def w264 : Nat := 14699974363705298124
def w265 : Nat := 18374910784321932288
def w266 : Nat := 71776995251257548
def w267 : Nat := 18422762114489437320
def w268 : Nat := 14738310889611001770
def w269 : Nat := 14974412466062085324
def w270 : Nat := 18441902704967994572
def w271 : Nat := 3684507446000353280
def w272 : Nat := 57702146900819916
def w273 : Nat := 6144035793070718976
def w274 : Nat := 19140298420781056
def w275 : Nat := 17365019180859715824
def w276 : Nat := 18427509951728167594
def w277 : Nat := 18432163454305186560
def w278 : Nat := 6144129251559101696
def w279 : Nat := 18422799643913678506
def w280 : Nat := 23925665083752516
def w281 : Nat := 18442296759627559728
def w282 : Nat := 18427603410216550314
def w283 : Nat := 19215357269263428
def w284 : Nat := 17365032426538859772
def w285 : Nat := 4919056986198507588
def w286 : Nat := 18229710361055785212
def w287 : Nat := 18446687779573189836
def w288 : Nat := 14771525306237779968
def w289 : Nat := 14700029562624999168
def w290 : Nat := 72038825036476142
def w291 : Nat := 17361641481306831610
def w292 : Nat := 18446744073456906480
def w293 : Nat := 2863311530
def w294 : Nat := 262705969688302
def w295 : Nat := 71776121761341600
def w296 : Nat := 18446744069414584320
def w297 : Nat := 71776119066787840
def w298 : Nat := 168430090
def w299 : Nat := 18446462600164474880
def w300 : Nat := 71776121930099370
def w301 : Nat := 18446744072109465760
def w302 : Nat := 18374967954379960560
def w303 : Nat := 12297829382304604320
def w304 : Nat := 2694881440
def w305 : Nat := 17361641478443520080
def w306 : Nat := 18446744070762025040
def w307 : Nat := 11574438692158220970
def w308 : Nat := 18446687776709887044
def w309 : Nat := 18446462602859315200
def w310 : Nat := 71776119245703690
def w311 : Nat := 17216961135226446048
def w312 : Nat := 18085032171453214960
def w313 : Nat := 18446462602775101440
def w314 : Nat := 16204214169021509358
def w315 : Nat := 4210688000
def w316 : Nat := 4126474240
def w317 : Nat := 18302009641510227148
def w318 : Nat := 17723288258805613764
def w319 : Nat := 4294901760
def w320 : Nat := 18446744069583014410
def w321 : Nat := 18446687779404760260
def w322 : Nat := 18446687779320545472
def w323 : Nat := 17216923605802205376
def w324 : Nat := 17216923606038006988
def w325 : Nat := 17723297089258376396
def w326 : Nat := 72001295623376076
def w327 : Nat := 723390690314813440
def w328 : Nat := 723615866860260556
def w329 : Nat := 12297904441321516782
def w330 : Nat := 6872436734536174796
def w331 : Nat := 6148895926524396612
def w332 : Nat := 18446744069667225600
def w333 : Nat := 12297829382304606890
def w334 : Nat := 12297848147016724656
def w335 : Nat := 2694884010
def w336 : Nat := 16493570445147434734
def w337 : Nat := 17169110389410295534
def w338 : Nat := 72038825047617262
def w339 : Nat := 18446744072277895850
def w340 : Nat := 4042322160
def w341 : Nat := 4203355644554990
def w342 : Nat := 18446744073187421934
def w343 : Nat := 18084767257870336000
def w344 : Nat := 18446744073625272320
def w345 : Nat := 17723071912712929280
def w346 : Nat := 17723259559834135210
def w347 : Nat := 18446744073541058560
def w348 : Nat := 2863267840
def w349 : Nat := 71777214293606640
def w350 : Nat := 18398837033521237196
def w351 : Nat := 6196671613727866880
def w352 : Nat := 12249978636421081770
def w353 : Nat := 3002396888967850
def w354 : Nat := 252641280
def w355 : Nat := 6151635617443676160
def w356 : Nat := 18446744072109468330
def w357 : Nat := 15987722382456376524
def w358 : Nat := 18422817605466914560
def w359 : Nat := 47850746051952640
def w360 : Nat := 17149970090989514478
def w361 : Nat := 14902075604643794638
def w362 : Nat := 187647121205930
def w363 : Nat := 18398611856975790080
def w364 : Nat := 18437117630362799308
def w365 : Nat := 18398836449405684804
def w366 : Nat := 18446744072277852160
def w367 : Nat := 18446744073692839680
def w368 : Nat := 18446744073625334000
def w369 : Nat := 6147694899049332720
def w370 : Nat := 12659524727630441130
def w371 : Nat := 12321567108377804800
def w372 : Nat := 12321754755499010730
def w373 : Nat := 17723336826295808240
def w374 : Nat := 17072282997399285486
def w375 : Nat := 4923916827594409028
def w376 : Nat := 18446473641093696010
def w377 : Nat := 18446650250148948650
def w378 : Nat := 1085097073538173450
def w379 : Nat := 71776849222369450
def w380 : Nat := 17361652519204354810
def w381 : Nat := 18374967589559402410
def w382 : Nat := 12297818344407081120
def w383 : Nat := 71777149870080240
def w384 : Nat := 12297828652328593920
def w385 : Nat := 14771750482783227084

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6365935209750747224
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64]
def s1_QM : List Nat := [1,2,4,32,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w5],[w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w0,w4],[w8,w0,w4],[w0,w4,w1],[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 6944656592455360608
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [32,64]
def s2_QM : List Nat := [2,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w9,w10],[w11,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w9,w2,w4],[w11,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6503297094361569856
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(3689348814741910323,4,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[6,9,11,12],[0,1,2,3,4,5,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,512,2048,4096]
def s3_QM : List Nat := [1,2,4,8,16,32,128,256,1024,8192,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 12 12 2047 4 11 2048 8594130945 17592186044415 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[3,2,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s3_d_3 : List (List Nat) := [[w0,w2,w4,w13],[w14,w0,w2,w4],[w0,w2,w4,w15],[w16,w0,w2,w4],[w17,w12,w2,w18],[w0,w2,w19,w18],[w0,w2,w20,w18],[w21,w2,w4,w18],[w22,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [6923]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 9 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w9,w0,w2,w4,w18],[w0,w2,w4,w23,w18],[w17,w0,w2,w4,w18],[w12,w0,w2,w4,w18],[w24,w0,w2,w4,w18],[w0,w2,w4,w18,w25],[w26,w0,w2,w4,w18],[w27,w0,w2,w4,w18],[w0,w2,w28,w4,w18],[w0,w2,w4,w18,w29],[w30,w0,w2,w4,w18],[w31,w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 9) (nx := s3_x_3) (decHints s3_P 42 [81348473283166977,6557605575637678891,10016304709228915457,155]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 12 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 12) (nx := s3_x_4) (decHints s3_P 27 [16183811040197214464,917532257126776850]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 17795682518166861558
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,128]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w17,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w4,w1],[w17,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7523377975159973992
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0,1],[1],[1,0],[0],[0,1,0]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [1,2,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,6,15,4,1,8,35,5,2,54,10,11,14,25,26],[16,7,9,12,32,65,82,72,84,50,51,106,60,17,36,71],[55,57,58,63,53,70,13,22,90,27,49,78,80,134,108,86],[87,88,93,69,120,18,46,23,148,24]]
def s5_d_1 : List (List Nat) := [[w7,w32],[w33,w34],[w35,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 3 = s5_d_1.length := rfl
def s5_d_2_0 : List (List Nat) := [[w0,w2,w4],[w7,w36,w4],[w7,w37,w4],[w6,w2,w4],[w38,w0,w2],[w7,w0,w32],[w38,w0,w10],[w38,w0,w1],[w7,w32,w36],[w7,w32,w4],[w7,w32],[w33,w7,w36],[w39,w0,w10],[w7,w9,w10],[w17,w0,w40],[w33,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2_0 : LevelN true s5_T 2 s5_d_2_0 := levelStep_fast (nl := 3) (nx := s5_x_1) (decHints s5_P 12 [35328275529984]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_d_2_1 : List (List Nat) := [[w17,w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2_1 : LevelN true s5_T 2 s5_d_2_1 := levelStep_fast (nl := 3) (nx := s5_x_1) (decHints s5_P 1 [6]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_d_2 : List (List Nat) := (s5_d_2_0 ++ s5_d_2_1)
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := (LevelN_append s5_l_2_0 s5_l_2_1)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 17 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w17,w9,w2,w4],[w17,w0,w2,w4],[w42,w0,w2,w4],[w0,w2,w37,w4],[w43,w0,w2,w4],[w44,w0,w2,w4],[w7,w0,w36,w4],[w7,w36,w4],[w7,w9,w2,w4],[w17,w0,w10,w2],[w17,w0,w2,w23],[w6,w2,w4,w1],[w6,w0,w2,w4],[w6,w2,w4],[w0,w2,w4,w45],[w33,w0,w2,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 17) (nx := s5_x_2) (decHints s5_P 38 [7477884531522128240,13531849863504530299,14176129533156175992,13420667218438311372,1]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w33,w0,w2,w4],[w33,w0,w2],[w39,w0,w2,w4],[w7,w0,w2,w4],[w0,w41,w2,w4],[w46,w0,w2,w4],[w0,w2,w36,w4],[w17,w12,w0,w2],[w17,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 17) (nx := s5_x_2) (decHints s5_P 12 [13669492745366624433,5]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ s5_d_3_1)
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 s5_l_3_1)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 25 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w7,w0,w2,w4],[w0,w2,w36,w4],[w17,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 25) (nx := s5_x_3) (decHints s5_P 48 [13987407319696931819,14040883528413918896,15335266592324961968,5246831195348711125,15911411869621792157,972733]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 12 [1957730122785261136]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 4341536287371574336
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,10,11,12],[2,3,4,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,1024,2048,4096]
def s6_QM : List Nat := [4,8,16,128,256,512,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 255 4 8 256 16843009 4294967295 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_6 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [53216]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 8970181431921507452
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64]
def s7_QM : List Nat := [1,2,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w47,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w7,w2,w4],[w48,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8391460049216894068
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32,64]
def s8_QM : List Nat := [1,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 4 2 4 85 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 3761688987579986996
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32]
def s9_QM : List Nat := [1,2,8,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w2,w49],[w50,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w7,w2,w4],[w48,w2,w4],[w2,w4,w23],[w17,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 15625477333024561368
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [2,4,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 6004515824832107348
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,0,1],true) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,0,1],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,8,9,12,14],[0,1,3,5,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,16,256,512,4096,16384]
def s11_QM : List Nat := [1,2,8,32,1024,2048,8192,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 255 6 8 256 1103823438081 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,0,3,4]]
def s11_d_4 : List (List Nat) := [[w51,w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [2]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decHints s11_P 10 [1092099357153760]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 8591873290698258236
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,3,[3,0,2],true)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(2,0,2),(1,1,2)]),(1,[]),(0,[]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,8,9,10,12,14],[1,6,7,11,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,256,512,1024,4096,16384]
def s12_QM : List Nat := [2,64,128,2048,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 31 9 5 32 1134979744801 35184372088831 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,4,0,6,3,9,10,8,7,1,5]]
def s12_d_3 : List (List Nat) := [[w0,w2,w52,w18],[w0,w53,w2,w29],[w54,w0,w2,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 3 [2338]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w53,w2,w4,w18],[w54,w0,w2,w4,w18],[w0,w2,w18,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 22 [2464368631300298560,1140003]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 18 [1754277267231490784,69985]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8607636129915893620
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32,256,512]
def s13_QM : List Nat := [1,2,8,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 5 4 16 69905 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 8536140394893047414
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,32,64]
def s14_QM : List Nat := [1,8,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3]]
def s14_d_1 : List (List Nat) := [[w0,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w2,w23],[w11,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 6292187640553953106
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,16,64,256,512,1024]
def s15_QM : List Nat := [1,4,8,32,2048,8192]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 17863237543385298918
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,5,6,7,8,9,10,12,15],[0,3,4,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,32,64,128,256,512,1024,4096,32768]
def s16_QM : List Nat := [1,8,16,2048]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 10 4 16 73300775185 1099511627775 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 6221252295684150272
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[10,12,17,18,20,25],[1,2,4,8,9,11,13,16,19,21])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1024,4096,131072,262144,1048576,33554432]
def s17_QM : List Nat := [2,4,16,256,512,2048,8192,65536,524288,2097152]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [131040]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 8358808453694649344
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[10,12,13],[2,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [1024,4096,8192]
def s18_QM : List Nat := [4,16,256,512,2048,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 63 3 6 64 4161 262143 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 6197047646704653824
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[9,10,12],[1,2,4,8,11,13])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [512,1024,4096]
def s19_QM : List Nat := [2,4,16,256,2048,8192]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 3 6 64 4161 262143 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2272]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 16782920098433788136
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [8,32,64]
def s20_QM : List Nat := [2,4,16]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 7 3 3 8 73 511 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 8953292675616898112
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,10,11,12,13,14],[2,3,4,7,8,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,1024,2048,4096,8192,16384]
def s21_QM : List Nat := [4,8,16,128,256,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 63 6 6 64 1090785345 68719476735 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,3,1,4,5]]
def s21_d_3 : List (List Nat) := [[w57,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w10,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 5 [151856]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 1) (nx := s21_x_4) (decHints s21_P 20 [1315704064513684192,68424210]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 16060081328596508384
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,6,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[5,6,9,10,12,15],[1,2,4,8,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,64,512,1024,4096,32768]
def s22_QM : List Nat := [2,4,16,256,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 6 5 32 34636833 1073741823 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [36832]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 13599952493558414524
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,128]
def s23_QM : List Nat := [1,2,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,3,1]]
def s23_d_1 : List (List Nat) := [[w58,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w7,w2,w4],[w48,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [12321]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8305890350606873412
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,8,13,14],[0,3,5,10,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,256,8192,16384]
def s24_QM : List Nat := [1,8,32,1024,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 4 5 32 33825 1048575 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 6862448169611710528
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (5787213827046133840,4,[1,4,3],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18446462603027742720,6,[0,2,1,3],false) := mkSlice (w := 16) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (6148914691236517205,7,[1,3,2,4],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (17361376567555522560,3,[3,0,1],true) := mkSlice (w := 20) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false),(12297829382473034410,5,[2,1,3,4],false),(5787213827046133840,4,[1,4,3],false),(18446462603027742720,6,[0,2,1,3],false),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,7,[0,1,2,4],false),(6148914691236517205,7,[1,3,2,4],false),(17361376567555522560,3,[3,0,1],true),(14757395258967641292,5,[0,2,3,4],false),(3689292520605548544,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,3)]),(1,[]),(2,[]),(3,[(3,0,1)]),(4,[(3,0,1)]),(0,[(3,1,3)]),(0,[]),(5,[(3,0,2)]),(5,[(3,0,2),(3,1,3)]),(1,[(3,1,3)]),(6,[(3,0,3)]),(4,[(0,1,3),(3,0,1)]),(1,[(0,0,3)]),(6,[]),(7,[]),(5,[(3,0,2),(0,2,3)]),(4,[]),(8,[]),(5,[(3,1,2),(3,4,3)]),(5,[]),(9,[]),(6,[(3,0,2)]),(5,[(3,1,2)]),(3,[]),(5,[(3,1,3)]),(6,[(0,2,3)]),(5,[(0,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,12,18,19,20,21,24,25,27,28,30],[0,2,4,5,7,8,11,13,16,17,22,23,29,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,4096,262144,524288,1048576,2097152,16777216,33554432,134217728,268435456,1073741824]
def s25_QM : List Nat := [1,4,16,32,128,256,2048,8192,65536,131072,4194304,8388608,536870912,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 27 27 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[6,16,23,13,2,17,19,3,1,4,5,10,22,7,14,15],[8,0,20,21,26,11,27,18,25,12,28,29,30,9,24]]
def s25_d_5 : List (List Nat) := [[w59,w12,w2,w60,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [107]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w61,w12,w2,w4,w18,w56],[w12,w2,w60,w18,w56],[w0,w2,w62,w4,w18,w56],[w59,w0,w2,w60,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 1) (nx := s25_x_5) (decHints s25_P 105 [6582903246704575560,11050612618343061803,5130854429401512343,13453456346207440563,13022919960815188659,8070515726551293556,13042707556718576414,13427143413417907548,4304152045389919926,59]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 4 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w12,w2,w4,w18,w56],[w11,w0,w2,w4,w18,w56],[w61,w0,w2,w4,w18,w56],[w0,w2,w60,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 4) (nx := s25_x_6) (decHints s25_P 206 [325530777749264457,13364760835343431966,12916854459886939659,13122114993665903496,2166448184096023265,1780200897101120480,13105569340960149521,1372332039414526433,13071055481698145554,797436969493050711,6560349770803292683,1235078461193589218,8884955956400399793,987379642527136564,4258067558186202363,11212638289575809973,13135594945271012219,16285061196782037427,1]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 4 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 4) (nx := s25_x_7) (decHints s25_P 29 [7358794935580735203,2313730931603674721,7776]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 8320245574422459204
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,8,13,14,16,18,21,22,30],[0,3,5,10,15,23,26])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,256,8192,16384,65536,262144,2097152,4194304,1073741824]
def s26_QM : List Nat := [1,8,32,1024,32768,8388608,67108864]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2528]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 4521683021287407296
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,512,1024,4096]
def s27_QM : List Nat := [2,4,8,16,32,256]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 5 6 64 17043521 1073741823 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [53216]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 18374192528350920384
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,7,9,10,12,17,18,20,30],[1,2,3,4,5,8,14,16])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,512,1024,4096,131072,262144,1048576,1073741824]
def s28_QM : List Nat := [2,4,8,16,32,256,16384,65536]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [118752]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 6149759129051747672
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[3,4,6,8,10],[0,1,2,5,7,11])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,16,64,256,1024]
def s29_QM : List Nat := [1,2,4,32,128,2048]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 5 6 64 17043521 1073741823 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2272]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 8629028554568398784
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s30_B s7_B s7_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,512,1024,4096,16384]
def s30_QM : List Nat := [2,4,8,16,2048,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 6 6 64 1090785345 68719476735 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 18356952186023378624
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s31_B s20_B s20_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[6,7,9,10,12],[1,2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,128,512,1024,4096]
def s31_QM : List Nat := [2,4,8,16,32,256]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 5 6 64 17043521 1073741823 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [992]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 6871631015851126784
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (13889313184910721216,3,[0,4,3],false) := mkSlice (w := 6) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(3689348814741910323,6,[0,2,4,3],false),(13889313184910721216,3,[0,4,3],false),(3674993371882992384,4,[0,2,4],false),(14699973487531969536,4,[0,2,4],false),(12297829382473034410,6,[2,1,4,3],false),(9838263505978427528,4,[2,3,4],false),(71776119077928960,3,[0,2,1],false),(3689292520605548544,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)]),(1,[(3,0,2),(3,4,1)]),(1,[(3,0,1),(0,4,2)]),(1,[(0,0,1)]),(2,[]),(3,[(0,0,1)]),(1,[(0,0,1),(0,4,2)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(4,[(3,0,2)]),(4,[(0,0,2)]),(3,[]),(5,[(1,1,3),(2,4,0)]),(1,[(0,1,2),(3,4,3)]),(6,[(2,1,2)]),(7,[]),(5,[(0,0,2),(3,4,3)]),(5,[(0,0,2),(1,4,3)]),(1,[(0,0,1),(3,4,2)]),(5,[]),(0,[]),(5,[(1,0,1)]),(5,[(3,0,1)]),(0,[(1,0,1)]),(4,[(0,0,1)]),(5,[(1,1,3)]),(0,[(1,0,2)]),(0,[(3,0,3)]),(1,[(0,0,2),(3,4,1)]),(8,[]),(1,[(0,1,2)]),(5,[(1,0,1),(0,4,2)]),(1,[]),(4,[]),(5,[(1,1,3),(0,4,2)]),(5,[(3,1,2)]),(5,[(0,0,3)]),(5,[(0,0,2)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(1,[(3,1,2)]),(5,[(0,2,3)]),(5,[(3,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[13,14,18,19,20,22,24,25,26,27,28],[0,2,3,4,5,6,7,9,10,16,17,21,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8192,16384,262144,524288,1048576,4194304,16777216,33554432,67108864,134217728,268435456]
def s32_QM : List Nat := [1,4,8,16,32,64,128,512,1024,65536,131072,2097152,8388608,536870912,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 43 43 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[11,4,15,32,20,19,3,8,33,21,5,25,27,47,45,7],[14,29,44,46,48,49,30,43,10,24,51,26,53,50,23,54],[55,12,13,18,52,56,28,59,61,62,63,64,2,16,22,57],[58,60,65,66,31,67,70,71,73,74,75,37,0,1,6,17],[68,69,72,34,76,77,78,35,40,9,36,38,39,41,42]]
def s32_d_3 : List (List Nat) := [[w63,w64,w1,w18],[w64,w4,w65,w18],[w66,w64,w4,w67],[w64,w4,w18,w68],[w69,w64,w2,w4],[w70,w64,w2,w18],[w71,w72,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 7 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w73,w64,w4,w18,w56],[w64,w4,w1,w18,w56],[w64,w4,w18,w67,w56],[w61,w64,w4,w18,w56],[w64,w2,w60,w4,w18],[w63,w64,w2,w4,w18],[w64,w2,w4,w74,w18],[w66,w64,w2,w4,w18],[w63,w9,w1,w18,w56],[w9,w4,w65,w18,w56],[w66,w9,w4,w67,w56],[w9,w4,w18,w68,w56],[w69,w9,w2,w4,w56],[w70,w9,w2,w18,w56],[w75,w2,w4,w18,w56],[w72,w76,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 7) (nx := s32_x_3) (decHints s32_P 24 [10032748707195187471,12816314418083908395,43676319337914727]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w72,w4,w1,w18,w56],[w72,w4,w18,w67,w56],[w61,w72,w4,w18,w56],[w72,w2,w60,w18,w56],[w77,w72,w2,w18,w56],[w78,w4,w65,w18,w56],[w71,w78,w4,w18,w56],[w69,w0,w4,w1,w56],[w79,w4,w65,w18,w56],[w80,w0,w4,w65,w56],[w0,w4,w81,w18,w56],[w71,w0,w60,w18,w56],[w66,w71,w0,w4,w56],[w82,w0,w4,w18,w56],[w0,w60,w4,w18,w68],[w0,w83,w4,w67,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 7) (nx := s32_x_3) (decHints s32_P 16 [990246197140304655,2183654616318060]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w84,w4,w85,w18,w56],[w84,w2,w4,w86,w56],[w69,w84,w2,w4,w56],[w69,w0,w4,w85,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 7) (nx := s32_x_3) (decHints s32_P 4 [11610828061]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2))
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2))
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 36 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w64,w2,w4,w18,w56],[w9,w4,w1,w18,w56],[w9,w4,w18,w67,w56],[w61,w9,w4,w18,w56],[w9,w2,w28,w4,w18,w56],[w9,w2,w60,w4,w18,w56],[w63,w9,w2,w4,w18,w56],[w9,w2,w4,w74,w18,w56],[w66,w9,w2,w4,w18,w56],[w72,w2,w4,w18,w56],[w78,w4,w1,w18,w56],[w78,w4,w18,w67,w56],[w61,w78,w4,w18,w56],[w78,w2,w60,w4,w18,w56],[w77,w78,w2,w4,w18,w56],[w0,w60,w4,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 36) (nx := s32_x_4) (decHints s32_P 157 [10104824649991179148,4402599226285722508,12659933796287890385,11617892912113326538,11606088109150332442,11667526509715895914,13381905701478148948,14034927612578896575,14329271787304240593,12955945525333314507,926348765394360733,15327071192348363885,1222484149644699511,5439713679360384027,10162013280799519826]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w63,w0,w4,w1,w18,w56],[w0,w4,w65,w18,w56],[w0,w28,w4,w67,w56],[w71,w0,w4,w18,w56],[w0,w60,w4,w18,w67,w56],[w66,w0,w4,w67,w56],[w0,w4,w18,w68,w56],[w0,w4,w87,w18,w56],[w61,w0,w60,w4,w18,w56],[w84,w2,w60,w4,w18,w56],[w0,w60,w4,w85,w18,w56],[w0,w2,w60,w4,w86,w56],[w69,w0,w2,w60,w4,w56],[w69,w0,w2,w4,w56],[w0,w2,w4,w88,w56],[w70,w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 36) (nx := s32_x_4) (decHints s32_P 183 [15698098980669600713,1247760981737814480,1301577684297585032,1589508105031389442,13618886838640711361,15163883965771468033,6565122369367715291,6566952995344142370,3616446425833046258,12760587469301219840,12805617423881404694,10444709540840362501,10446961263509494287,12750493253033178127,2866772209878295164,14056052342199034130,10]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w0,w2,w83,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 36) (nx := s32_x_4) (decHints s32_P 6 [49099092]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := (s32_d_5_0 ++ (s32_d_5_1 ++ s32_d_5_2))
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append s32_l_5_0 (LevelN_append s32_l_5_1 s32_l_5_2))
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 33 = s32_d_5.length := rfl
def s32_d_6_0 : List (List Nat) := [[w9,w2,w4,w18,w56],[w78,w2,w4,w18,w56],[w0,w4,w1,w18,w56],[w0,w4,w18,w67,w56],[w61,w0,w4,w18,w56],[w0,w2,w28,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 33) (nx := s32_x_5) (decHints s32_P 221 [7407135256205485158,12262047647962162811,7947441168901151153,14044225261836297372,2498412251788893812,1263709470820786765,9453933654281554329,9303890036990005504,1241598251401052525,135306728599194379,230547933748453596,12784331623088786718,3741116905509409041,7811985841893811,12401782947168690,3122212809276005073,36081814635425551,8479502426443200,139792]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w31,w0,w2,w4,w18,w56],[w0,w2,w60,w4,w18,w56],[w0,w2,w4,w18,w56,w89],[w63,w0,w2,w4,w18,w56],[w77,w0,w2,w4,w18,w56],[w0,w2,w4,w74,w18,w56],[w66,w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 33) (nx := s32_x_5) (decHints s32_P 271 [3675078116169307412,2162046753080148224,4991412538171195409,3463175758660567285,18211251857529528561,14771819774928075707,2454763205408420082,1374197194564064276,995614243439055635,2541197137351409921,12759260881967325569,2383216105446572538,4040031443044619540,1293888909828161809,13987637408688042257,9368340593397473778,144712021598667523,9233298588172550702,18424226280943792896,2314850264303542833,2]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := (s32_d_6_0 ++ s32_d_6_1)
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append s32_l_6_0 s32_l_6_1)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 13 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 13) (nx := s32_x_6) (decHints s32_P 30 [3683477988286616035,43676305068319547,414414851494587563]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 8536140472202458760
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,7,[2,0,1,4],false) := mkSlice (w := 0) s33_B s27_B s27_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,7,[2,0,1,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[3,7,9,10,12,17,18,20],[1,2,4,5,6,8,16])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,128,512,1024,4096,131072,262144,1048576]
def s33_QM : List Nat := [2,4,16,32,64,256,65536]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 8 7 128 567382630219905 72057594037927935 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [131040]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 18408744372024180600
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s4_B s4_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[3,5,6,9,10,15],[1,2,7])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,32,64,512,1024,32768]
def s34_QM : List Nat := [2,4,128]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 7 6 3 8 37449 262143 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2272]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 8680820740569200760
def s35_R : List Nat := [0,1,2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [8,32,64]
def s35_QM : List Nat := [2,4,128]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 7 3 3 8 73 511 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,3,1,2,5]]
def s35_d_1 : List (List Nat) := [[w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_1 : LevelN true s35_T 1 s35_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 0) rfl rfl (by decide +kernel)
def s35_x_1 := toC16 s35_d_1
theorem s35_n_1 : 1 = s35_d_1.length := rfl
def s35_d_2 : List (List Nat) := [[w7,w0,w4],[w7,w4],[w8,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_2 : LevelN true s35_T 2 s35_d_2 := levelStep_fast (nl := 1) (nx := s35_x_1) (decHints s35_P 1 [0]) s35_cfg s35_l_1 s35_n_1 rfl (by decide +kernel)
def s35_x_2 := toC16 s35_d_2
theorem s35_n_2 : 3 = s35_d_2.length := rfl
def s35_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 3) (nx := s35_x_2) (decHints s35_P 5 [274960]) s35_cfg s35_l_2 s35_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 4017272166323075008
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s36_B s9_B s9_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [64,128,512,1024,4096,8192]
def s36_QM : List Nat := [2,4,8,16,2048,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 6 6 63 6 6 64 1090785345 68719476735 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s36_d_3 : List (List Nat) := [[w0,w90,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [4]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
def s36_d_4 : List (List Nat) := [[w0,w2,w28,w4,w18],[w0,w2,w4,w18,w29],[w30,w0,w2,w4,w18],[w31,w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 1) (nx := s36_x_3) (decHints s36_P 12 [35597245875458]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 4 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 4) (nx := s36_x_4) (decHints s36_P 15 [8322109356397044448,152]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 8608410512519542720
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14757395258967641292,6,[0,3,4,2],false) := mkSlice (w := 2) s37_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s37_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s37_B s36_B s36_L (by decide +kernel)
def s37_Z : List SliceD := [(14757395258967641292,6,[0,3,4,2],false),(17361641481138401520,6,[0,1,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(281470681808895,6,[0,1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,7,9,10,12,17,18,20,30],[1,2,3,4,11,14,19,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,128,512,1024,4096,131072,262144,1048576,1073741824]
def s37_QM : List Nat := [2,4,8,16,2048,16384,524288,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 5 5 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,4,2,3]]
def s37_d_7 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 20 [16159833844103386080,16677756443]) s37_cfg (LevelN_nil true s37_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 3707812694468119552
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,16,20),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s38_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (6148820867675914240,4,[1,3,2],false) := mkSlice (w := 16) s38_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (13889313184910721216,4,[0,4,3],false) := mkSlice (w := 6) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (361700864190383365,6,[1,3,4],false) := mkSlice (w := 0) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (6148914691236517205,7,[2,1,3,4],false) := mkSlice (w := 0) s38_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s38_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (1085102592571150095,7,[0,1,4,3],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s38_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_12 : SliceProp true s38_R s38_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s38_B s9_B s9_L (by decide +kernel)
def s38_Z : List SliceD := [(5787213827046133840,4,[1,3,4],false),(723401728380766730,4,[1,4,3],false),(868082074056920076,4,[0,4,3],false),(6148820867675914240,4,[1,3,2],false),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,4,3],false),(361700864190383365,6,[1,3,4],false),(6148914691236517205,7,[2,1,3,4],false),(12297829382473034410,6,[1,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(1085102592571150095,7,[0,1,4,3],false),(71776119077928960,3,[0,1,2],false),(1085086035472220160,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,2),(3,1,2)]),(2,[(0,0,1),(1,3,2)]),(3,[(3,0,2),(1,3,1)]),(1,[(0,0,2),(0,1,2)]),(4,[(1,1,2)]),(5,[(0,0,1),(1,3,2)]),(4,[(1,1,2),(0,3,0)]),(2,[(1,0,2)]),(6,[(0,0,1),(1,0,1)]),(4,[(2,1,2)]),(1,[(3,0,2)]),(4,[(2,0,1),(1,3,2)]),(6,[(1,1,2),(0,3,0)]),(6,[(0,1,2),(3,3,0)]),(6,[(2,0,2),(1,3,1)]),(2,[(2,0,2),(3,3,1)]),(2,[(2,0,2)]),(7,[(1,0,2),(2,4,1)]),(6,[(1,0,1),(0,3,2)]),(5,[(2,0,2)]),(6,[(3,0,2),(0,0,1)]),(6,[(3,0,2)]),(6,[(0,0,1),(0,3,2)]),(7,[(1,0,2),(2,1,2)]),(6,[(3,0,2),(1,3,1)]),(5,[(0,0,1)]),(2,[(0,0,1)]),(6,[(0,0,2),(0,1,2)]),(6,[(1,0,2),(2,3,1)]),(6,[(3,0,1)]),(8,[(3,2,3),(0,1,2)]),(8,[(1,0,1)]),(8,[(3,0,1),(0,4,2)]),(6,[(0,0,1),(0,0,2)]),(8,[(0,1,2),(1,4,0)]),(6,[(0,0,1),(3,1,2)]),(8,[(3,0,1),(2,4,3)]),(6,[(2,0,1),(0,0,1)]),(9,[(1,0,2),(0,4,3)]),(6,[(0,0,2),(1,3,1)]),(6,[(0,0,2),(2,1,2)]),(8,[(0,0,2),(1,4,3)]),(9,[(1,0,2),(0,4,1)]),(7,[(1,2,3),(0,4,1)]),(5,[(1,0,2)]),(10,[(1,0,3),(0,4,2)]),(4,[(2,0,1)]),(8,[(2,0,2),(3,0,2)]),(7,[]),(8,[(0,0,2),(3,4,3)]),(11,[]),(6,[(0,0,2),(3,3,1)]),(12,[(1,0,2)]),(3,[]),(3,[(3,1,2)]),(2,[(3,0,1)]),(10,[(3,0,2),(3,4,1)]),(3,[(1,1,2)]),(5,[(3,0,1)]),(6,[(2,0,1),(2,3,2)]),(8,[(0,0,3),(3,0,1)]),(10,[(3,0,2),(1,4,3)]),(6,[(1,1,2),(0,1,2)]),(3,[(1,0,2)]),(8,[(2,0,3),(1,4,2)]),(6,[(2,0,1),(0,1,2)]),(6,[(2,0,1),(3,3,2)]),(10,[]),(9,[(2,0,2),(3,4,3)]),(12,[]),(9,[(1,2,3),(0,4,1)]),(3,[(3,0,2)]),(1,[(0,0,2)]),(2,[]),(8,[(1,2,3),(0,4,0)]),(8,[(2,0,3),(3,4,2)]),(0,[(2,0,1)]),(8,[(3,0,1)]),(7,[(1,0,1),(0,1,2)]),(8,[(2,0,3)]),(8,[(3,0,3)]),(8,[]),(7,[(2,1,2)]),(7,[(2,1,2),(1,1,2)]),(7,[(1,1,2)]),(8,[(1,1,3)]),(8,[(2,1,3)]),(7,[(3,0,3),(1,4,1)]),(8,[(3,1,2)]),(8,[(3,2,3)]),(8,[(2,2,3)]),(8,[(0,2,3)]),(8,[(1,2,3)]),(6,[(1,0,1),(3,3,2)]),(9,[(3,0,1),(3,4,3)]),(8,[(0,1,2)]),(7,[(0,1,3),(3,1,3)]),(8,[(2,0,2)]),(8,[(1,0,2)]),(8,[(0,0,2)]),(12,[(3,0,1)]),(8,[(1,0,1),(2,4,3)]),(8,[(1,0,1),(0,4,2)]),(6,[(3,1,2),(0,1,2)]),(5,[]),(6,[(0,0,1),(0,1,2)]),(7,[(1,0,1),(3,1,2)]),(8,[(1,1,3),(2,4,0)]),(10,[(3,0,1),(0,2,3)]),(8,[(1,1,3),(0,4,2)]),(8,[(3,1,2),(1,4,3)]),(6,[(0,1,2),(1,3,0)]),(7,[(1,2,3),(2,4,1)]),(6,[(3,1,2),(3,3,0)]),(10,[(1,0,3),(2,1,3)]),(10,[(1,0,3),(0,1,3)]),(10,[(1,0,3),(0,1,2)]),(10,[(1,0,3)]),(9,[(1,0,2)]),(7,[(1,0,1),(2,2,3)]),(10,[(0,0,2),(1,4,3)]),(7,[(1,0,1),(0,2,3)]),(10,[(0,0,2),(2,4,3)]),(7,[(1,0,2),(3,1,2)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(7,[(0,2,3)]),(8,[(2,0,3),(1,1,3)]),(7,[(0,1,2),(1,4,0)]),(7,[(0,1,2),(3,4,3)]),(8,[(3,0,2)]),(6,[(0,0,1),(3,3,2)]),(7,[(0,1,2),(2,4,3)]),(7,[(3,1,2),(2,4,3)]),(7,[(1,1,3),(0,4,2)]),(7,[(1,0,2),(0,2,3)]),(10,[(1,0,3),(0,2,3)]),(10,[(1,1,2),(2,0,3)]),(7,[(0,2,3),(2,1,2)]),(9,[(3,0,3),(1,4,2)]),(10,[(3,0,2),(2,1,3)]),(10,[(3,0,2),(0,1,3)]),(10,[(3,0,2)]),(10,[(3,0,2),(0,2,3)]),(6,[(2,0,1),(0,3,2)]),(6,[(3,1,2),(2,0,1)]),(10,[(2,2,3),(3,4,1)]),(9,[(2,0,2)]),(9,[(1,2,3)]),(9,[(3,2,3)]),(9,[(2,2,3)]),(9,[(0,2,3)]),(9,[(0,0,3)]),(4,[]),(6,[(2,0,1)]),(6,[(3,0,1),(2,0,1)]),(6,[(2,0,1),(1,3,2)]),(6,[(3,0,1),(0,0,2)]),(6,[(3,0,1),(3,3,2)]),(6,[(3,0,1),(0,3,2)]),(6,[(3,1,2),(1,3,0)]),(10,[(3,0,1),(1,4,3)]),(10,[(0,0,1)]),(7,[(0,1,2)]),(8,[(0,0,3)]),(10,[(3,0,1),(0,1,3)]),(10,[(3,0,1),(2,2,3)]),(7,[(3,1,2)]),(8,[(1,0,3)]),(10,[(1,0,3),(0,4,1)]),(10,[(3,1,2),(2,0,3)]),(10,[(2,0,3)]),(10,[(2,2,3),(1,0,3)]),(9,[(3,0,3)]),(10,[(2,1,3)]),(7,[(1,0,1),(2,1,2)]),(10,[(0,1,3)]),(7,[(1,0,1),(0,1,3)]),(10,[(0,1,2)]),(7,[(1,0,1),(2,4,2)]),(7,[(1,0,1),(0,4,3)]),(7,[(1,0,1),(3,2,3)]),(10,[(0,1,3),(1,4,0)]),(7,[(1,0,2),(0,1,2)]),(7,[(3,0,3),(2,1,2)]),(6,[(0,0,2)]),(7,[(1,0,2),(0,1,3)]),(10,[(0,2,3)]),(7,[(3,2,3),(1,0,2)]),(7,[(1,0,2),(0,4,3)]),(7,[(3,0,3),(1,4,2)]),(6,[(0,1,2)]),(10,[(3,0,2),(2,4,3)]),(6,[(3,1,2)]),(10,[(3,0,1)]),(7,[(1,0,1)]),(9,[]),(7,[(0,1,3)]),(7,[(1,0,2)]),(7,[(3,0,3)]),(7,[(3,2,3)]),(10,[(2,2,3)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[11,14,15,18,20,21,22,24,25,28,29],[0,1,2,3,4,5,6,7,9,12,13,16,17,19,23,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2048,16384,32768,262144,1048576,2097152,4194304,16777216,33554432,268435456,536870912]
def s38_QM : List Nat := [1,2,4,8,16,32,64,128,512,4096,8192,65536,131072,524288,8388608,67108864,134217728,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 203 203 524287 11 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,536870911]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[51,8,70,74,82,5,49,14,45,54,53,105,68,39,28,23],[32,119,38,118,24,86,89,83,56,145,100,85,104,9,29,43],[22,20,127,17,44,64,91,131,0,79,80,102,18,103,143,42],[67,46,47,27,40,88,125,59,66,58,110,150,197,57,152,76],[101,146,7,90,92,98,126,174,175,13,26,108,164,10,75,154],[16,52,213,34,95,128,135,179,2,11,208,71,93,209,215,217],[19,62,139,165,170,206,207,111,113,210,211,216,237,246,257,258],[272,279,307,155,177,204,12,212,244,245,262,294,309,336,78,151],[169,205,214,242,247,251,253,260,261,263,266,267,270,285,290,292],[297,306,308,81,149,162,203,218,219,25,226,230,231,232,233,36],[243,249,252,254,259,264,41,269,271,273,274,284,286,287,291,293],[296,298,299,303,305,310,311,312,316,319,322,323,324,329,330,335],[337,338,498,546,186,220,222,229,236,240,241,248,250,255,265,275],[277,280,282,283,288,50,295,300,301,314,315,320,326,327,332,341],[342,94,99,120,122,408,458,168,223,225,227,228,234,235,238,239],[268,276,278,302,313,325,331,333,334,339,340,106,345,348,349,388],[472,508,537,571,195,3,224,256,281,289,55]]
def s38_d_2_0 : List (List Nat) := [[w53,w91,w56],[w92,w93,w56],[w93,w94,w56],[w66,w95,w96],[w97,w96,w56],[w98,w96,w56],[w99,w96,w56],[w95,w100,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_2_0 : LevelN true s38_T 2 s38_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 4 [72303686822453212]) s38_cfg (LevelN_nil true s38_T 1) rfl rfl (by decide +kernel)
def s38_d_2_1 : List (List Nat) := [[w95,w101,w56],[w102,w103,w56],[w95,w103,w104],[w105,w103,w56],[w106,w107,w29],[w108,w107,w109],[w54,w106,w110],[w111,w53,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_2_1 : LevelN true s38_T 2 s38_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 3 [46433893663]) s38_cfg (LevelN_nil true s38_T 1) rfl rfl (by decide +kernel)
def s38_d_2_2 : List (List Nat) := [[w97,w112,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_2_2 : LevelN true s38_T 2 s38_d_2_2 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [3359]) s38_cfg (LevelN_nil true s38_T 1) rfl rfl (by decide +kernel)
def s38_d_2 : List (List Nat) := (s38_d_2_0 ++ (s38_d_2_1 ++ s38_d_2_2))
theorem s38_l_2 : LevelN true s38_T 2 s38_d_2 := (LevelN_append s38_l_2_0 (LevelN_append s38_l_2_1 s38_l_2_2))
def s38_x_2 := toC16 s38_d_2
theorem s38_n_2 : 17 = s38_d_2.length := rfl
def s38_d_3_0 : List (List Nat) := [[w113,w2,w114,w56],[w115,w113,w2,w56],[w2,w65,w18,w114],[w11,w53,w114,w56],[w115,w11,w53,w56],[w108,w18,w114,w56],[w115,w108,w18,w56],[w2,w18,w114,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_0 : LevelN true s38_T 3 s38_d_3_0 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 5 [26212203662015327]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_1 : List (List Nat) := [[w115,w2,w18,w116],[w117,w2,w4,w118],[w115,w119,w18,w56],[w115,w2,w120,w56],[w115,w97,w4,w56],[w121,w2,w94,w56],[w108,w92,w94,w56],[w97,w94,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_1 : LevelN true s38_T 3 s38_d_3_1 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 5 [15174650297797]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_2 : List (List Nat) := [[w108,w18,w94,w56],[w108,w94,w56],[w2,w94,w110,w56],[w108,w122,w92,w56],[w112,w4,w18,w123],[w113,w2,w124,w56],[w2,w65,w18,w124],[w125,w2,w65,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_2 : LevelN true s38_T 3 s38_d_3_2 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 7 [1005952417884086236,96]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_3 : List (List Nat) := [[w11,w53,w124,w56],[w108,w18,w124,w56],[w48,w126,w18,w56],[w108,w127,w18,w56],[w108,w125,w18,w56],[w48,w128,w18,w110],[w2,w18,w124,w116],[w129,w130,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_3 : LevelN true s38_T 3 s38_d_3_3 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 3 [5705692]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_4 : List (List Nat) := [[w130,w2,w65,w18],[w95,w1,w103,w56],[w131,w95,w1,w56],[w95,w2,w96,w56],[w132,w95,w18,w56],[w95,w65,w18,w133],[w95,w134,w18,w56],[w135,w130,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_4 : LevelN true s38_T 3 s38_d_3_4 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 2 [705]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_5 : List (List Nat) := [[w130,w95,w65,w18],[w136,w95,w18,w56],[w95,w18,w137,w56],[w113,w95,w74,w56],[w113,w138,w95,w56],[w95,w65,w96,w56],[w95,w18,w96,w56],[w95,w96,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_5 : LevelN true s38_T 3 s38_d_3_5 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 9 [2284153643380711925,667487]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_6 : List (List Nat) := [[w80,w95,w65,w56],[w95,w65,w74,w18],[w66,w95,w65,w18],[w139,w95,w18,w56],[w140,w1,w18,w56],[w95,w141,w18,w56],[w95,w142,w18,w56],[w136,w2,w18,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_6 : LevelN true s38_T 3 s38_d_3_6 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 4 [5910293]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_7 : List (List Nat) := [[w113,w138,w2,w143],[w2,w144,w96,w56],[w2,w65,w143,w96],[w66,w2,w25,w96],[w2,w18,w143,w96],[w128,w25,w96,w56],[w145,w25,w96,w56],[w2,w143,w96,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_7 : LevelN true s38_T 3 s38_d_3_7 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 4 [38444515654191]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_8 : List (List Nat) := [[w80,w2,w65,w143],[w2,w141,w18,w143],[w95,w4,w146,w56],[w54,w95,w110,w56],[w2,w25,w100,w56],[w130,w2,w147,w18],[w95,w148,w103,w56],[w131,w130,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_8 : LevelN true s38_T 3 s38_d_3_8 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 3 [48316481071]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_9 : List (List Nat) := [[w66,w130,w2,w29],[w130,w2,w18,w110],[w149,w130,w4,w18],[w11,w95,w103,w56],[w95,w150,w103,w56],[w131,w95,w150,w56],[w151,w95,w103,w56],[w95,w103,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_9 : LevelN true s38_T 3 s38_d_3_9 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 1 [3887]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_10 : List (List Nat) := [[w30,w95,w103,w56],[w152,w95,w103,w56],[w97,w4,w103,w56],[w153,w4,w103,w56],[w95,w103,w154,w56],[w155,w95,w103,w56],[w95,w60,w103,w56],[w77,w95,w103,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_10 : LevelN true s38_T 3 s38_d_3_10 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 6 [24575673955716828]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_11 : List (List Nat) := [[w95,w112,w18,w110],[w95,w128,w29,w56],[w95,w156,w29,w56],[w108,w25,w103,w56],[w2,w25,w103,w104],[w2,w60,w143,w103],[w2,w126,w25,w56],[w108,w128,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_11 : LevelN true s38_T 3 s38_d_3_11 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 5 [1987719304540657]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_12 : List (List Nat) := [[w157,w108,w18,w56],[w97,w128,w29,w56],[w158,w128,w25,w56],[w113,w2,w159,w56],[w2,w18,w159,w110],[w2,w18,w159,w160],[w106,w4,w18,w107],[w2,w107,w109,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_12 : LevelN true s38_T 3 s38_d_3_12 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 5 [48677850222637020]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_13 : List (List Nat) := [[w54,w106,w29,w56],[w54,w108,w109,w56],[w54,w2,w109,w110],[w108,w106,w18,w56],[w106,w2,w18,w110],[w161,w2,w107,w29],[w161,w54,w2,w110],[w108,w162,w18,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_13 : LevelN true s38_T 3 s38_d_3_13 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 14 [18072668176959864335,14966573370995248962,17092788986]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_14 : List (List Nat) := [[w162,w2,w18,w100],[w54,w162,w2,w100],[w7,w53,w96,w56],[w7,w53,w65,w74],[w136,w2,w18,w163],[w113,w138,w2,w163],[w113,w2,w164,w56],[w136,w165,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_14 : LevelN true s38_T 3 s38_d_3_14 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 8 [4615611025657690943,81]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_15 : List (List Nat) := [[w136,w2,w166,w56],[w167,w0,w2,w18],[w113,w0,w2,w168],[w113,w138,w165,w56],[w2,w65,w74,w166],[w169,w2,w65,w18],[w170,w171,w53,w56],[w171,w53,w112,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_15 : LevelN true s38_T 3 s38_d_3_15 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 1 [220]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_16 : List (List Nat) := [[w172,w53,w112,w110],[w173,w2,w174,w29],[w54,w175,w18,w56],[w176,w2,w100,w56],[w177,w0,w2,w100],[w54,w0,w128,w110],[w178,w4,w18,w179],[w54,w0,w126,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_16 : LevelN true s38_T 3 s38_d_3_16 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 8 [4603518019023261023,118469627]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
def s38_d_3_17 : List (List Nat) := [[w138,w0,w2,w100],[w180,w112,w18,w56],[w181,w128,w18,w110],[w177,w0,w128,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3_17 : LevelN true s38_T 3 s38_d_3_17 := levelStep_fast (nl := 17) (nx := s38_x_2) (decHints s38_P 1 [2879]) s38_cfg s38_l_2 s38_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_3 : List (List Nat) := ((((s38_d_3_0 ++ s38_d_3_1) ++ (s38_d_3_2 ++ s38_d_3_3)) ++ ((s38_d_3_4 ++ s38_d_3_5) ++ (s38_d_3_6 ++ (s38_d_3_7 ++ s38_d_3_8)))) ++ (((s38_d_3_9 ++ s38_d_3_10) ++ (s38_d_3_11 ++ s38_d_3_12)) ++ ((s38_d_3_13 ++ s38_d_3_14) ++ (s38_d_3_15 ++ (s38_d_3_16 ++ s38_d_3_17)))))
set_option maxRecDepth 16384 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_3_0 s38_l_3_1) (LevelN_append s38_l_3_2 s38_l_3_3)) (LevelN_append (LevelN_append s38_l_3_4 s38_l_3_5) (LevelN_append s38_l_3_6 (LevelN_append s38_l_3_7 s38_l_3_8)))) (LevelN_append (LevelN_append (LevelN_append s38_l_3_9 s38_l_3_10) (LevelN_append s38_l_3_11 s38_l_3_12)) (LevelN_append (LevelN_append s38_l_3_13 s38_l_3_14) (LevelN_append s38_l_3_15 (LevelN_append s38_l_3_16 s38_l_3_17)))))
def s38_x_3 := toC16 s38_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_3 : 140 = s38_d_3.length := by decide +kernel
def s38_d_4_0 : List (List Nat) := [[w113,w2,w18,w118,w56],[w113,w2,w118,w56],[w2,w65,w18,w118,w56],[w2,w1,w18,w114,w56],[w115,w2,w1,w18,w56],[w54,w53,w4,w118,w56],[w53,w112,w4,w118,w56],[w53,w2,w4,w114,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_0 : LevelN true s38_T 4 s38_d_4_0 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 15 [16120061262456403447,3399140901499764480,85938682]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_1 : List (List Nat) := [[w115,w53,w2,w4,w56],[w54,w2,w4,w114,w56],[w115,w54,w2,w4,w56],[w2,w4,w18,w182,w56],[w108,w18,w118,w56],[w2,w18,w114,w29,w56],[w115,w2,w18,w29,w56],[w2,w18,w118,w110,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_1 : LevelN true s38_T 4 s38_d_4_1 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 17 [10127559775290064159,18383450683087068636,60920362466]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_2 : List (List Nat) := [[w2,w18,w114,w183,w56],[w115,w2,w18,w183,w56],[w2,w18,w118,w116,w56],[w2,w18,w118,w116],[w2,w18,w184,w118,w56],[w2,w18,w118,w185,w56],[w77,w2,w18,w114,w56],[w115,w77,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_2 : LevelN true s38_T 4 s38_d_4_2 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 16 [5980550657362558751,2257136146283155247,335701]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_3 : List (List Nat) := [[w2,w4,w74,w118,w186],[w128,w4,w18,w118,w56],[w2,w4,w18,w114,w186],[w66,w138,w2,w4,w118],[w138,w2,w4,w18,w114],[w2,w4,w18,w114,w187],[w115,w2,w4,w18,w114],[w2,w18,w114,w188,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_3 : LevelN true s38_T 4 s38_d_4_3 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 7 [16510130216523398207,21233]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_4 : List (List Nat) := [[w189,w2,w60,w18,w118],[w190,w115,w2,w18,w56],[w115,w2,w4,w94,w56],[w92,w2,w18,w120,w56],[w191,w2,w18,w94,w56],[w115,w191,w2,w18,w56],[w192,w2,w4,w94,w56],[w92,w2,w94,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_4 : LevelN true s38_T 4 s38_d_4_4 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 17 [3410899436806731039,17655224847045063923,24766271757]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_5 : List (List Nat) := [[w2,w1,w18,w94,w56],[w97,w4,w18,w94,w56],[w193,w4,w18,w94,w56],[w2,w18,w94,w29,w56],[w2,w94,w29,w56],[w194,w2,w18,w94,w56],[w77,w2,w18,w94,w56],[w2,w4,w74,w94,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_5 : LevelN true s38_T 4 s38_d_4_5 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 25 [1005199767094211915,62940194323390304,16095407297552053590,23048052176]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_6 : List (List Nat) := [[w138,w2,w4,w94,w56],[w122,w92,w2,w29,w56],[w113,w92,w2,w18,w56],[w92,w2,w65,w18,w56],[w92,w2,w65,w18],[w2,w4,w18,w123,w56],[w92,w53,w112,w4,w18],[w121,w92,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_6 : LevelN true s38_T 4 s38_d_4_6 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 14 [1008154831186792277,361402174648725344]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_7 : List (List Nat) := [[w108,w92,w18,w56],[w92,w2,w18,w110,w56],[w136,w48,w2,w18,w56],[w48,w2,w18,w137,w56],[w113,w48,w2,w74,w56],[w113,w138,w48,w2,w56],[w48,w2,w18,w96,w56],[w48,w2,w65,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_7 : LevelN true s38_T 4 s38_d_4_7 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 23 [10364458600676318349,4313619365545059066,2166476999474607047,125681]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_8 : List (List Nat) := [[w66,w48,w2,w65,w18],[w2,w1,w18,w124,w56],[w139,w48,w2,w18,w56],[w127,w2,w1,w18,w56],[w48,w128,w1,w18,w56],[w48,w2,w141,w18,w56],[w125,w2,w1,w18,w56],[w48,w2,w142,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_8 : LevelN true s38_T 4 s38_d_4_8 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 11 [9083610824491990879,521719]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_9 : List (List Nat) := [[w53,w2,w4,w124,w56],[w54,w2,w4,w124,w56],[w108,w48,w74,w18,w56],[w108,w48,w18,w56,w186],[w66,w108,w48,w18,w56],[w138,w108,w48,w18,w56],[w2,w18,w124,w29,w56],[w127,w2,w18,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_9 : LevelN true s38_T 4 s38_d_4_9 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 16 [501408703124864943,17657473049091330415,6]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_10 : List (List Nat) := [[w48,w128,w18,w29,w56],[w48,w2,w18,w110,w186],[w125,w2,w18,w29,w56],[w138,w48,w2,w18,w110],[w77,w2,w18,w124,w56],[w2,w18,w124,w195,w56],[w2,w18,w124,w196,w56],[w117,w48,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_10 : LevelN true s38_T 4 s38_d_4_10 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [17660569548718282511,802614]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_11 : List (List Nat) := [[w197,w127,w2,w18,w56],[w48,w128,w198,w18,w56],[w125,w2,w199,w18,w56],[w200,w115,w2,w18,w56],[w138,w48,w119,w18,w56],[w54,w95,w1,w18,w56],[w201,w2,w1,w18,w56],[w130,w2,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_11 : LevelN true s38_T 4 s38_d_4_11 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 13 [8211565290279796239,3166522097282692977]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_12 : List (List Nat) := [[w95,w112,w1,w18,w56],[w129,w95,w1,w18,w56],[w113,w95,w2,w18,w56],[w95,w2,w65,w18,w56],[w201,w95,w1,w18,w56],[w95,w1,w18,w56,w133],[w135,w95,w1,w18,w56],[w130,w95,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_12 : LevelN true s38_T 4 s38_d_4_12 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 30 [12762066782640143759,1246138036536676628,16134410919203304383,16106279158219346720,373533118752]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_13 : List (List Nat) := [[w113,w95,w18,w56],[w95,w65,w18,w56],[w95,w1,w74,w18,w56],[w95,w1,w18,w56,w186],[w66,w95,w1,w18,w56],[w138,w95,w1,w18,w56],[w2,w1,w25,w103,w56],[w131,w2,w1,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_13 : LevelN true s38_T 4 s38_d_4_13 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 42 [13708908823134134091,1005183286482452247,11486132466805018386,1967922340084831217,17665920082018302063,15274889568390681036,1372201129201]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_14 : List (List Nat) := [[w2,w1,w18,w202,w56],[w136,w2,w18,w25,w56],[w2,w18,w137,w25,w56],[w113,w2,w74,w25,w56],[w113,w138,w2,w25,w56],[w113,w2,w18,w143,w56],[w2,w65,w25,w96,w56],[w2,w18,w25,w96,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_14 : LevelN true s38_T 4 s38_d_4_14 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 19 [2590167799607317493,17338743066182744399,5761219308511540676,702]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_15 : List (List Nat) := [[w2,w25,w96,w56],[w80,w2,w65,w25,w56],[w2,w144,w65,w18,w56],[w2,w65,w74,w18,w25],[w66,w2,w65,w18,w25],[w2,w65,w18,w143,w56],[w2,w65,w18,w143],[w139,w2,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_15 : LevelN true s38_T 4 s38_d_4_15 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 33 [15249090435866383295,11886675026548946265,8010627188243279967,18253077191878570939,9272934285284]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_16 : List (List Nat) := [[w128,w1,w18,w25,w56],[w2,w141,w18,w25,w56],[w2,w1,w18,w143,w186],[w2,w142,w18,w25,w56],[w138,w2,w1,w18,w143],[w157,w2,w1,w18,w56],[w95,w4,w67,w56,w186],[w66,w95,w4,w67,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_16 : LevelN true s38_T 4 s38_d_4_16 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 15 [17707973371107938123,5574646323270139699,2227311]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_17 : List (List Nat) := [[w95,w4,w18,w68,w56],[w128,w4,w25,w67,w56],[w2,w4,w143,w67,w186],[w2,w4,w25,w146,w56],[w203,w2,w4,w18,w56],[w54,w95,w204,w18,w56],[w177,w95,w4,w18,w56],[w95,w4,w18,w107,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_17 : LevelN true s38_T 4 s38_d_4_17 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 11 [14337709759471604044,80008385]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_18 : List (List Nat) := [[w54,w95,w148,w18,w56],[w54,w95,w18,w29,w56],[w54,w95,w29,w56],[w54,w77,w95,w18,w56],[w54,w95,w4,w74,w56],[w54,w138,w95,w4,w56],[w54,w108,w18,w25,w56],[w54,w2,w143,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_18 : LevelN true s38_T 4 s38_d_4_18 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 17 [14417695294744525659,120512899215236]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_19 : List (List Nat) := [[w54,w2,w25,w110,w56],[w54,w138,w2,w4,w143],[w201,w2,w148,w18,w56],[w130,w2,w148,w18,w56],[w95,w112,w148,w18,w56],[w95,w2,w147,w18,w56],[w131,w95,w2,w4,w56],[w130,w201,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_19 : LevelN true s38_T 4 s38_d_4_19 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 14 [17705127103530663279,17383884617537634278,258933517]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_20 : List (List Nat) := [[w157,w201,w4,w18,w56],[w201,w2,w205,w18,w56],[w131,w201,w2,w4,w56],[w201,w2,w18,w29,w56],[w77,w201,w2,w18,w56],[w95,w112,w4,w18,w133],[w135,w130,w2,w4,w18],[w130,w95,w112,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_20 : LevelN true s38_T 4 s38_d_4_20 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 7 [9581266848661385439]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_21 : List (List Nat) := [[w206,w130,w2,w18,w56],[w130,w112,w2,w4,w18],[w129,w130,w2,w4,w18],[w130,w2,w18,w29,w56],[w77,w130,w2,w18,w56],[w130,w2,w4,w74,w18],[w66,w130,w2,w4,w18],[w95,w2,w4,w103,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_21 : LevelN true s38_T 4 s38_d_4_21 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 10 [7403717615076963647,136328960931231]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_22 : List (List Nat) := [[w95,w112,w150,w18,w56],[w95,w112,w4,w103,w56],[w95,w4,w18,w103,w56],[w95,w4,w103,w56],[w131,w95,w112,w4,w56],[w95,w112,w18,w29,w56],[w77,w95,w112,w18,w56],[w95,w4,w18,w207,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_22 : LevelN true s38_T 4 s38_d_4_22 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 24 [17843223198849168959,1725546095174438025,11478890393758200447,5513354906176354806]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_23 : List (List Nat) := [[w95,w2,w29,w56,w186],[w66,w95,w2,w29,w56],[w95,w2,w18,w110,w56],[w95,w2,w208,w18,w56],[w95,w2,w18,w184,w56],[w149,w95,w4,w18,w56],[w140,w2,w4,w18,w56],[w95,w128,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_23 : LevelN true s38_T 4 s38_d_4_23 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 24 [2254601916036543819,8004219796077898738,5520333378165676164,286541]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_24 : List (List Nat) := [[w95,w156,w4,w18,w56],[w2,w150,w25,w103,w56],[w131,w2,w150,w25,w56],[w201,w2,w150,w18,w56],[w201,w2,w4,w103,w56],[w2,w25,w103,w29,w56],[w128,w4,w25,w103,w56],[w2,w25,w103,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_24 : LevelN true s38_T 4 s38_d_4_24 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 20 [16282376580233461580,2735660729535995707,15854068232718239503,2975]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_25 : List (List Nat) := [[w77,w2,w25,w103,w56],[w2,w4,w143,w103,w56],[w157,w112,w4,w18,w56],[w170,w2,w18,w25,w56],[w108,w112,w18,w25,w56],[w112,w2,w18,w25,w110],[w157,w61,w4,w18,w56],[w2,w209,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_25 : LevelN true s38_T 4 s38_d_4_25 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [17306019472888263519,55]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_26 : List (List Nat) := [[w108,w2,w25,w56,w186],[w66,w108,w2,w25,w56],[w108,w2,w18,w143,w56],[w128,w2,w25,w29,w56],[w128,w25,w29,w56],[w156,w2,w25,w29,w56],[w157,w2,w18,w29,w56],[w210,w2,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_26 : LevelN true s38_T 4 s38_d_4_26 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 29 [15140928163556578655,1112657798079805430,15706039203426953207,11189182412230168320,247679]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_27 : List (List Nat) := [[w210,w2,w25,w56],[w157,w77,w2,w18,w56],[w128,w198,w18,w25,w56],[w97,w128,w4,w18,w56],[w157,w2,w211,w18,w56],[w2,w1,w18,w159,w56],[w53,w2,w4,w159,w56],[w54,w2,w4,w159,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_27 : LevelN true s38_T 4 s38_d_4_27 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 16 [15896705020039600700,5912655386569732703,9]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_28 : List (List Nat) := [[w2,w18,w159,w29,w56],[w2,w18,w159,w212,w56],[w213,w53,w1,w18,w56],[w113,w213,w2,w18,w56],[w213,w2,w4,w18,w107],[w213,w2,w18,w110],[w106,w2,w1,w18,w56],[w113,w2,w18,w109,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_28 : LevelN true s38_T 4 s38_d_4_28 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 18 [9364584728444598399,6753357789514489819,14055168037654921019,864479]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_29 : List (List Nat) := [[w106,w4,w18,w67,w56],[w2,w4,w18,w107,w109],[w54,w106,w4,w18,w56],[w54,w2,w109,w29,w56],[w106,w2,w214,w18,w56],[w106,w2,w18,w29,w56],[w108,w2,w18,w109,w56],[w2,w18,w109,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_29 : LevelN true s38_T 4 s38_d_4_29 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 26 [17978335586256682511,5725754352937086835,18122388105931722225,15816383440191184738,65244431630]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_30 : List (List Nat) := [[w162,w2,w1,w18,w107],[w215,w113,w2,w18,w56],[w136,w162,w2,w18,w56],[w162,w2,w18,w137,w56],[w113,w162,w2,w74,w56],[w113,w138,w162,w2,w56],[w162,w2,w18,w96,w56],[w162,w2,w65,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_30 : LevelN true s38_T 4 s38_d_4_30 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 7 [24364406103]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_31 : List (List Nat) := [[w139,w162,w2,w18,w56],[w162,w53,w2,w110],[w161,w2,w204,w18,w56],[w161,w2,w4,w18,w107],[w161,w54,w2,w29,w56],[w162,w2,w204,w18,w216],[w162,w2,w204,w18,w107],[w54,w162,w2,w29,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_31 : LevelN true s38_T 4 s38_d_4_31 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 20 [9186184319428578560,16112599620149054969,15759211898258062384,13]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_32 : List (List Nat) := [[w54,w162,w2,w107,w29],[w77,w162,w2,w18,w107],[w162,w2,w18,w107,w29],[w217,w162,w2,w18,w107],[w54,w108,w162,w18,w56],[w54,w162,w2,w18,w110],[w54,w162,w2,w110,w56],[w54,w162,w2,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_32 : LevelN true s38_T 4 s38_d_4_32 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 30 [533104662079671423,17102243568419634847,702417539422977951,882579986416]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_33 : List (List Nat) := [[w170,w162,w2,w18,w56],[w108,w162,w112,w18,w56],[w162,w112,w2,w18,w110],[w149,w61,w162,w4,w18],[w162,w2,w209,w18,w56],[w162,w218,w2,w18,w110],[w219,w162,w2,w18,w110],[w220,w2,w221,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_33 : LevelN true s38_T 4 s38_d_4_33 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 6 [33023775669]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_34 : List (List Nat) := [[w222,w0,w2,w65,w18],[w0,w53,w2,w96,w56],[w0,w53,w2,w65,w74],[w54,w2,w223,w18,w56],[w176,w2,w224,w18,w56],[w0,w2,w65,w18,w107],[w54,w0,w2,w96,w56],[w54,w0,w2,w65,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_34 : LevelN true s38_T 4 s38_d_4_34 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 14 [8147542918640639477,287002924]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_35 : List (List Nat) := [[w225,w112,w2,w18,w56],[w113,w0,w2,w103,w56],[w113,w131,w0,w2,w56],[w113,w0,w2,w226,w56],[w113,w0,w2,w227,w56],[w113,w2,w18,w163,w56],[w228,w136,w2,w18,w56],[w228,w2,w18,w137,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_35 : LevelN true s38_T 4 s38_d_4_35 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 7 [17719409706121678463,227]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_36 : List (List Nat) := [[w228,w113,w2,w74,w56],[w228,w113,w138,w2,w56],[w136,w0,w2,w18,w229],[w136,w0,w2,w18,w137],[w136,w113,w0,w2,w74],[w230,w136,w2,w18,w56],[w136,w0,w2,w96,w56],[w136,w0,w2,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_36 : LevelN true s38_T 4 s38_d_4_36 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 13 [10735950525458412095,6190180713974902959,43]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_37 : List (List Nat) := [[w66,w136,w0,w2,w18],[w113,w138,w0,w2,w229],[w113,w0,w128,w18,w56],[w231,w113,w0,w2,w74],[w113,w138,w0,w2,w137],[w2,w18,w137,w232,w56],[w0,w2,w18,w137,w186],[w138,w0,w2,w18,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_37 : LevelN true s38_T 4 s38_d_4_37 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 4 [27465236607375]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_38 : List (List Nat) := [[w113,w0,w2,w74,w186],[w113,w138,w0,w2,w74],[w0,w2,w74,w233,w56],[w113,w2,w74,w234,w56],[w235,w113,w138,w2,w56],[w2,w65,w18,w166,w56],[w236,w2,w18,w96,w56],[w136,w236,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_38 : LevelN true s38_T 4 s38_d_4_38 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 11 [17334239455541850655,40354410336935722]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_39 : List (List Nat) := [[w236,w2,w65,w74,w18],[w66,w236,w2,w65,w18],[w0,w2,w237,w96,w56],[w0,w2,w65,w74,w96],[w238,w2,w18,w96,w56],[w0,w128,w18,w96,w56],[w145,w0,w18,w96,w56],[w0,w2,w74,w18,w96]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_39 : LevelN true s38_T 4 s38_d_4_39 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 15 [2703318615154049247,2250093576303534581,102174]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_40 : List (List Nat) := [[w0,w2,w74,w96,w56],[w66,w0,w2,w18,w96],[w138,w0,w2,w96,w56],[w80,w0,w2,w65,w74],[w2,w65,w74,w18,w234],[w139,w2,w18,w234,w56],[w239,w139,w2,w18,w56],[w0,w2,w141,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_40 : LevelN true s38_T 4 s38_d_4_40 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 5 [1442050741]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_41 : List (List Nat) := [[w117,w0,w2,w1,w18],[w181,w128,w1,w18,w56],[w240,w2,w141,w18,w56],[w241,w2,w142,w18,w56],[w138,w165,w1,w18,w56],[w235,w136,w2,w18,w56],[w176,w54,w53,w29,w56],[w242,w178,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_41 : LevelN true s38_T 4 s38_d_4_41 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [18410463445443428575,129611075]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_42 : List (List Nat) := [[w243,w178,w4,w18,w56],[w7,w53,w4,w103,w56],[w53,w112,w4,w244,w56],[w171,w53,w112,w29,w56],[w172,w53,w4,w103,w56],[w170,w0,w53,w112,w56],[w0,w53,w112,w110],[w138,w0,w2,w4,w146]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_42 : LevelN true s38_T 4 s38_d_4_42 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 19 [2954097009142287756,13763045480489939855,5131745531]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_43 : List (List Nat) := [[w177,w2,w4,w18,w174],[w173,w2,w4,w18,w174],[w54,w2,w174,w29,w56],[w54,w138,w2,w4,w174],[w176,w2,w29,w56,w216],[w176,w138,w2,w4,w216],[w173,w176,w2,w29,w56],[w54,w245,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_43 : LevelN true s38_T 4 s38_d_4_43 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 13 [15687074427729813325,4247300141477739253,1]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_44 : List (List Nat) := [[w176,w178,w4,w18,w56],[w176,w54,w108,w18,w56],[w176,w54,w2,w110,w56],[w176,w246,w2,w18,w56],[w54,w2,w4,w247,w56],[w176,w2,w4,w146,w56],[w0,w2,w248,w18,w216],[w138,w0,w2,w204,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_44 : LevelN true s38_T 4 s38_d_4_44 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [14825706031648915340,814877]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_45 : List (List Nat) := [[w0,w2,w248,w18,w107],[w54,w0,w2,w248,w74],[w0,w2,w4,w18,w249],[w177,w0,w2,w29,w216],[w177,w54,w0,w2,w110],[w177,w165,w4,w18,w56],[w177,w2,w4,w244,w56],[w177,w108,w0,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_45 : LevelN true s38_T 4 s38_d_4_45 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 11 [17642087311199810545,1344]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_46 : List (List Nat) := [[w177,w0,w2,w18,w110],[w0,w128,w4,w18,w107],[w54,w0,w128,w29,w56],[w173,w54,w0,w2,w110],[w108,w0,w18,w107,w56],[w250,w178,w4,w18,w56],[w54,w251,w0,w18,w56],[w54,w108,w0,w56,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_46 : LevelN true s38_T 4 s38_d_4_46 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 16 [2663828944159965877,472620522026428917]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_47 : List (List Nat) := [[w66,w54,w108,w0,w56],[w54,w0,w2,w110,w186],[w54,w138,w0,w2,w110],[w0,w2,w18,w100,w56],[w54,w0,w2,w100,w56],[w2,w4,w234,w146,w56],[w54,w138,w165,w4,w56],[w54,w138,w0,w119,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_47 : LevelN true s38_T 4 s38_d_4_47 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 17 [8000608175587316255,17622545702552861181,138349720883671]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_48 : List (List Nat) := [[w252,w112,w4,w18,w56],[w253,w2,w4,w244,w56],[w170,w171,w2,w18,w56],[w108,w171,w112,w18,w56],[w171,w112,w2,w18,w110],[w254,w0,w2,w103,w56],[w254,w131,w0,w2,w56],[w255,w0,w2,w4,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_48 : LevelN true s38_T 4 s38_d_4_48 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [17117614777911069343,14581]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_49 : List (List Nat) := [[w108,w0,w18,w103,w56],[w0,w2,w18,w103,w110],[w0,w2,w18,w103,w104],[w170,w256,w2,w18,w56],[w0,w112,w18,w257,w56],[w219,w0,w112,w18,w110],[w258,w2,w209,w18,w56],[w149,w108,w0,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_49 : LevelN true s38_T 4 s38_d_4_49 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 10 [15001312012922081359,88]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_50 : List (List Nat) := [[w0,w2,w126,w18,w56],[w108,w0,w128,w18,w56],[w108,w0,w156,w18,w56],[w0,w128,w2,w18,w110],[w181,w128,w18,w29,w56],[w177,w0,w128,w29,w56],[w158,w0,w128,w18,w56],[w0,w128,w18,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_50 : LevelN true s38_T 4 s38_d_4_50 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 27 [6154157511543225487,18311478795921682413,15708027346791894858,6249177722861]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_51 : List (List Nat) := [[w259,w210,w2,w18,w56],[w259,w210,w2,w56],[w260,w4,w18,w261,w56],[w149,w260,w4,w18,w56],[w149,w262,w0,w18,w56],[w128,w4,w18,w244,w56],[w181,w128,w198,w18,w56],[w254,w0,w128,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_51 : LevelN true s38_T 4 s38_d_4_51 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 9 [16210037986572385420]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_d_4_52 : List (List Nat) := [[w263,w165,w4,w18,w56],[w177,w0,w119,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4_52 : LevelN true s38_T 4 s38_d_4_52 := levelStep_fast (nl := 140) (nx := s38_x_3) (decHints s38_P 2 [85]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_4 : List (List Nat) := (((((s38_d_4_0 ++ (s38_d_4_1 ++ s38_d_4_2)) ++ (s38_d_4_3 ++ (s38_d_4_4 ++ s38_d_4_5))) ++ ((s38_d_4_6 ++ (s38_d_4_7 ++ s38_d_4_8)) ++ ((s38_d_4_9 ++ s38_d_4_10) ++ (s38_d_4_11 ++ s38_d_4_12)))) ++ (((s38_d_4_13 ++ (s38_d_4_14 ++ s38_d_4_15)) ++ (s38_d_4_16 ++ (s38_d_4_17 ++ s38_d_4_18))) ++ ((s38_d_4_19 ++ (s38_d_4_20 ++ s38_d_4_21)) ++ ((s38_d_4_22 ++ s38_d_4_23) ++ (s38_d_4_24 ++ s38_d_4_25))))) ++ ((((s38_d_4_26 ++ (s38_d_4_27 ++ s38_d_4_28)) ++ (s38_d_4_29 ++ (s38_d_4_30 ++ s38_d_4_31))) ++ ((s38_d_4_32 ++ (s38_d_4_33 ++ s38_d_4_34)) ++ ((s38_d_4_35 ++ s38_d_4_36) ++ (s38_d_4_37 ++ s38_d_4_38)))) ++ (((s38_d_4_39 ++ (s38_d_4_40 ++ s38_d_4_41)) ++ ((s38_d_4_42 ++ s38_d_4_43) ++ (s38_d_4_44 ++ s38_d_4_45))) ++ ((s38_d_4_46 ++ (s38_d_4_47 ++ s38_d_4_48)) ++ ((s38_d_4_49 ++ s38_d_4_50) ++ (s38_d_4_51 ++ s38_d_4_52))))))
set_option maxRecDepth 16384 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_4_0 (LevelN_append s38_l_4_1 s38_l_4_2)) (LevelN_append s38_l_4_3 (LevelN_append s38_l_4_4 s38_l_4_5))) (LevelN_append (LevelN_append s38_l_4_6 (LevelN_append s38_l_4_7 s38_l_4_8)) (LevelN_append (LevelN_append s38_l_4_9 s38_l_4_10) (LevelN_append s38_l_4_11 s38_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s38_l_4_13 (LevelN_append s38_l_4_14 s38_l_4_15)) (LevelN_append s38_l_4_16 (LevelN_append s38_l_4_17 s38_l_4_18))) (LevelN_append (LevelN_append s38_l_4_19 (LevelN_append s38_l_4_20 s38_l_4_21)) (LevelN_append (LevelN_append s38_l_4_22 s38_l_4_23) (LevelN_append s38_l_4_24 s38_l_4_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_4_26 (LevelN_append s38_l_4_27 s38_l_4_28)) (LevelN_append s38_l_4_29 (LevelN_append s38_l_4_30 s38_l_4_31))) (LevelN_append (LevelN_append s38_l_4_32 (LevelN_append s38_l_4_33 s38_l_4_34)) (LevelN_append (LevelN_append s38_l_4_35 s38_l_4_36) (LevelN_append s38_l_4_37 s38_l_4_38)))) (LevelN_append (LevelN_append (LevelN_append s38_l_4_39 (LevelN_append s38_l_4_40 s38_l_4_41)) (LevelN_append (LevelN_append s38_l_4_42 s38_l_4_43) (LevelN_append s38_l_4_44 s38_l_4_45))) (LevelN_append (LevelN_append s38_l_4_46 (LevelN_append s38_l_4_47 s38_l_4_48)) (LevelN_append (LevelN_append s38_l_4_49 s38_l_4_50) (LevelN_append s38_l_4_51 s38_l_4_52))))))
def s38_x_4 := toC16 s38_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_4 : 418 = s38_d_4.length := by decide +kernel
def s38_d_5_0 : List (List Nat) := [[w2,w1,w18,w118,w56],[w53,w2,w4,w18,w118,w56],[w53,w2,w4,w118,w56],[w54,w2,w4,w18,w118,w56],[w54,w2,w4,w118,w56],[w112,w2,w4,w18,w118,w56],[w129,w2,w4,w18,w118,w56],[w2,w18,w118,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_0 : LevelN true s38_T 5 s38_d_5_0 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 102 [1048352214097249103,5724857482810227551,14324595416735529158,17434215700388129810,3209989588196814076,17780988437839621934,10156169401360920546,5244093010962836683,10118616691009702084,4263902184032136332,14361711121641710326,7821781050362087112,17494992252168680239,467177582339]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_1 : List (List Nat) := [[w2,w18,w118,w183,w56],[w77,w2,w18,w118,w56],[w2,w4,w74,w18,w118,w56],[w2,w4,w18,w118,w56,w186],[w66,w2,w4,w18,w118,w56],[w138,w2,w4,w18,w118,w56],[w2,w4,w18,w114,w118,w56],[w2,w4,w18,w114,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_1 : LevelN true s38_T 5 s38_d_5_1 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 90 [3417260752005500524,5827495692842220211,1006214285882475207,15778582050556841949,15476271311319977836,3201203909372394362,17780995008992311311,17946611885621940218,13938367050136955910,17469272692616458950,4306565147905371958,2014568102362042873,17662927476584740143,847643299392996586]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_2 : List (List Nat) := [[w2,w4,w18,w118,w56,w187],[w189,w2,w4,w18,w118,w56],[w115,w2,w4,w18,w118,w56],[w115,w2,w4,w18,w56],[w191,w92,w2,w18,w56],[w192,w92,w2,w4,w18,w56],[w92,w2,w4,w18,w94,w56],[w2,w4,w18,w94,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_2 : LevelN true s38_T 5 s38_d_5_2 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 87 [14682420590240631820,1366493678646915782,10334343201886501519,12896355736601170941,17775499883415008943,4320580238004150122,436269037783218463,1133706340426800348,17941151008172077311,1215712412755033695,16570273076664094613,16428213620293369119,11521885589776311285,17410656656524568048,17572]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_3 : List (List Nat) := [[w115,w92,w2,w4,w18,w56],[w122,w92,w2,w4,w18,w56],[w92,w2,w1,w18,w56],[w92,w53,w2,w4,w18,w56],[w54,w92,w2,w4,w18,w56],[w92,w112,w2,w4,w18,w56],[w92,w112,w2,w4,w18],[w129,w92,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_3 : LevelN true s38_T 5 s38_d_5_3 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 81 [4605201852898287452,14900008690191897329,13095112392046921589,17932013265225528565,17508250382387814278,17362290605802506527,5111857291134631094,4967744002394234683,18018795523273002489,10227948339938102768,10227948367329721081,148836237]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_4 : List (List Nat) := [[w92,w2,w18,w29,w56],[w77,w92,w2,w18,w56],[w92,w2,w4,w74,w18,w56],[w138,w92,w2,w4,w18,w56],[w113,w48,w2,w18,w56],[w48,w2,w65,w18,w56],[w48,w2,w1,w74,w18,w56],[w48,w2,w1,w18,w56,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_4 : LevelN true s38_T 5 s38_d_5_4 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 111 [17595446037328492983,18379097357698744182,17973745135834963952,13339597181159411696,10793192414551528907,17364679218870811351,5460997805057227849,8624622919608770396,15544102919768971031,1275909442977641968,13199255815319912015,1341939587430633331,6914416436106096919,5757003777722138480,6048852106710606079,1]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_5 : List (List Nat) := [[w66,w48,w2,w1,w18,w56],[w138,w48,w2,w1,w18,w56],[w54,w48,w53,w4,w18,w56],[w48,w253,w2,w4,w18,w56],[w222,w48,w2,w4,w18,w56],[w48,w53,w112,w4,w18,w56],[w48,w53,w2,w4,w74,w56],[w138,w48,w53,w2,w4,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_5 : LevelN true s38_T 5 s38_d_5_5 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 39 [12709077881659440751,5434278066917454581,13076561420772909003,11460336800552133363,1248560674819860]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_6 : List (List Nat) := [[w177,w48,w2,w4,w18,w56],[w48,w2,w4,w18,w107,w56],[w54,w48,w2,w4,w74,w56],[w54,w138,w48,w2,w4,w56],[w48,w2,w4,w18,w103,w56],[w131,w48,w2,w4,w18,w56],[w48,w2,w4,w18,w226,w56],[w48,w2,w4,w227,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_6 : LevelN true s38_T 5 s38_d_5_6 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 34 [9709575258121205092,11292228458601979793,14363119035729841269,30016]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_7 : List (List Nat) := [[w108,w48,w18,w56],[w48,w2,w74,w18,w29,w56],[w48,w2,w18,w29,w56,w186],[w66,w48,w2,w18,w29,w56],[w138,w48,w2,w18,w29,w56],[w48,w2,w18,w110,w56],[w48,w2,w18,w184,w56],[w77,w48,w2,w74,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_7 : LevelN true s38_T 5 s38_d_5_7 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 94 [1374496406661705759,5773335399945477971,6483335192772735007,11505532624842258367,9941625233061794037,15424259942824216568,7635136491364282911,16128814123608142207,3508498794964340575,18433166158740785143,1104808322943168474,13486017055357620469]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_8 : List (List Nat) := [[w138,w77,w48,w2,w18,w56],[w2,w4,w74,w18,w124,w56],[w2,w4,w18,w124,w56],[w149,w48,w2,w4,w18,w56],[w48,w2,w74,w18,w195,w56],[w138,w48,w2,w4,w74,w18],[w48,w2,w4,w74,w18,w186],[w127,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_8 : LevelN true s38_T 5 s38_d_5_8 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 50 [1007011161924680565,13783812502118462471,16135535932544448102,10445046549125656688,18424058235221009596,4032146003001683765,8787946834850726191,627983]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_9 : List (List Nat) := [[w48,w128,w2,w4,w18,w56],[w48,w128,w4,w18,w56],[w125,w2,w4,w18,w56],[w48,w156,w2,w4,w18,w56],[w66,w138,w48,w2,w4,w18],[w115,w138,w2,w4,w18,w56],[w48,w264,w2,w4,w18,w56],[w200,w138,w48,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_9 : LevelN true s38_T 5 s38_d_5_9 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 57 [7394032067336838244,2247842393002024860,16852743171177996179,18333905890006529633,6878514615529135952,5722651738338756339,1133208528370488416,83171317]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_10 : List (List Nat) := [[w53,w2,w1,w18,w25,w56],[w54,w2,w1,w18,w25,w56],[w95,w2,w1,w18,w56],[w95,w1,w18,w56],[w112,w2,w1,w18,w25,w56],[w129,w2,w1,w18,w25,w56],[w113,w2,w18,w25,w56],[w2,w65,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_10 : LevelN true s38_T 5 s38_d_5_10 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 117 [1004844458542592223,3816156032555923271,5425544479663797489,1281821066416091628,17027042517004844447,10948305530265881580,5482920668273362527,18050168872971802463,13069421902524350391,11527514880863074293,15561827540555839676,15510130871391564255,18338625925525516496,8499093763993046282,10374025531888839981,3110630184144852976,4746562194738461499,757934328]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_11 : List (List Nat) := [[w2,w1,w74,w18,w25,w56],[w2,w1,w18,w25,w56,w186],[w66,w2,w1,w18,w25,w56],[w138,w2,w1,w18,w25,w56],[w2,w1,w18,w143,w56],[w53,w2,w25,w29,w56],[w95,w4,w18,w67,w56],[w2,w4,w25,w67,w56,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_11 : LevelN true s38_T 5 s38_d_5_11 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 88 [1945046923873530191,3115071591808497839,18284380684523797695,3159260497627021210,5259781911613239519,12731442109335170413,17488236632499679458,13010842129287583501,4722462312564149,1756170833436348808,6409039538996121880,13645835784692692623,80790703]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_12 : List (List Nat) := [[w66,w2,w4,w25,w67,w56],[w2,w4,w18,w143,w67,w56],[w2,w4,w18,w25,w68,w56],[w54,w2,w204,w18,w25,w56],[w177,w2,w4,w18,w25,w56],[w2,w4,w18,w107,w25,w56],[w54,w95,w2,w4,w18,w56],[w54,w95,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_12 : LevelN true s38_T 5 s38_d_5_12 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 66 [7866575728088249775,13744833359329406732,16093534878750808242,17424222782181021777,7210176091192534301,5193067463166964932,14920842341798714868,1709040543929277937,5899449959344951163,420369210878]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_13 : List (List Nat) := [[w54,w2,w18,w25,w29,w56],[w54,w2,w25,w29,w56],[w54,w77,w2,w18,w25,w56],[w54,w2,w4,w74,w25,w56],[w54,w138,w2,w4,w25,w56],[w54,w2,w4,w18,w143,w56],[w95,w2,w148,w18,w56],[w201,w95,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_13 : LevelN true s38_T 5 s38_d_5_13 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 82 [1593696814177106359,16075803077199462555,4393859021215937392,18023166143917820059,5899587655706359325,2159476636878068478,16126095945885671174,5425530623674413665,7052450228144799967,2160410466700092854,1102403472016590966,7052520596889187530,9344340849845]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_14 : List (List Nat) := [[w201,w2,w4,w18,w56],[w95,w2,w4,w18,w56,w133],[w135,w95,w2,w4,w18,w56],[w130,w95,w2,w4,w18,w56],[w130,w2,w4,w18,w56],[w95,w112,w2,w4,w18,w56],[w95,w112,w4,w18,w56],[w129,w95,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_14 : LevelN true s38_T 5 s38_d_5_14 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 98 [7256632028147966431,9286323604396564326,17632927768629695986,16069720822769514013,5424288111205826673,14166056624297037051,17618327371955619004,8205389133764339229,14687208013585839170,5192076972018507249,17758220370956284383,16102371928657840141,5124520556512540785,9193568650812934988,17879138916708221431,5527919994750306077,18262624010258358030,18213110076046042909,4720299633767548957,14552662974772607819]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_15 : List (List Nat) := [[w61,w95,w4,w18,w56],[w95,w2,w18,w29,w56],[w77,w95,w2,w18,w56],[w95,w2,w4,w74,w18,w56],[w95,w2,w4,w18,w56,w186],[w66,w95,w2,w4,w18,w56],[w138,w95,w2,w4,w18,w56],[w112,w2,w150,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_15 : LevelN true s38_T 5 s38_d_5_15 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 107 [1236271034775206641,13382617453638981883,9687770452888472692,16073598588687667080,5544918362264141953,5497883722982457823,13021251783245960385,8205547654659947444,16075625386998882183,9358217583966156160,16090162224822558200,17413200899742366081,9358221302420944925,13256752183702238411,14173141327051290255,14419955018350184436,13194972860549792223]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_16 : List (List Nat) := [[w112,w2,w4,w25,w103,w56],[w2,w4,w18,w25,w103,w56],[w2,w4,w25,w103,w56],[w131,w112,w2,w4,w25,w56],[w131,w2,w4,w25,w56],[w201,w112,w2,w4,w18,w56],[w112,w2,w18,w25,w29,w56],[w77,w112,w2,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_16 : LevelN true s38_T 5 s38_d_5_16 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 78 [17315768949939143135,2157460745094940445,18003631295093775625,17641970220976154397,16113207841722997021,15317269331190834065,15428758515071448276,16858292823347034783,17590508875090359839,16725793361037580573,10511355479635124043,7574477032178966272,10064128523196964336,13544045846950967851,98783]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_17 : List (List Nat) := [[w112,w2,w4,w18,w143,w56],[w2,w4,w265,w25,w56],[w266,w2,w4,w25,w56],[w2,w4,w18,w267,w56],[w2,w4,w18,w202,w56],[w2,w4,w18,w207,w25,w56],[w268,w2,w4,w18,w56],[w61,w2,w4,w18,w143,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_17 : LevelN true s38_T 5 s38_d_5_17 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 73 [2158432604416601387,7497918197847374681,5337293399737262816,13473068363742072324,9404042706380120180,16090066348123892619,5423097940430361216,627167]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_18 : List (List Nat) := [[w108,w2,w18,w25,w56],[w2,w25,w29,w56,w186],[w66,w2,w25,w29,w56],[w2,w18,w143,w29,w56],[w2,w18,w25,w110,w56],[w2,w269,w18,w25,w56],[w2,w18,w184,w25,w56],[w77,w2,w18,w143,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_18 : LevelN true s38_T 5 s38_d_5_18 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 148 [10511153113278262059,141037729686163738,18127515291278086623,9358200739284896029,16072944510201361747,8133230103578546065,16180178955687448585,2445604191105326577,14492005391475724032,2161272482229514976,17906557367799982874,770643771841877773,1296289153413144350,628675320600332975,3110582990486626443,11790950671416748561,624502435644750010,3387464221158661914,7854325716475228172,12817326032195542893,11]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_19 : List (List Nat) := [[w149,w2,w4,w18,w25,w56],[w128,w2,w4,w18,w25,w56],[w128,w4,w18,w25,w56],[w193,w4,w18,w25,w56],[w2,w4,w18,w143,w186],[w156,w2,w4,w18,w25,w56],[w138,w2,w4,w18,w143],[w201,w2,w4,w18,w143,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_19 : LevelN true s38_T 5 s38_d_5_19 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 72 [13295153064582286123,1134814469100460210,2161325258986652127,2263654679757847130,2164475367436185763,12447668801093243162,12721308886056699055,4746805131138424644,2017689727458363636,820182674554933936]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_20 : List (List Nat) := [[w2,w4,w18,w143,w270,w56],[w157,w2,w4,w18,w143,w56],[w157,w2,w4,w18,w56],[w271,w2,w4,w18,w143,w56],[w2,w4,w18,w159,w56],[w213,w2,w1,w18,w56],[w213,w53,w2,w4,w18,w56],[w54,w213,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_20 : LevelN true s38_T 5 s38_d_5_20 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 77 [16120104862153667312,5526136070086114145,17983400360914920692,18425550582811400733,16112223597939886621,18374932470131083937,11069788093851617821,3818405212496534652,2374329305645228511,2161092006221029855,14815186908545264874,15347367974312735247,15754119236856389884,12]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_21 : List (List Nat) := [[w213,w2,w18,w29,w56],[w2,w1,w18,w109,w56],[w2,w4,w18,w109,w67,w56],[w54,w2,w4,w18,w109,w56],[w106,w2,w4,w18,w56],[w2,w18,w109,w29,w56],[w162,w53,w2,w1,w18,w56],[w54,w162,w2,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_21 : LevelN true s38_T 5 s38_d_5_21 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 97 [11200714900351462315,17442421487680867789,18365345792848153888,9286330189128019764,12748226549097635324,17345347877815895477,18429964411740306205,5412747293469165581,2161667808062452191,2161181998244040571,12817028064301944603,17302440607999719829,14415458188933425949,17429039343725031903,6605655488387401741,12419762118398419423,2211881837035743]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_22 : List (List Nat) := [[w162,w112,w2,w1,w18,w56],[w113,w162,w2,w18,w56],[w162,w2,w65,w18,w56],[w162,w2,w1,w74,w18,w56],[w138,w162,w2,w1,w18,w56],[w162,w53,w2,w29,w56],[w162,w2,w4,w18,w68,w56],[w161,w54,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_22 : LevelN true s38_T 5 s38_d_5_22 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 85 [8348743380803176283,16072761159198039893,15815369812929805985,12406585871459016667,2368677054375541549,6751422628260328051,16094393641454018037,17704426252881753025,13970074087542732557,15783339903491559424,7205843095270522894,13448275544742615925,13970056302846287356,8134134]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_23 : List (List Nat) := [[w54,w162,w2,w204,w18,w56],[w177,w162,w2,w4,w18,w56],[w54,w162,w2,w4,w18,w216],[w54,w162,w2,w4,w18,w107],[w162,w2,w4,w18,w107,w56],[w162,w2,w4,w18,w107],[w54,w162,w2,w18,w29,w56],[w54,w162,w2,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_23 : LevelN true s38_T 5 s38_d_5_23 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 83 [13970038629458517493,10466611004129560537,17586480627302580703,18208156218557492253,18213083960052202525,7210064120658386752,26382910193989213,12388309616681664991,7718604345494984173,2237477574179490335,15568371989687836154,15717488061508959613,17858986629031115196,2207625301138717]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_24 : List (List Nat) := [[w54,w77,w162,w2,w18,w56],[w54,w162,w2,w4,w74,w56],[w54,w138,w162,w2,w4,w56],[w162,w112,w2,w150,w18,w56],[w162,w2,w4,w18,w103,w56],[w162,w112,w2,w18,w29,w56],[w162,w2,w4,w18,w207,w56],[w61,w162,w2,w4,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_24 : LevelN true s38_T 5 s38_d_5_24 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 47 [15030725006601075546,5582989872333393367,2158892707711332596,5464504479885684797,11043098399350291664,446943]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_25 : List (List Nat) := [[w108,w162,w2,w18,w56],[w162,w2,w18,w110,w56],[w162,w2,w18,w110],[w149,w162,w2,w4,w18,w56],[w53,w2,w221,w1,w18,w56],[w54,w0,w53,w1,w18,w56],[w220,w0,w53,w2,w18,w56],[w0,w253,w2,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_25 : LevelN true s38_T 5 s38_d_5_25 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 95 [15813215665811103707,13042970013249691611,17127701549680369149,16131248253809991152,18283965577141710862,18253181514709753117,2161675092327650813,13969892677304440235,14916715671732485332,652442286933540053,17828939433898251376,17373534639660772637,2099729978338589]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_26 : List (List Nat) := [[w222,w0,w2,w1,w18,w56],[w0,w53,w112,w1,w18,w56],[w113,w0,w53,w2,w18,w56],[w0,w53,w2,w65,w18,w56],[w0,w53,w2,w1,w74,w56],[w138,w0,w53,w2,w1,w56],[w176,w54,w2,w1,w18,w56],[w54,w0,w2,w224,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_26 : LevelN true s38_T 5 s38_d_5_26 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 45 [2471276756867134903,4264118828604920243,2158276582767798303,16073871592929746893,16093603789221600721,2158545822104997585,129047549]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_27 : List (List Nat) := [[w177,w0,w2,w1,w18,w56],[w0,w2,w1,w18,w107,w56],[w54,w0,w2,w65,w18,w56],[w54,w0,w2,w1,w74,w56],[w54,w138,w0,w2,w1,w56],[w171,w112,w2,w1,w18,w56],[w0,w2,w1,w18,w103,w56],[w131,w0,w2,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_27 : LevelN true s38_T 5 s38_d_5_27 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 42 [13483204830588433847,5414122458709961547,3323078052481474034,8152763352337027279,8772819628777922476,3131613811062993499,25264384498]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_28 : List (List Nat) := [[w113,w0,w112,w2,w18,w56],[w0,w2,w1,w18,w226,w56],[w0,w2,w1,w227,w18,w56],[w129,w113,w0,w2,w18,w56],[w228,w113,w2,w18,w56],[w136,w113,w0,w2,w18,w56],[w136,w0,w2,w18,w56],[w113,w0,w2,w18,w56,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_28 : LevelN true s38_T 5 s38_d_5_28 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 75 [2158598469537446818,6623435428927593310,8867002141485527735,971505926227288543,17622830590774320910,12876100168017856781,2157535253908823538,16975739179820507070,18366206900472242655,17415895786908810781,18353820918118948637,10365911947282317268,15543573651121970679,463274450416]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_29 : List (List Nat) := [[w231,w113,w0,w2,w18,w56],[w113,w0,w2,w18,w137,w56],[w0,w2,w18,w137,w56],[w113,w0,w2,w74,w18,w56],[w113,w0,w2,w74,w56],[w113,w0,w2,w18,w56,w186],[w66,w113,w0,w2,w18,w56],[w113,w138,w0,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_29 : LevelN true s38_T 5 s38_d_5_29 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 77 [69227311445773803,16275919022042051039,6737136495973871838,15632521375646613311,16081064657814418901,18356357482040654321,15988656051756437316,18150034115389026783,17428928487715102532,18293022391873633750,17428755696099392285,17536768394252435129,15959364208455302941,8912375116008255967,7487755288333]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_30 : List (List Nat) := [[w113,w138,w0,w2,w56],[w236,w2,w65,w18,w56],[w0,w2,w237,w65,w18,w56],[w0,w2,w65,w18,w96,w56],[w0,w2,w18,w96,w56],[w136,w0,w2,w65,w18,w56],[w80,w0,w2,w65,w18,w56],[w0,w2,w65,w74,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_30 : LevelN true s38_T 5 s38_d_5_30 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 102 [17428875711024671595,1296788160365141492,16096140424497714895,12934327210004673,16111924507423223085,16073397637917946656,15277018284016620034,18002298242301080498,17519798258692460589,7737234676990824493,15028503114170358639,2026050109248085337,1730190527308812767,3310693145126120945,207095411599663008,12879172192975951357,2157790332210705107,1800154709176823071,3178964865119027935,2383755078507]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_31 : List (List Nat) := [[w0,w2,w65,w74,w18],[w66,w0,w2,w65,w18],[w138,w0,w2,w65,w18,w56],[w2,w1,w74,w18,w234,w56],[w149,w0,w2,w1,w18,w56],[w139,w0,w2,w74,w18,w56],[w139,w0,w2,w18,w56],[w138,w0,w2,w1,w74,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_31 : LevelN true s38_T 5 s38_d_5_31 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 75 [206937081803394875,18289644826827355071,3132524789754441245,3312273969082925791,10804717933469037280,207085251396563890,17428860386671536884,15000913882870109107,17306769257836654069,3312274231031192439,12876268183712921345,16102401649539407543,7486588908481]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_32 : List (List Nat) := [[w0,w2,w1,w74,w18,w186],[w0,w128,w2,w1,w18,w56],[w0,w128,w1,w18,w56],[w0,w2,w141,w18,w56],[w0,w156,w2,w1,w18,w56],[w0,w2,w142,w18,w56],[w66,w138,w0,w2,w1,w18],[w235,w138,w2,w1,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_32 : LevelN true s38_T 5 s38_d_5_32 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 71 [8291935197540905439,4696685734817410139,3434595791106224044,12417544308224105968,12804334813686600415,2455270123652226465,3313188554429282082,12876268188409380705,17428703156352758711,5258734398785129971,17531508626143]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_33 : List (List Nat) := [[w0,w264,w2,w1,w18,w56],[w136,w138,w0,w2,w18,w56],[w53,w2,w221,w29,w56],[w176,w54,w53,w4,w18,w56],[w54,w0,w53,w204,w18,w56],[w54,w0,w53,w29,w56],[w222,w0,w112,w2,w4,w18],[w178,w0,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_33 : LevelN true s38_T 5 s38_d_5_33 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 51 [206932396854867803,8716737831716724221,4467879243380207744,3654591724389343179,238136295840796539,3511421086156583008,1504]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_34 : List (List Nat) := [[w0,w53,w2,w4,w103,w56],[w171,w53,w112,w4,w18,w56],[w0,w53,w112,w150,w18,w56],[w0,w53,w112,w4,w103,w56],[w0,w53,w112,w29,w56],[w0,w53,w2,w110,w56],[w272,w0,w2,w4,w18,w56],[w0,w128,w4,w18,w67,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_34 : LevelN true s38_T 5 s38_d_5_34 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 63 [4598507244342140749,9366945026144809459,9362984445958621986,3310339253821379295,17428950546433902594,342800241222748940,81872937309823197,2277972527046484096,656115]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_35 : List (List Nat) := [[w0,w2,w4,w18,w68,w186],[w0,w2,w4,w18,w146,w56],[w66,w138,w0,w2,w4,w67],[w138,w0,w2,w4,w18,w68],[w273,w2,w4,w18,w68,w56],[w54,w2,w4,w18,w174,w56],[w176,w54,w2,w204,w18,w56],[w176,w177,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_35 : LevelN true s38_T 5 s38_d_5_35 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 39 [10342782294089379601,4755165823416796696,17591868501075474013,16103572842152415789,16076995529221322833,80827170]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_36 : List (List Nat) := [[w176,w2,w4,w18,w56,w216],[w173,w176,w2,w4,w18,w56],[w176,w2,w4,w18,w107,w56],[w176,w54,w51,w4,w18,w56],[w176,w54,w2,w18,w29,w56],[w176,w54,w2,w29,w56],[w176,w54,w77,w2,w18,w56],[w176,w54,w2,w4,w74,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_36 : LevelN true s38_T 5 s38_d_5_36 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 64 [16091768485294719199,2512750421400557602,1445543681843146228,17805863895271878133,13992112087953927212,18023269161158810523,9507407213323542433,1770528142975271928,7846710874824957825,2512996626165801695,134426111]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_37 : List (List Nat) := [[w176,w54,w138,w2,w4,w56],[w177,w0,w2,w204,w18,w56],[w0,w2,w204,w18,w56,w216],[w173,w0,w2,w204,w18,w56],[w0,w2,w204,w18,w107,w56],[w54,w0,w2,w248,w18,w56],[w54,w0,w2,w204,w74,w56],[w54,w138,w0,w2,w204,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_37 : LevelN true s38_T 5 s38_d_5_37 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 40 [16075074261221242655,6321015243312695330,6350970420009710303,13385225288484401019,13237240299785155249,2170157995278937585,3665793975736087263,18]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_38 : List (List Nat) := [[w54,w0,w2,w4,w103,w56],[w177,w0,w2,w4,w18,w216],[w177,w0,w2,w4,w18,w107],[w177,w54,w0,w2,w29,w56],[w274,w177,w2,w4,w18,w56],[w177,w0,w2,w275,w18,w56],[w177,w0,w2,w4,w103,w56],[w177,w0,w2,w18,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_38 : LevelN true s38_T 5 s38_d_5_38 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 37 [16092256407723673165,8899290957560739378,16097891328082181808,2257186181885065266,13214917785626408158,39681593136231098]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_39 : List (List Nat) := [[w177,w77,w0,w2,w18,w56],[w54,w0,w2,w29,w56,w216],[w54,w138,w0,w2,w4,w216],[w54,w0,w128,w4,w18,w56],[w54,w0,w2,w4,w226,w56],[w173,w0,w2,w4,w18,w107],[w173,w54,w0,w2,w29,w56],[w54,w0,w2,w107,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_39 : LevelN true s38_T 5 s38_d_5_39 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 44 [3313086017706601243,16111871354667249507,17740235053758019618,9254108745949903362,11670289946034172943,12187549263360876443,2159962140168827615,122300]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_40 : List (List Nat) := [[w54,w138,w0,w2,w4,w107],[w2,w4,w18,w107,w276,w56],[w0,w112,w2,w4,w18,w107],[w129,w0,w2,w4,w18,w107],[w0,w2,w18,w107,w29,w56],[w217,w0,w2,w18,w107,w56],[w77,w0,w2,w18,w107,w56],[w0,w2,w4,w18,w107,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_40 : LevelN true s38_T 5 s38_d_5_40 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 29 [1109028179925671680,10318554946439445172,2161100219812524727,1138317755651140588,12791284]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_41 : List (List Nat) := [[w138,w0,w2,w4,w18,w107],[w54,w178,w0,w4,w18,w56],[w54,w131,w0,w2,w4,w56],[w54,w0,w2,w4,w227,w56],[w54,w108,w0,w18,w56],[w54,w0,w2,w74,w29,w56],[w54,w0,w2,w29,w56,w186],[w66,w54,w0,w2,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_41 : LevelN true s38_T 5 s38_d_5_41 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 48 [13484585443344278543,1005169329509670704,16073630700098418121,1593695804498770482,18429257204792856799,6465514794947388461,3665688401591376778,15968534992364252669,14006854175]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_42 : List (List Nat) := [[w54,w138,w0,w2,w29,w56],[w54,w0,w2,w18,w110,w56],[w54,w0,w2,w110,w56],[w54,w246,w0,w2,w18,w56],[w54,w0,w2,w18,w184,w56],[w54,w77,w0,w2,w74,w56],[w54,w138,w77,w0,w2,w56],[w54,w138,w0,w2,w4,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_42 : LevelN true s38_T 5 s38_d_5_42 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 60 [6065776995501539776,2157379215676014551,4818705369761045814,17297520088686276084,16370012018437878829,17424954163348704221,16081096475468180765,12407413622830923152,38553318811250795]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_43 : List (List Nat) := [[w54,w0,w2,w4,w146,w56],[w0,w2,w4,w74,w146,w56],[w54,w2,w4,w74,w234,w56],[w54,w0,w2,w74,w195,w56],[w235,w54,w138,w2,w4,w56],[w200,w54,w138,w0,w2,w56],[w0,w112,w4,w18,w277,w56],[w51,w171,w112,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_43 : LevelN true s38_T 5 s38_d_5_43 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 26 [16107397033391829727,17961164132931065922,16115055886140982813,4818588256993019202,14809307]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_44 : List (List Nat) := [[w112,w2,w4,w18,w244,w56],[w171,w112,w2,w150,w18,w56],[w171,w253,w2,w4,w18,w56],[w171,w2,w4,w18,w103,w56],[w177,w171,w2,w4,w18,w56],[w131,w171,w2,w4,w18,w56],[w171,w112,w2,w18,w29,w56],[w77,w171,w112,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_44 : LevelN true s38_T 5 s38_d_5_44 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 47 [13344974679530132511,1097660306233155427,5565143206829732799,1097565782997595679,15540219950576905716,18307941537611641086,5833657949597197357,987031]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_45 : List (List Nat) := [[w0,w253,w2,w150,w18,w56],[w0,w2,w150,w18,w103,w56],[w177,w0,w2,w150,w18,w56],[w131,w0,w2,w150,w18,w56],[w254,w0,w112,w2,w18,w56],[w149,w0,w112,w4,w18,w56],[w0,w253,w2,w4,w103,w56],[w278,w2,w4,w18,w103,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_45 : LevelN true s38_T 5 s38_d_5_45 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 34 [16079323775278953397,12949339126409375826,12948221525023912882,3310236844955710385,3600149774209439253,57845]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_46 : List (List Nat) := [[w0,w128,w4,w18,w103,w56],[w0,w2,w18,w103,w29,w56],[w0,w2,w18,w103,w154,w56],[w77,w0,w2,w18,w103,w56],[w0,w2,w4,w74,w103,w56],[w138,w0,w2,w4,w103,w56],[w177,w131,w0,w2,w4,w56],[w170,w0,w112,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_46 : LevelN true s38_T 5 s38_d_5_46 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 40 [16113931358421750239,1957716934450180241,213318626524287711,5971521339976274655,346983276350483365,1381384568956716621,38344732833311]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_47 : List (List Nat) := [[w170,w0,w2,w18,w56],[w108,w0,w112,w18,w56],[w0,w112,w2,w18,w110,w56],[w0,w112,w2,w18,w110],[w2,w4,w265,w279,w56],[w280,w266,w2,w4,w56],[w0,w2,w18,w281,w56],[w129,w0,w2,w18,w110]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_47 : LevelN true s38_T 5 s38_d_5_47 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 124 [1953186935559574239,17735009434921738033,16083252229759426401,16093025089566750546,16793350791418216002,17533321821615460575,6709787025124467501,17594984179907625323,3310149826452863997,49868811238166341,9596591024007881439,270228206722816529,3314859126476103697,5764637325814213387,53717740148490493,1116928]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_48 : List (List Nat) := [[w2,w4,w18,w207,w282,w56],[w0,w2,w4,w74,w207,w56],[w138,w0,w2,w4,w207,w56],[w149,w61,w0,w4,w18,w56],[w0,w2,w209,w18,w56],[w108,w0,w2,w74,w18,w56],[w108,w0,w2,w18,w56,w186],[w66,w108,w0,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_48 : LevelN true s38_T 5 s38_d_5_48 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 57 [17764563925886049777,10749528883288304925,18415465137092334047,1233037501819616541,5971511216493426594,13339090074091778474,2040938927634784029,12489289984250943007,917953849456191]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_49 : List (List Nat) := [[w138,w108,w0,w2,w18,w56],[w149,w0,w2,w18,w29,w56],[w0,w128,w2,w18,w29,w56],[w0,w128,w18,w29,w56],[w0,w2,w18,w110,w186],[w0,w156,w2,w18,w29,w56],[w138,w0,w2,w18,w110],[w0,w218,w2,w18,w110,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_49 : LevelN true s38_T 5 s38_d_5_49 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 91 [13953046579861330971,3310183907214191089,1049865971933296549,5971494917420024107,8142317773031550460,3388446290822634992,16068895150190243312,15011025357947011682,3310397711651626767,11664230058594263078,60004680498067888,17420681886618866112,6696883793773461527,129]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_50 : List (List Nat) := [[w219,w0,w2,w18,w110,w56],[w210,w0,w2,w18,w56],[w210,w0,w2,w56],[w149,w77,w0,w2,w18,w56],[w2,w4,w18,w234,w261,w56],[w149,w2,w4,w18,w234,w56],[w260,w2,w4,w74,w18,w56],[w149,w0,w2,w18,w195,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_50 : LevelN true s38_T 5 s38_d_5_50 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 87 [4360942365169353393,3730982333492454111,4339814118859947068,17429989018811052590,4335455922957338157,2579053797812474172,6152726037118196386,8963902636056411143,7362810770826403318,7124421019027420191,7]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_51 : List (List Nat) := [[w283,w149,w2,w4,w18,w56],[w149,w0,w2,w284,w18,w56],[w262,w0,w2,w74,w18,w56],[w117,w0,w2,w4,w18],[w181,w128,w2,w4,w18,w56],[w0,w128,w2,w198,w18,w56],[w181,w128,w4,w18,w56],[w0,w128,w198,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_51 : LevelN true s38_T 5 s38_d_5_51 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 65 [8194048109469642230,16174165625026769951,6918146050964545425,6759356863348612953,3601131247045468076,17956400506023572255,11389591560528041517,16069682163265547294,7124416411009205665,7722]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_52 : List (List Nat) := [[w177,w0,w128,w4,w18,w56],[w285,w156,w2,w4,w18,w56],[w0,w156,w2,w286,w18,w56],[w138,w165,w2,w4,w18,w56],[w235,w177,w2,w4,w18,w56],[w263,w235,w2,w4,w18,w56],[w200,w177,w0,w2,w18,w56],[w138,w0,w2,w119,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_52 : LevelN true s38_T 5 s38_d_5_52 := levelStep_fast (nl := 418) (nx := s38_x_4) (decHints s38_P 50 [16123781642731069340,14275106583751516258,2814181744251710961,7247468239542785055,11825398141947491039,18186343621533773301,16087405017182837900,11830388456945359970,2]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_5 : List (List Nat) := (((((s38_d_5_0 ++ (s38_d_5_1 ++ s38_d_5_2)) ++ (s38_d_5_3 ++ (s38_d_5_4 ++ s38_d_5_5))) ++ ((s38_d_5_6 ++ (s38_d_5_7 ++ s38_d_5_8)) ++ ((s38_d_5_9 ++ s38_d_5_10) ++ (s38_d_5_11 ++ s38_d_5_12)))) ++ (((s38_d_5_13 ++ (s38_d_5_14 ++ s38_d_5_15)) ++ (s38_d_5_16 ++ (s38_d_5_17 ++ s38_d_5_18))) ++ ((s38_d_5_19 ++ (s38_d_5_20 ++ s38_d_5_21)) ++ ((s38_d_5_22 ++ s38_d_5_23) ++ (s38_d_5_24 ++ s38_d_5_25))))) ++ ((((s38_d_5_26 ++ (s38_d_5_27 ++ s38_d_5_28)) ++ (s38_d_5_29 ++ (s38_d_5_30 ++ s38_d_5_31))) ++ ((s38_d_5_32 ++ (s38_d_5_33 ++ s38_d_5_34)) ++ ((s38_d_5_35 ++ s38_d_5_36) ++ (s38_d_5_37 ++ s38_d_5_38)))) ++ (((s38_d_5_39 ++ (s38_d_5_40 ++ s38_d_5_41)) ++ ((s38_d_5_42 ++ s38_d_5_43) ++ (s38_d_5_44 ++ s38_d_5_45))) ++ ((s38_d_5_46 ++ (s38_d_5_47 ++ s38_d_5_48)) ++ ((s38_d_5_49 ++ s38_d_5_50) ++ (s38_d_5_51 ++ s38_d_5_52))))))
set_option maxRecDepth 16384 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_5_0 (LevelN_append s38_l_5_1 s38_l_5_2)) (LevelN_append s38_l_5_3 (LevelN_append s38_l_5_4 s38_l_5_5))) (LevelN_append (LevelN_append s38_l_5_6 (LevelN_append s38_l_5_7 s38_l_5_8)) (LevelN_append (LevelN_append s38_l_5_9 s38_l_5_10) (LevelN_append s38_l_5_11 s38_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append s38_l_5_13 (LevelN_append s38_l_5_14 s38_l_5_15)) (LevelN_append s38_l_5_16 (LevelN_append s38_l_5_17 s38_l_5_18))) (LevelN_append (LevelN_append s38_l_5_19 (LevelN_append s38_l_5_20 s38_l_5_21)) (LevelN_append (LevelN_append s38_l_5_22 s38_l_5_23) (LevelN_append s38_l_5_24 s38_l_5_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_5_26 (LevelN_append s38_l_5_27 s38_l_5_28)) (LevelN_append s38_l_5_29 (LevelN_append s38_l_5_30 s38_l_5_31))) (LevelN_append (LevelN_append s38_l_5_32 (LevelN_append s38_l_5_33 s38_l_5_34)) (LevelN_append (LevelN_append s38_l_5_35 s38_l_5_36) (LevelN_append s38_l_5_37 s38_l_5_38)))) (LevelN_append (LevelN_append (LevelN_append s38_l_5_39 (LevelN_append s38_l_5_40 s38_l_5_41)) (LevelN_append (LevelN_append s38_l_5_42 s38_l_5_43) (LevelN_append s38_l_5_44 s38_l_5_45))) (LevelN_append (LevelN_append s38_l_5_46 (LevelN_append s38_l_5_47 s38_l_5_48)) (LevelN_append (LevelN_append s38_l_5_49 s38_l_5_50) (LevelN_append s38_l_5_51 s38_l_5_52))))))
def s38_x_5 := toC16 s38_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_5 : 424 = s38_d_5.length := by decide +kernel
def s38_d_6_0 : List (List Nat) := [[w2,w4,w18,w118,w56],[w92,w2,w4,w18,w56],[w48,w2,w1,w18,w56],[w48,w53,w2,w4,w18,w56],[w54,w48,w2,w4,w18,w56],[w48,w112,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_0 : LevelN true s38_T 6 s38_d_6_0 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 286 [4586338739766135852,904294412795536634,2519991725919879366,18041187985644268684,18041188054363745445,18041187723651263653,4553974093811303619,1007275615895634672,16557022632807731165,18401684969695795953,17709776906242199546,10166586782935571656,17358493367422874223,1440465083698142251,3870209211161100185,6799228129365958879,1374463284464262287,3544870512440062739,2262165963938267023,16730673927885616225,17325082247158539248,1240518545078995939,16090010493426176575,829517690882430624,5526373482234086155,824475270703926116,17985774975142023349,12896672224346098550,1289141312015891659,8049323087806270339,12952271419544501064,3959349201278730175,4555167870823670009,17527096935936109042,197021719401225]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_1 : List (List Nat) := [[w129,w48,w2,w4,w18,w56],[w48,w2,w18,w29,w56],[w77,w48,w2,w18,w56],[w48,w2,w4,w74,w18,w56],[w48,w2,w4,w18,w56,w186],[w66,w48,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_1 : LevelN true s38_T 6 s38_d_6_1 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 252 [6449076895827256980,1244111923704206603,11597384358869047823,3509308072069429534,16915009664805936025,13294820404503456763,828866218016920400,16500977743707452216,6047121216301068043,17344833264574543160,18139297377074492240,13261835079365082051,8970051127492970880,14336575618103179535,1121668022163247348,1315004971825959929,13650225430323466591,6980514505023348592,6050603276285906429,3440113858748772284,17622918575382532849,5762066633066738706,4114344746667692280,13355235130567884111,10707325275850008304,1820721952262322191,8976651869830478833,17874647261842045913,17658428293553590066,165197840191475]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_2 : List (List Nat) := [[w138,w48,w2,w4,w18,w56],[w2,w1,w18,w25,w56],[w53,w2,w4,w18,w25,w56],[w2,w4,w18,w25,w67,w56],[w54,w2,w4,w18,w25,w56],[w51,w2,w4,w18,w25,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_2 : LevelN true s38_T 6 s38_d_6_2 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 247 [17634121171471189180,17669725863522800036,2052607871324042617,4322272293955615772,5730533243125366079,4541308069589159422,9158244727078141845,3340289892652374800,7740328123557679743,13093567989451767503,6587406619245934258,357050208883792876,12721484781447782235,18207771855940486834,5753604928561354,16165653820153467376,6120674472666989746,7715432184135357791,2067364194503143819,17587792811598018175,17919824020475563977,13309105427618409355,9179546278190320664,3967091275087081480,18215765267101712656,1006615049841636344,18122388129501499191,30165138833210567,2162043458016021387,16178606479593504785,1]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_3 : List (List Nat) := [[w95,w2,w4,w18,w56],[w112,w2,w4,w18,w25,w56],[w2,w4,w18,w25,w56,w287],[w129,w2,w4,w18,w25,w56],[w61,w2,w4,w18,w25,w56],[w2,w18,w25,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_3 : LevelN true s38_T 6 s38_d_6_3 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 267 [5445689500643931204,11463432782023358767,3593823153425480190,17955611991520045054,1295118369480584983,16071923640504899057,10589282752610111809,10589292237834989967,12617673006743075119,4105224585392430578,628451644403313451,990659962654620607,4970654162265371791,17295354047737151995,8936492313344778,10328739618209356017,77020772010275766,13308289768356891648,2166159954571979522,289456264959755439,12684021871868051460,2160055482276776120,45316920045404277,13310583441269407233,109526684908858130,18091469653544324300,129702828259213329,2160825813035980801,531270791517490341,3128642203127222187,1052575699295346168,10017077607171886731,12686167221446847371,7722267038826543802]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_4 : List (List Nat) := [[w77,w2,w18,w25,w56],[w2,w4,w74,w18,w25,w56],[w2,w4,w18,w25,w56,w186],[w66,w2,w4,w18,w25,w56],[w138,w2,w4,w18,w25,w56],[w2,w4,w18,w143,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_4 : LevelN true s38_T 6 s38_d_6_4 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 227 [18017331091779484203,13414994793649083933,13523179039794659560,13592109671803948830,13524312300382264843,3899537875491829755,196110058318888704,12752803666376821611,468273615239364608,7052360359886385839,202391941960175621,481933036274879262,33246964199186621,2157241814774859270,628445690832391046,540331345683708928,3315721394695193055,13308138034885953551,316940861201100808,9155150497235076676,13555273864937482491,15825487930531913200,11969988126348083430,2160709534692016031,5899435050463780822,16113437347595867866,2157231351264969313,75081965305974]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_5 : List (List Nat) := [[w213,w2,w4,w18,w56],[w2,w4,w18,w109,w56],[w162,w2,w1,w18,w56],[w162,w53,w2,w4,w18,w56],[w162,w2,w4,w18,w67,w56],[w54,w162,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_5 : LevelN true s38_T 6 s38_d_6_5 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 242 [10439924006191690820,1110587428939636217,16072820337206567154,17575819981843444081,10800211585787891488,7130449314286284590,17944154969357545486,16096692519490385693,10377394179165845617,14989876835931669577,17502589529967450987,14043829414196370368,18282769365905765342,18280721605537277725,17710157028091033024,2160618767660474304,5262508182841795303,337771560645619776,16158194235174030512,3318517961158237683,15804525135884316877,6121611201877471711,66903911547229428,13906470776033247451,16130710575366004151,2161662193193451905,17669906084687117352,17351722678952523200,17762723605101272908,2818690178441246749,12042058866260079071,2159424189038952671,16104265397095751576,2160744719097658752,216]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_6 : List (List Nat) := [[w51,w162,w2,w4,w18,w56],[w162,w112,w2,w4,w18,w56],[w61,w162,w2,w4,w18,w56],[w162,w2,w18,w29,w56],[w77,w162,w2,w18,w56],[w162,w2,w4,w74,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_6 : LevelN true s38_T 6 s38_d_6_6 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 249 [5764818921334529796,15818317410637712399,16202545028668088064,10443766427099134788,16725796171502320537,18411241959254769909,2306607298590388300,7391570411703491328,17715845742612204742,18148114179727230912,205807466042691276,10511157631203282352,16116979479086017314,1052468657889392753,2159900294518414832,10511345850584453288,16144909664847994355,10511200448437797105,12374409363585036293,869004103140725413,13518592851548820442,9358423997219057851,453052606049157643,17328726087122174022,17295671809601103645,13902700187218921501,16143449665608629511,7]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_7 : List (List Nat) := [[w138,w162,w2,w4,w18,w56],[w0,w53,w2,w1,w18,w56],[w54,w0,w2,w1,w18,w56],[w0,w112,w2,w1,w18,w56],[w129,w0,w2,w1,w18,w56],[w113,w0,w2,w18,w56],[w0,w2,w65,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_7 : LevelN true s38_T 6 s38_d_6_7 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 301 [61648308185097280,14536544326576505815,17307177095629113611,13227599164476545053,5471007455757266037,10889139638134324931,17374059677400119983,1492023611754719517,16083220448781904627,18415745811122953617,16094717662086498845,2161387726127346081,17447967360808121130,17343607390219749917,12319517317097523981,3864615271162647313,3102407822188913119,16382839930771430380,16080962230457149425,11105307760587058033,4268024494208295391,13411142524571783647,3669433202384518175,11664090633658441522,2498541165129416989,8872911630227280554,8933485730975756511,13659944453913918735,2157701268009513190,12817045656534376235,13766794932965472181,15325995255290976180,16072637942179166128,17527182040156208241,7718593523233307165,17992407774918062559,6561168219617340189,6561168231920122669,17497536449404025645,1005343772698950453,13978454021778386267,16086455306434585011,12817019290676835745,873135042210766333,16072901888637514207,17636622953890050753,23581]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_8 : List (List Nat) := [[w0,w2,w1,w74,w18,w56],[w0,w2,w1,w18,w56,w186],[w66,w0,w2,w1,w18,w56],[w138,w0,w2,w1,w18,w56],[w53,w2,w221,w4,w18,w56],[w54,w0,w53,w2,w4,w18,w56],[w54,w0,w53,w4,w18,w56],[w0,w53,w2,w52,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_8 : LevelN true s38_T 6 s38_d_6_8 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 269 [17705674308987713967,9177188816016600093,16102593108615600883,18415745644424534673,1111035552021309981,3527085700514848243,17514352844490268430,2526291739465952285,2502908409804421295,5042166452388023215,6567857237021631148,1305412631280082858,2981139459241238322,2159108969706996191,12858492658098774716,13969903461740507365,2158437131929956911,12634559235718050317,12261242996858504440,13969924493450015823,8552581028724547108,16101975822362958828,17641126668975281057,7722267028420157184,7714096269906550799,12744910899572178239,17420432921632378358,16072785183704549917,69174535955282609,5408752928982772655,8867012278182957062,16102934894418719712,16167111156222138288,13600801927742026931,250982158377411575,2158927050715396875,16167061176344345469,17300593294249685076,1966666430540355597,10660164218797343712,992]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_9 : List (List Nat) := [[w0,w253,w2,w4,w18,w56],[w222,w0,w2,w4,w18,w56],[w0,w53,w4,w18,w67,w56],[w0,w53,w112,w2,w4,w18,w56],[w0,w53,w112,w4,w18,w56],[w61,w0,w53,w4,w18,w56],[w0,w53,w2,w18,w29,w56],[w0,w53,w2,w29,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_9 : LevelN true s38_T 6 s38_d_6_9 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 231 [3315281868228018246,16148530577478975927,4631497982278704625,12682613395338357604,10732782558283675314,2158491819789119968,5621385327425413277,216175818667007475,11493740606035589918,15122845315753876480,14492003870990184633,2159510106372323359,16068885117080363213,216189076674575825,230596243592513567,16144006832707403827,49733775796144820,12744910648048660703,584908506308222472,16162011701445455883,1005628529813687796,5407428196498190475,16068996362514842808,4158457477234292912,2157421619155427379,3973569268154621,184]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_10 : List (List Nat) := [[w77,w0,w53,w2,w18,w56],[w0,w53,w2,w4,w74,w56],[w138,w0,w53,w2,w4,w56],[w0,w2,w4,w74,w18,w67,w56],[w0,w2,w4,w18,w67,w56,w186],[w66,w0,w2,w4,w18,w67,w56],[w138,w0,w2,w4,w18,w67,w56],[w0,w2,w4,w18,w68,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_10 : LevelN true s38_T 6 s38_d_6_10 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 182 [576516856121860256,779258734516914955,16178021474477542155,2163750020697754870,75716295739181855,5111585692493482030,1080865694170603531,17429008557245668870,8290871866205932628,1367922754714722783,1915702396889419532,14217600182966427128,1130675632613486976,382538091719181560,67760822873405456,495923029310050076,5063826048932486963,3681725634272813535,1959260520216986371,3680199228332378923,16086327898735968433,71393]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_11 : List (List Nat) := [[w176,w54,w2,w4,w18,w56],[w54,w0,w2,w204,w18,w56],[w177,w54,w0,w2,w4,w18,w56],[w177,w0,w2,w4,w18,w56],[w54,w0,w2,w4,w18,w56,w216],[w173,w54,w0,w2,w4,w18,w56],[w54,w0,w2,w4,w18,w107,w56],[w0,w2,w4,w18,w107,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_11 : LevelN true s38_T 6 s38_d_6_11 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 226 [17277602126889405387,16108845901613605616,4752878833202558673,18077975645562962933,16131363887246196253,2157530787141120417,9507364757722495214,17428782063487517688,6476703309250659315,8897718120802137119,16095616531112626203,17924078076684007153,2159391599949791107,2159705764360063101,12731427630941670287,18355530648422911948,17784692178546634269,16088668485208497949,12682944807692423153,1165853624269715122,9197756396063547293,1059368317803740856,10593275477883891184,15018654143805645279,12971176153616752117,18224720993433022647,8083389244539854795,3310329283889470969,17356342955677507456,207129427562037021,13403521079280713672,8024763822414950583,5477185590137134583,2158366893093971414,16167159729913716600,16131944429939313777,12804492085033295618,77369735938911730,2158089395984265475,60383]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_12 : List (List Nat) := [[w54,w51,w0,w4,w18,w56],[w54,w0,w112,w2,w4,w18,w56],[w129,w54,w0,w2,w4,w18,w56],[w54,w0,w2,w18,w29,w56],[w54,w0,w2,w29,w56],[w54,w77,w0,w2,w18,w56],[w54,w0,w2,w4,w74,w18,w56],[w54,w0,w2,w4,w74,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_12 : LevelN true s38_T 6 s38_d_6_12 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 232 [14487511355617448671,18103324816026034655,15000912269242532587,3313507893005515979,850051041054470993,11599409165315006331,13230180691295013387,9225531048163408313,12807409594467561912,13384419774371474929,17503723047347665328,3508454042467276829,1359941382599209139,16118715093417426168,11173182125374487570,17886076137679212299,16136148913798057936,16841776915725284354,9275348279219564722,16072081223149369475,16225891873301695762,15536026692755700266,9225548774047087546,9453357841817546232,827390243921400543,17992126368391974667,3310184067433019421,5628926898992020498,17847959331144715260,544780491826233645,3311028495938690544,17663926656834666562,15465888645956185970,15964645734785974557,6663791715039]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_13 : List (List Nat) := [[w54,w0,w2,w4,w18,w56,w186],[w66,w54,w0,w2,w4,w18,w56],[w54,w138,w0,w2,w4,w18,w56],[w54,w138,w0,w2,w4,w56],[w0,w2,w288,w4,w18,w56],[w51,w0,w112,w4,w18,w56],[w171,w112,w2,w4,w18,w56],[w0,w112,w2,w150,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_13 : LevelN true s38_T 6 s38_d_6_13 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 212 [12831563524890243005,14931124775635595278,13817573481269737399,5728854769787187388,13554726633915735972,1138481699450109967,1359812277069461424,6985368621145874683,17730582801096634847,17730583969329598509,2512874516096512557,9724977431823977352,6987231329664235023,5063741647442802191,1166488447564767296,14844346725363200432,3314245664284156639,18099405052777193634,12839199311621240379,4296708058902428667,17562225813374116575,2512975804244352920,17915846863597284863,11086633226101448600,3312836887952154587,16092405562151484195,11021310072306400290,1962227083759188367,17668429767754592991,854872436796580653,270769250481439272]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_14 : List (List Nat) := [[w0,w253,w112,w2,w4,w18,w56],[w0,w112,w2,w4,w18,w103,w56],[w0,w2,w4,w18,w103,w56],[w177,w0,w112,w2,w4,w18,w56],[w131,w0,w112,w2,w4,w18,w56],[w131,w0,w2,w4,w18,w56],[w0,w112,w2,w18,w29,w56],[w77,w0,w112,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_14 : LevelN true s38_T 6 s38_d_6_14 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 237 [3314294333264051195,3687878349674974083,18312444900399046475,3312912315878947771,12695315155328884627,14696282754991641520,11758322914243792285,18003598968702761428,10158362361584467229,1989961212435106972,12806497598193196843,17366689317315803602,12948130610947289901,16135218985765482511,17366689314899885858,4254494948297741357,7146647180540769823,307377277054682655,30165108789395558,7060746335420422939,441258334094379248,11221578252072325855,795917858025158571,2160514921216734607,144924167411597321,12845074464788646667,18238997998240804336,595651562541461515,3311626626734439296,3652896602530188132,4268017347721829227,13484672268419968407,3665648630987550905,576601526302158334]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_15 : List (List Nat) := [[w0,w112,w2,w4,w74,w18,w56],[w138,w0,w112,w2,w4,w18,w56],[w0,w2,w4,w265,w18,w56],[w0,w2,w4,w265,w56],[w266,w0,w2,w4,w18,w56],[w266,w0,w2,w4,w56],[w0,w2,w4,w18,w226,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_15 : LevelN true s38_T 6 s38_d_6_15 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 266 [12900333481077837692,12719060294579707662,4251399211094959024,301162557303692299,315361943931187200,50085718168374047,1945558406491341360,794885450223759403,2238766181906252298,17817049031170886203,2233981107291496369,9573517168417323,189154071272980513,12682432002616747566,4340908975025291697,1055790117960707,4326282521033638851,595283549620520160,4336404281541918979,271283090775347516,11601311990917243840,4631389490020745276,3310194799860008454,12694269661734289520,38119604662]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_16 : List (List Nat) := [[w0,w2,w4,w227,w18,w56],[w129,w0,w2,w18,w29,w56],[w0,w2,w4,w18,w207,w56],[w0,w289,w2,w4,w18,w56],[w61,w0,w2,w4,w74,w18,w56],[w138,w61,w0,w2,w4,w18,w56],[w108,w0,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_16 : LevelN true s38_T 6 s38_d_6_16 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 237 [17429007550585914361,7002516908687940125,16148502773018336000,16195490285391362748,41708808321807027,36032304713305069,2158121467070316730,6873817040741621637,1225878026171315310,3508507325883003360,7713306182489420216,15943551664522334387,230915463590096901,12684021869985857838,16144006090487366065,17299962452342771955,16074070409632334893,57580234259041858,15289140257679522945,7714914458528456704,3545207094480417131,10877123415587549971,2158879928481684765,17516490025526702905,3310236844673811501,58471455317781]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_17 : List (List Nat) := [[w0,w2,w74,w18,w29,w56],[w0,w2,w18,w29,w56,w186],[w66,w0,w2,w18,w29,w56],[w138,w0,w2,w18,w29,w56],[w0,w2,w18,w110,w56],[w0,w2,w269,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_17 : LevelN true s38_T 6 s38_d_6_17 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 253 [12720432475255898335,19472317608996986,91118552748767,420240851209289762,12730269437532177103,3310518321341255434,11532320068602818645,1945683879194391520,12330300183494197680,599786926009417899,4606338865982361344,11614206058967343615,11201825151600424015,16176965243198221056,17294304922652750257,18091768042002307853,68081880306736896,18296733265640631792,17867220081216782295,12745046036128525069,16089424128566689038,13920046665766471057,16082559134432301791,7218695445305932626,13596612469249466112,16068972310618552065,4238198251442321746,2160279569669205421,7740300921660157190,2461817674295022355,12257578643395203807,44704186]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_18 : List (List Nat) := [[w0,w2,w18,w184,w56],[w77,w0,w2,w74,w18,w56],[w138,w77,w0,w2,w18,w56],[w2,w4,w74,w18,w234,w56],[w0,w2,w4,w74,w18,w261,w56],[w149,w0,w2,w4,w74,w18,w56],[w149,w0,w2,w4,w18,w56],[w0,w2,w74,w18,w195,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_18 : LevelN true s38_T 6 s38_d_6_18 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 239 [3457915896919359439,18226456780621232636,9784530924712159,3035691328461614127,563940782252842,1946416101483092898,8071024595077083568,779258734517899152,9815344146151486,8070927377157008238,9236933347701883053,10384174980933821152,16077288969044099167,16137855348769683137,17393710254909292642,54288417792479376,1008615961399819358,8290871827443448839,104444331666386695,7124413165691860783,28221589602854770,1977844065015881499,17824403909732515867,16098431291642470165,16442070711972952001,13898078960676524767,13897834954874738416,2512727281076026880,123567537909608694,126]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_19 : List (List Nat) := [[w138,w0,w2,w4,w74,w18],[w0,w2,w4,w74,w18,w186],[w0,w128,w2,w4,w18,w56],[w0,w128,w4,w18,w56],[w193,w0,w4,w18,w56],[w0,w156,w2,w4,w18,w56],[w66,w138,w0,w2,w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_19 : LevelN true s38_T 6 s38_d_6_19 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 234 [12618528974549574624,16205914353966186955,460175981688921587,11261078104359476320,14538853109275598654,13164787395546775593,70666410377550626,2511915620809702092,145807195510796330,16081963041395236640,7052527110876604770,11717241003143973317,3312625136156683762,3054898439679647926,3391773477997380256,734388749279097149,18243812197450911763,3446081453873391133,3027158611728199693,3311382029800581632,155803125389694150,12838472998770831792,18212574145081508273,3325999443047808029,28140479801646848,6467669316063]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_20 : List (List Nat) := [[w235,w138,w2,w4,w18,w56],[w177,w138,w0,w2,w4,w18,w56],[w263,w138,w0,w2,w4,w18,w56],[w0,w264,w2,w4,w18,w56],[w200,w138,w0,w2,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_20 : LevelN true s38_T 6 s38_d_6_20 := levelStep_fast (nl := 424) (nx := s38_x_5) (decHints s38_P 116 [14486899550423113756,3310416403435216651,4752705102252998663,16069618485178528480,2017889442653407010,7124671731980059359,14685869048504168463,7934776582147731905,315393811036370607,3318536267086717028,122072207729892331,14258459152342966110,17438501748441291521,3174459121804898304,16176955347586643200,2512777727366139378,7688]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_6 : List (List Nat) := ((((s38_d_6_0 ++ s38_d_6_1) ++ (s38_d_6_2 ++ (s38_d_6_3 ++ s38_d_6_4))) ++ ((s38_d_6_5 ++ s38_d_6_6) ++ (s38_d_6_7 ++ (s38_d_6_8 ++ s38_d_6_9)))) ++ (((s38_d_6_10 ++ s38_d_6_11) ++ (s38_d_6_12 ++ (s38_d_6_13 ++ s38_d_6_14))) ++ ((s38_d_6_15 ++ (s38_d_6_16 ++ s38_d_6_17)) ++ (s38_d_6_18 ++ (s38_d_6_19 ++ s38_d_6_20)))))
set_option maxRecDepth 16384 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s38_l_6_0 s38_l_6_1) (LevelN_append s38_l_6_2 (LevelN_append s38_l_6_3 s38_l_6_4))) (LevelN_append (LevelN_append s38_l_6_5 s38_l_6_6) (LevelN_append s38_l_6_7 (LevelN_append s38_l_6_8 s38_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s38_l_6_10 s38_l_6_11) (LevelN_append s38_l_6_12 (LevelN_append s38_l_6_13 s38_l_6_14))) (LevelN_append (LevelN_append s38_l_6_15 (LevelN_append s38_l_6_16 s38_l_6_17)) (LevelN_append s38_l_6_18 (LevelN_append s38_l_6_19 s38_l_6_20)))))
def s38_x_6 := toC16 s38_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_6 : 145 = s38_d_6.length := by decide +kernel
def s38_d_7_0 : List (List Nat) := [[w48,w2,w4,w18,w56],[w2,w4,w18,w25,w56],[w162,w2,w4,w18,w56],[w0,w2,w1,w18,w56],[w0,w53,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_0 : LevelN true s38_T 7 s38_d_7_0 := levelStep_fast (nl := 145) (nx := s38_x_6) (decHints s38_P 254 [4197177055548163686,12894829351898670323,16355331340309361139,17554180116006804723,3419629732885376924,17595298259389692083,16491352754958983109,13312270774798629105,13791833708938655224,16440095869122889968,7378096976386340598,4600691880642952509,16109132776061484017,15273236161846637523,17031290038824877858,17031290038824357723,16135275918963838811,17031290038824318144,10732961854439735131,1111000370667260403,13424967665942728945,18108823404397924598,13028056180054990726,1292848976095158116,1292566403260424011,5054111656752175,12739350682974875935,13164040362663056369,5696120249864918004,3620670613108163084,4896327536872079179,17310133826902445872,10661340144071163795,13804641205327991792,1507534335749]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_1 : List (List Nat) := [[w0,w2,w4,w18,w67,w56],[w54,w0,w2,w4,w18,w56],[w51,w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_1 : LevelN true s38_T 7 s38_d_7_1 := levelStep_fast (nl := 145) (nx := s38_x_6) (decHints s38_P 256 [2165323172096978444,14137938739968368838,4554037606162363104,9300798806806434623,1229261357587116299,3510582510064087835,4571126087816770507,13145088889678075039,17527847796286147404,13087408778749484867,2004374198407860470,2783053010451575579,3399878562136665551,12952175282901740731,4554261891135393591,12905050601527647796,17850473592157884663,1115715118009355984,5184873764921273597,4630888299139559503,12685568567957741791,12804603110999110417,6336599998327812865,9311296759613055199,12661322772199632920,17897024315994464012,9165723749680615755,220878705034354480,128861077553]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_2 : List (List Nat) := [[w0,w112,w2,w4,w18,w56],[w0,w2,w4,w18,w56,w287],[w129,w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_2 : LevelN true s38_T 7 s38_d_7_2 := levelStep_fast (nl := 145) (nx := s38_x_6) (decHints s38_P 280 [13131176783444309563,13814440972010291023,4322114217620668339,4322167074571653115,2515541539367076063,1222366108220240818,11464787796233206815,7203647843211396348,11471709710016590303,6861920011525503792,2250448660513251122,2250605727401600508,1509312116043168556,12613043942128163132,8858582923914042103,4775978757781611458,1297654631373607706,11529954098463908626,7755674006945143714,2357619733099974898,17726766937448902688,13975274796636979872,12873170171790008752,1125620693686419889,18024243603606313250,2452662788140606112,3470628721733013248,15560502076829204863,32996623294506]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_3 : List (List Nat) := [[w61,w0,w2,w4,w18,w56],[w0,w2,w18,w29,w56],[w77,w0,w2,w18,w56],[w0,w2,w4,w74,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_3 : LevelN true s38_T 7 s38_d_7_3 := levelStep_fast (nl := 145) (nx := s38_x_6) (decHints s38_P 283 [2406674052749184097,1111036069005079314,17524019750662904593,14707845558391005981,6673964991148248083,3539705939223759308,2455362378873647889,829087946338173219,13240828761465826943,13789929270048111034,12365665886961143289,9582175368782077851,835965833313648463,2157522649007698191,1016419162986536724,17370291341766492031,13504906559319141146,2382240560102223291,1954860667707978347,18139052035744443662,10091998178640113138,18139052035744443835,2827992203290591062,17503173496319570098,14176193067104500931,14393714948440489063,1116118084474403847,5696122102471423731,7999252480551762684,33196695372158716,1101401357805096575,17323942301543635825,1006286995544047408,5695662784540442827,5693115459966864882,2]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_4 : List (List Nat) := [[w0,w2,w4,w18,w56,w186],[w66,w0,w2,w4,w18,w56],[w138,w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_4 : LevelN true s38_T 7 s38_d_7_4 := levelStep_fast (nl := 145) (nx := s38_x_6) (decHints s38_P 280 [13621908645185793725,13619093892813806735,4777147142537833426,315062789903961898,2315109634843746306,3027158436140544562,1947437519460772352,2314891504596756154,1107932851801427440,2334748049177330728,17776448457728466994,559011166465470480,18090820043958975442,1083873239797026688,1130668149386970872,189862510969548811,1797501400839093871,12610644116888526890,18141632250232380453,7203597623813764381,16076906317808258864,2157241173774809792,17347056640055012277,13964476899806444580,2024081885107073787,13837803394553200863,13839326290955265019,360128635235732977,67566020340943775,1004796037081189055,17302870382523580588,602]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7 : List (List Nat) := ((s38_d_7_0 ++ s38_d_7_1) ++ (s38_d_7_2 ++ (s38_d_7_3 ++ s38_d_7_4)))
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := (LevelN_append (LevelN_append s38_l_7_0 s38_l_7_1) (LevelN_append s38_l_7_2 (LevelN_append s38_l_7_3 s38_l_7_4)))
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 18 = s38_d_7.length := rfl
def s38_d_8 : List (List Nat) := [[w0,w2,w4,w18,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_8 : LevelN true s38_T 8 s38_d_8 := levelStep_fast (nl := 18) (nx := s38_x_7) (decHints s38_P 32 [17719030051878859494,12894053922932202340,18176513794617048863,6781069677586501489,761062141955600447]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 9 := lowSearch s38_B s38_l_8 (by decide +kernel)

def stop_T : Nat := 72038825204572384
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,20,28),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,2,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1080880403494997760,6,[4,1,5,0],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4278255360,6,[4,1,2,0],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71776119077928960,4,[0,2,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (858993459,7,[3,2,4,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (723401728380766730,4,[3,4,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[3,2,5,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829382473034410,6,[3,4,2,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,4,0,1],false) := mkSlice (w := 36) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757170082422194176,6,[3,2,5,0],false) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,5,[4,3,0,1],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (67555025218437360,5,[0,4,5,1],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689292520605548544,6,[3,2,5,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,2,5,1,0],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (361700864190383365,4,[3,4,1,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297641735351828480,3,[5,3,2],true) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1431655765,4,[3,4,1,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,9,[3,2,4,5,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14355442858917939,7,[2,5,0,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5787213827046133840,3,[3,4,1],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1085086035472220160,3,[3,5,0],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17361641481138401520,6,[3,4,5,0,1],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2459565876494606882,6,[3,4,2,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (71777214294589695,8,[1,0,4,2,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9838263505978427528,6,[3,4,2,5],false) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,0,2,5],false) := mkSlice (w := 10) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3472328296227680304,5,[3,4,5,0],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (868082074056920076,5,[3,4,0,5],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,1,4,0,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16711935,7,[1,0,4,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (47851476196393130,4,[2,4,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4222189076152335,5,[1,0,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (12273903644374837845,8,[0,4,1,2,5],false) := mkEqSlice (src := 0) (dst := 3) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (6148914689804861440,3,[3,4,1],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14757395258967641292,8,[3,4,0,2,5],false) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4294967295,9,[3,4,1,0,2],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(12249977906276641280,4,[4,2,5],false),(1080880403494997760,6,[4,1,5,0],false),(4278255360,6,[4,1,2,0],false),(71776119077928960,4,[0,2,5],false),(858993459,7,[3,2,4,0],false),(723401728380766730,4,[3,4,5],false),(18446462603027742720,6,[3,2,5,0],false),(12297829382473034410,6,[3,4,2,5],false),(17361641477096079360,4,[3,4,0,1],false),(14757170082422194176,6,[3,2,5,0],false),(4042322160,5,[4,3,0,1],false),(67555025218437360,5,[0,4,5,1],false),(3689292520605548544,6,[3,2,5,0],false),(18374966859414961920,7,[4,2,5,1,0],false),(361700864190383365,4,[3,4,1,5],false),(12297641735351828480,3,[5,3,2],true),(1431655765,4,[3,4,1,2],false),(3689348814741910323,9,[3,2,4,5,0],false),(14355442858917939,7,[2,5,0,4],false),(5787213827046133840,3,[3,4,1],false),(1085086035472220160,3,[3,5,0],false),(17361641481138401520,6,[3,4,5,0,1],false),(2459565876494606882,6,[3,4,2,5],false),(71777214294589695,8,[1,0,4,2,5],false),(9838263505978427528,6,[3,4,2,5],false),(14699973487531969536,5,[4,0,2,5],false),(3472328296227680304,5,[3,4,5,0],false),(868082074056920076,5,[3,4,0,5],false),(1085102592571150095,8,[3,1,4,0,5],false),(16711935,7,[1,0,4,2],false),(47851476196393130,4,[2,4,5],false),(4222189076152335,5,[1,0,4,5],false),(12273903644374837845,8,[0,4,1,2,5],false),(6148914689804861440,3,[3,4,1],false),(14757395258967641292,8,[3,4,0,2,5],false),(4294967295,9,[3,4,1,0,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,1,3),(2,4,0)]),(2,[(1,1,3),(2,4,0)]),(3,[(1,1,2),(2,0,2)]),(0,[]),(3,[(2,0,2)]),(4,[(3,1,3),(0,0,2)]),(5,[]),(6,[(1,1,2),(3,2,3)]),(5,[(3,0,1)]),(7,[(3,0,1)]),(1,[(1,1,3)]),(7,[(3,0,1),(1,2,3)]),(4,[(3,0,2),(3,2,3)]),(3,[(1,1,2)]),(4,[]),(8,[(1,2,3)]),(9,[(3,2,3),(1,1,2)]),(4,[(3,0,2),(0,1,3)]),(10,[(1,2,3)]),(4,[(3,1,2),(0,4,3)]),(11,[(2,1,2),(1,1,3)]),(12,[]),(12,[(0,1,3)]),(1,[]),(4,[(0,1,2),(3,4,3)]),(6,[(3,2,3)]),(6,[(3,1,3)]),(13,[(1,3,4)]),(1,[(2,1,3)]),(14,[]),(4,[(0,0,2),(0,2,3)]),(15,[]),(9,[(3,1,3)]),(16,[]),(1,[(1,1,3),(0,0,3)]),(12,[(0,0,3)]),(6,[(1,2,3)]),(3,[]),(6,[(1,1,2)]),(6,[(2,1,2)]),(17,[]),(9,[(1,0,1)]),(9,[(1,2,3)]),(18,[(3,0,3),(3,4,2)]),(19,[]),(9,[(3,2,3)]),(9,[(1,1,2)]),(20,[]),(21,[(1,3,4)]),(22,[(3,0,1),(1,2,3)]),(2,[]),(2,[(1,2,3),(0,4,0)]),(13,[]),(23,[(3,2,4)]),(24,[(3,0,1)]),(9,[]),(17,[(3,0,2)]),(11,[(1,1,3)]),(23,[]),(18,[(3,0,2),(3,4,3)]),(25,[]),(26,[]),(23,[(1,0,2)]),(13,[(1,0,3)]),(10,[(1,0,3)]),(5,[(0,0,1)]),(2,[(0,0,3),(1,4,1)]),(25,[(1,2,3)]),(27,[]),(22,[(0,0,1)]),(1,[(0,0,3),(3,0,1)]),(8,[]),(4,[(0,1,3),(3,4,2)]),(18,[(2,0,1)]),(2,[(1,0,1),(2,4,3)]),(18,[(0,0,2),(0,4,3)]),(23,[(2,1,4),(1,5,2)]),(9,[(0,1,3)]),(17,[(3,1,2),(3,5,4)]),(9,[(1,1,3)]),(23,[(1,0,1)]),(12,[(3,1,3)]),(28,[(1,1,3),(0,2,3)]),(23,[(1,0,1),(0,1,2)]),(17,[(3,1,4),(0,0,2)]),(7,[]),(28,[(0,0,2),(2,1,3)]),(18,[(3,0,2)]),(2,[(1,1,3)]),(29,[(1,0,1),(2,1,3)]),(7,[(0,0,1)]),(28,[(1,1,3),(0,0,2)]),(9,[(0,0,3)]),(9,[(3,0,3)]),(30,[]),(18,[]),(12,[(1,1,3)]),(12,[(1,0,3)]),(9,[(2,0,3)]),(29,[(1,0,1),(0,1,2)]),(12,[(1,0,1)]),(13,[(2,3,4)]),(31,[(1,0,1)]),(17,[(3,1,2),(0,5,4)]),(28,[(1,1,3),(2,5,2)]),(23,[(1,1,3),(0,5,2)]),(24,[(0,0,1)]),(29,[(1,1,3),(0,4,2)]),(22,[(3,0,1)]),(28,[(3,0,2),(0,2,3)]),(21,[(3,0,1)]),(17,[(3,1,4),(3,5,2)]),(23,[(0,1,2),(2,5,3)]),(28,[(3,0,2),(3,2,3)]),(10,[(2,0,1)]),(11,[]),(28,[(3,0,2),(2,2,3)]),(28,[]),(24,[(0,1,2)]),(22,[(0,1,2)]),(28,[(3,0,2),(1,1,2)]),(28,[(2,2,3),(1,1,2)]),(28,[(2,2,3),(0,0,2)]),(29,[(2,1,3),(3,4,2)]),(1,[(1,0,1),(2,4,3)]),(28,[(0,0,2),(1,1,2)]),(17,[(1,1,4),(0,0,2)]),(23,[(2,1,3),(1,0,2)]),(29,[(1,0,2),(2,1,3)]),(17,[(3,0,2),(3,1,4)]),(23,[(3,1,2),(2,1,2)]),(23,[(1,1,2),(0,1,2)]),(32,[(0,0,1)]),(13,[(0,0,4)]),(2,[(0,0,3)]),(13,[(1,0,4)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(29,[(3,1,2),(1,0,2)]),(13,[(3,0,3)]),(23,[(1,0,2),(2,5,1)]),(29,[(1,0,2),(2,4,1)]),(17,[(0,1,2),(0,5,4)]),(23,[(0,1,2),(1,5,0)]),(4,[(0,2,3)]),(28,[(0,2,3),(1,5,1)]),(29,[(0,1,2),(1,4,0)]),(33,[]),(34,[(2,3,4),(2,1,2)]),(12,[(2,1,2)]),(9,[(2,1,2)]),(28,[(0,2,3),(3,5,4)]),(28,[(0,0,2),(0,2,3)]),(1,[(0,0,3)]),(22,[(2,1,2)]),(24,[(2,1,2)]),(23,[(1,0,2),(0,1,2)]),(31,[(1,0,2)]),(17,[(1,0,1),(2,2,4)]),(29,[(1,0,2),(0,1,2)]),(17,[(3,0,2),(0,2,4)]),(12,[(2,0,3)]),(18,[(2,2,3)]),(1,[(2,0,3)]),(2,[(2,0,3)]),(28,[(2,2,3),(3,2,3)]),(17,[(0,1,4),(3,5,2)]),(4,[(3,0,2),(2,2,3)]),(24,[(1,0,2)]),(29,[(1,0,2),(0,1,3)]),(29,[(0,2,3),(1,0,2)]),(18,[(0,0,2),(3,4,3)]),(31,[]),(18,[(0,0,3),(3,4,2)]),(1,[(3,0,3)]),(10,[]),(1,[(3,0,3),(1,4,1)]),(23,[(2,2,3),(3,5,1)]),(29,[(2,2,3),(3,4,1)]),(23,[(1,1,2)]),(23,[(2,1,2)]),(2,[(2,1,3)]),(17,[(0,1,4)]),(35,[(1,2,3),(2,3,4)]),(28,[(1,1,3)]),(35,[(1,2,3),(0,1,3)]),(35,[(1,2,3),(2,1,3)]),(4,[(3,2,3)]),(35,[(1,2,3),(2,5,1)]),(23,[(1,0,1),(2,2,3)]),(35,[(1,2,3),(2,1,4)]),(4,[(0,0,2)]),(35,[(1,2,3),(0,0,1)]),(35,[(3,0,1),(1,2,3)]),(24,[]),(22,[]),(35,[(1,3,4),(0,5,1)]),(28,[(0,2,3)]),(28,[(0,0,2)]),(23,[(1,1,3)]),(29,[(1,1,3)]),(17,[(3,0,2),(1,1,4)]),(35,[(3,0,1),(1,3,4)]),(28,[(1,2,3)]),(28,[(2,2,3)]),(35,[(2,3,4),(3,5,1)]),(35,[(1,1,2),(2,3,4)]),(28,[(1,1,2)]),(29,[(2,1,3)]),(35,[(3,0,1),(2,3,4)]),(23,[(0,1,2)]),(23,[(3,1,2)]),(17,[(3,0,4),(3,5,2)]),(29,[(1,0,2)]),(22,[(1,1,2)]),(17,[(0,2,4),(1,5,0)]),(22,[(1,0,1)]),(17,[(3,0,2),(0,5,4)]),(18,[(0,2,3)]),(28,[(1,1,2),(0,2,3)]),(35,[(1,1,2),(0,1,3)]),(34,[(1,0,3)]),(17,[(1,0,1),(0,2,4)]),(35,[(0,1,3),(2,1,4)]),(29,[(0,1,2)]),(35,[(3,0,1),(0,1,3)]),(29,[(1,1,2)]),(28,[(3,2,3)]),(29,[(2,1,2)]),(35,[(2,1,3),(2,1,4)]),(29,[(3,1,2)]),(35,[(3,0,1),(2,1,3)]),(35,[(1,1,2),(2,5,3)]),(28,[(2,1,2)]),(35,[(1,1,2),(2,1,4)]),(4,[(3,0,2)]),(35,[(3,0,1),(1,1,2)]),(17,[(1,0,1),(0,5,4)]),(17,[(1,0,1),(0,5,2)]),(35,[(1,1,4),(0,5,3)]),(35,[(2,1,4),(3,5,3)]),(29,[(2,2,3)]),(35,[(3,0,1),(2,1,4)]),(35,[(1,2,3)]),(34,[]),(35,[(1,3,4)]),(17,[(3,1,4)]),(35,[(2,3,4)]),(17,[(0,2,4)]),(35,[(0,1,3)]),(35,[(1,1,3)]),(35,[(3,1,3)]),(35,[(2,1,3)]),(35,[(1,1,2)]),(35,[(1,1,4)]),(17,[(3,1,2)]),(35,[(2,1,4)]),(35,[(0,0,1)]),(35,[(3,0,1)]),(35,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,13,14,15,17,19,20,22,25,27,33,34,41,42,43,45,46,48,49,51,52,53],[1,2,3,4,8,9,10,11,12,16,18,21,23,24,26,28,29,30,32,36,40,44,56,57,58,59,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,8192,16384,32768,131072,524288,1048576,4194304,33554432,134217728,8589934592,17179869184,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,281474976710656,562949953421312,2251799813685248,4503599627370496,9007199254740992]
def stop_QM : List Nat := [2,4,8,16,256,512,1024,2048,4096,65536,262144,2097152,8388608,16777216,67108864,268435456,536870912,1073741824,4294967296,68719476736,1099511627776,17592186044416,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 261 261 268435455 24 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[22,56,24,53,55,4,51,59,33,30,10,118,116,28,111,38],[2,15,11,41,1,32,9,63,64,27,57,195,97,23,58,107],[134,7,34,115,121,135,110,85,86,96,60,78,88,165,154,80],[101,5,132,176,211,13,81,31,114,145,181,8,47,89,127,83],[128,199,178,117,212,155,19,169,131,6,17,82,102,214,62,106],[164,12,42,75,91,245,29,84,109,262,35,48,142,3,39,95],[137,180,49,79,173,185,210,226,168,186,261,264,268,98,136,163],[0,265,26,65,70,141,160,179,198,266,288,61,94,108,129,192],[263,14,36,287,203,243,270,271,273,276,119,133,157,196,232,267],[269,274,275,300,302,113,124,126,182,200,208,225,244,250,37,45],[293,299,307,90,105,112,144,158,188,205,237,260,272,277,278,279],[40,44,292,66,296,301,303,304,72,306,314,317,100,319,189,206],[227,231,252,281,282,284,46,289,290,291,294,297,298,305,308,310],[311,315,316,92,104,147,148,153,333,175,191,193,194,204,221,228],[241,248,253,257,258,259,16,280,283,285,286,295,309,312,313,93],[322,325,326,329,331,332,334,187,197,229,235,242,249,251,254,103],[130,138,139,156,318,321,323,324,327,328,330]]
def stop_d_2 : List (List Nat) := [[w290,w291,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w293,w294,w295,w292],[w290,w4,w291,w296],[w294,w297,w291,w292],[w298,w290,w4,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [22547726127]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w294,w17,w18,w299,w292],[w293,w294,w138,w17,w292],[w293,w294,w300,w0,w292],[w293,w294,w138,w4,w301],[w293,w294,w138,w9,w292],[w293,w294,w0,w302,w292],[w293,w294,w138,w303,w292],[w298,w293,w294,w138,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 7 [4565281083995393691,5]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w293,w294,w300,w4,w292],[w293,w294,w300,w292],[w304,w293,w294,w138,w292],[w294,w297,w4,w291,w296],[w293,w294,w138,w291,w292],[w298,w294,w297,w4,w296],[w293,w294,w138,w305,w292],[w293,w294,w4,w302,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 16 [2518127211071074863,5756151944400011055,1477004629071093]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w293,w294,w138,w306,w292],[w293,w294,w302,w292],[w307,w18,w56,w308,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 10 [6048949287082143579,24523301423]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 19 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w294,w0,w4,w18,w309,w296],[w298,w294,w138,w0,w4,w296],[w294,w17,w4,w18,w299,w296],[w293,w294,w17,w18,w56,w292],[w293,w294,w138,w17,w4,w296],[w294,w138,w17,w0,w296,w292],[w310,w0,w36,w4,w56,w296],[w293,w138,w17,w36,w56,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 21 [17508233999610238677,16283813068518985580,3975264658913979]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w78,w311,w312,w18,w56,w296],[w78,w36,w312,w18,w313,w296],[w293,w294,w300,w0,w4,w296],[w294,w138,w0,w4,w291,w296],[w293,w294,w138,w9,w4,w296],[w293,w294,w138,w0,w4,w292],[w293,w294,w138,w0,w292],[w293,w294,w300,w4,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 50 [4565247001120558933,18311462320169662902,13093459018804550241,6557515633464293817,6909633321631682221,16531990074573677044,13095147595212707537,5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w304,w293,w294,w138,w4,w296],[w293,w294,w138,w4,w291,w296],[w298,w293,w294,w138,w4,w296],[w293,w294,w138,w305,w4,w296],[w293,w294,w138,w4,w292],[w293,w294,w138,w292],[w294,w0,w4,w302,w296,w292],[w294,w138,w303,w0,w4,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 61 [12488226664146531693,6602628235949075803,14192449220370945887,6557516654213070159,6583107012218970127,6583045499871235757,1438372061707090767,12817261423028974207,25712896788394725]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w294,w0,w302,w296,w292],[w294,w138,w303,w0,w296,w292],[w298,w294,w138,w0,w296,w292],[w293,w314,w18,w56,w292],[w315,w138,w0,w2,w56,w292],[w316,w0,w317,w18,w56,w292],[w316,w0,w18,w56,w287,w292],[w316,w138,w0,w2,w56,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 36 [6582888699299817039,12892035859682278975,1439948698540177845,17365615983924833131,17364489422899621903,4687683227298627343]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w138,w0,w318,w56,w296,w292],[w319,w0,w318,w18,w56,w292],[w319,w0,w4,w318,w74,w296],[w138,w0,w56,w287,w320,w292],[w138,w0,w4,w56,w321,w296],[w138,w17,w0,w56,w322,w296],[w0,w323,w312,w18,w56,w296],[w0,w324,w312,w18,w313,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 4 [494849849858265311]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w78,w0,w4,w325,w74,w296],[w326,w327,w78,w0,w4,w296],[w138,w328,w78,w0,w4,w296],[w138,w327,w78,w329,w4,w296],[w330,w78,w0,w4,w74,w296],[w331,w307,w18,w56,w296,w292],[w331,w0,w18,w56,w332,w292],[w331,w333,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 5 [2884288]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w138,w0,w334,w4,w56,w296],[w138,w331,w303,w4,w56,w296],[w331,w0,w302,w56,w296,w292],[w138,w0,w334,w56,w296,w292],[w138,w331,w303,w56,w296,w292],[w307,w4,w18,w56,w308,w296],[w293,w307,w18,w56,w287,w292],[w335,w138,w0,w2,w56,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 4 [137695327359]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w293,w138,w307,w2,w56,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 1 [3855]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 57 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w298,w294,w0,w4,w18,w56,w296],[w293,w294,w17,w4,w18,w56,w296],[w294,w17,w0,w18,w56,w296,w292],[w294,w138,w17,w0,w4,w296],[w298,w138,w0,w36,w4,w56,w296],[w293,w138,w17,w36,w4,w56,w296],[w138,w17,w0,w36,w56,w296,w292],[w78,w36,w312,w18,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 71 [16212728889947525343,17781706233496010271,17298163870241614963,16424697826551795680,11738047139332949483,11194789769961450139,3118172912526553578,7204554020716941535,11402854749137137983,12437379929439]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w78,w336,w4,w18,w56,w296],[w78,w337,w4,w18,w56,w296],[w138,w338,w0,w4,w296],[w294,w138,w4,w296,w339],[w293,w294,w138,w0,w4,w296],[w293,w294,w138,w4,w296],[w294,w138,w0,w4,w296,w292],[w294,w138,w0,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 236 [10934750325745888000,8935308557406240904,6177220152169660191,6176094382549015374,17669579631119539099,16516655770773429814,15034619650184519333,12818734774219731962,4587650565151890341,15345358597041859927,17705443639007273978,8356216965879782261,2879406943061259693,4565430305921954687,6175875840710276535,17706059226831762779,3673487809686952856,410724333803220891,13086145405453796143,4567206051802225497,17910634736547903934,13381798584733792936,2210523266537863605,16551625124935299887,13381090598974324976,13382927576997411253,6623376379968076213,18424045313111580462,16060526382945]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w340,w294,w138,w0,w296],[w341,w0,w4,w18,w56,w296],[w314,w4,w18,w56,w296,w339],[w293,w0,w314,w4,w18,w56,w296],[w293,w314,w4,w18,w56,w296],[w0,w314,w4,w18,w56,w296,w342],[w0,w314,w18,w56,w296,w292],[w138,w0,w2,w343,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 96 [16922756634493304475,13108203790589188081,8210069951910294501,12258331029011127125,1111279365954915087,7812452300814202571,14667958707534869615,18392613995545339590,17777602805049790384,1100843203750334224,17307246462275417083,13380492533435408653,8282417755252028153,3521723722047795471,287997464418]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w138,w0,w2,w4,w56,w296,w344],[w315,w138,w0,w2,w4,w56,w296],[w78,w0,w2,w4,w345,w74,w296],[w138,w78,w0,w2,w4,w345,w296],[w0,w2,w4,w345,w346,w18,w296],[w0,w345,w317,w18,w56,w296,w292],[w340,w0,w345,w317,w18,w56,w296],[w0,w4,w317,w18,w56,w296,w347]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 19 [8344202518152285683,18188870074104508680,79]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w316,w0,w4,w317,w18,w56,w296],[w0,w345,w18,w56,w287,w296,w292],[w0,w4,w18,w56,w287,w296,w347],[w316,w0,w4,w18,w56,w287,w296],[w138,w0,w2,w345,w56,w296,w292],[w138,w0,w2,w4,w56,w296,w347],[w316,w138,w0,w2,w4,w56,w296],[w0,w318,w18,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 35 [18283698109445672811,3999105282630172941,2234057544221208799,13526199414053848774,17888049489444398027,12303352]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w0,w4,w318,w74,w56,w296],[w138,w0,w4,w318,w56,w296],[w319,w0,w4,w318,w18,w56,w296],[w138,w0,w4,w56,w287,w296,w320],[w298,w138,w0,w4,w56,w287,w296],[w138,w17,w0,w56,w287,w296,w292],[w0,w324,w312,w18,w56,w296,w292],[w348,w0,w324,w18,w56,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 80 [14974414577846778880,16986447500732565491,6264523298509869247,864567345014373307,716313604862246415,15672340817331158543,10979720490048756218,16083495534155857113,17362625192372311104,1100841972405357854,16460391591118307568,61680]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w78,w0,w323,w4,w18,w56,w296],[w349,w78,w0,w324,w4,w56,w296],[w78,w0,w324,w4,w18,w313,w296],[w78,w0,w2,w312,w18,w313,w296],[w78,w0,w4,w325,w18,w56,w296],[w327,w78,w0,w4,w74,w287,w296],[w328,w78,w0,w4,w18,w56,w296],[w327,w78,w329,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 36 [5989511805610162352,13038800006303139935,12101957795516754859,18066946966354389931,900627204565416887]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w129,w138,w327,w78,w0,w4,w296],[w78,w0,w4,w18,w350,w56,w296],[w78,w0,w4,w18,w110,w287,w296],[w84,w78,w0,w4,w74,w287,w296],[w138,w351,w352,w78,w2,w4,w296],[w353,w162,w2,w4,w18,w56,w296],[w307,w2,w4,w346,w18,w56,w296],[w162,w307,w2,w18,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 24 [13023762288811178335,12871264670439436296,15560313658021901002,271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w331,w307,w4,w18,w56,w296],[w331,w0,w4,w18,w56,w296,w332],[w354,w331,w0,w4,w18,w56,w296],[w77,w331,w0,w18,w56,w296,w292],[w138,w331,w0,w4,w56,w296,w292],[w138,w331,w0,w56,w296,w292],[w340,w138,w331,w0,w56,w296],[w355,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 69 [3183038780063887339,6025722379311495023,16714581572686241611,13423525969758848879,6049811364415755259,1081133974057906991,68327012858256080,17734959785882808335,4674562625608298290,13499531222274784186,14127217535089487291]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w353,w0,w4,w18,w56,w287,w296],[w0,w4,w18,w56,w287,w296,w356],[w293,w307,w4,w18,w56,w287,w296],[w307,w0,w18,w56,w287,w296,w292],[w355,w0,w357,w4,w18,w56,w296],[w138,w0,w2,w4,w56,w296,w356],[w335,w138,w0,w2,w4,w56,w296],[w138,w307,w2,w4,w56,w296,w339]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 20 [69418420376655104,10045840265290793183,1260039004045535]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w293,w138,w307,w2,w4,w56,w296],[w138,w307,w0,w2,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 7 [646160637213314886]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 82 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w327,w0,w36,w4,w18,w56,w296],[w17,w78,w36,w4,w18,w56,w296],[w294,w17,w0,w4,w18,w56,w296],[w17,w0,w36,w4,w74,w56,w296],[w138,w17,w0,w36,w4,w56,w296],[w26,w78,w36,w4,w18,w56,w296],[w294,w26,w0,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 314 [3151760713261289689,17778377806174731563,10313227702231955457,9837004515292452552,13977669733545148539,15476825731279626069,12370116591722796748,14897548562472991611,13476682954818732279,13448010973393632944,846314807393692089,13776348925074848512,14896410792340138421,18353679995505730045,5827525224257256195,17870437054691398999,13604461946324156192,8039480046288090455,17901559058170322312,14220860548021200265,39031699289384892,12822328011176153019,13450813902806493114,17654116413538763774,6172817664335238475,14796511992056074240,14602265752439299929,12708067372637140375,13063717273553923156,385807315553835684,13068132980746401024,13093570892564638297,1987769]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w36,w4,w312,w18,w56,w296],[w78,w36,w4,w312,w18,w56,w296],[w327,w78,w36,w4,w18,w56,w296],[w78,w36,w4,w18,w358,w56,w296],[w359,w78,w36,w4,w18,w56,w296],[w78,w36,w4,w18,w29,w56,w296],[w294,w0,w4,w18,w29,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 278 [5551454773207309340,13030284949006819488,13266509457645194650,12879120722214311130,5578722673023822802,17504000881117109325,73417525291756529,17383698082658632129,14816848111441026880,9875620978180667819,11249804685719811423,1116927675463423688,2301889230914894516,9515961890368899231,17678224968094393336,1176874342690403853,1801192826993947920,48233510753099551,5716558819024133338,17388210505824280411,17437690752759481666,17853594486348032853,6173121814246203377,17633023097405239695,6057087465472480576,10330365843169722869,6146011634256784977,6150146541811901861,5412856940016809371,23007180032]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w294,w138,w0,w4,w18,w296],[w294,w138,w0,w4,w296],[w0,w36,w4,w18,w110,w56,w296],[w77,w307,w0,w36,w4,w18,w56,w296],[w307,w0,w36,w4,w18,w56,w296],[w77,w0,w314,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 202 [208606651844789504,12273903644296013056,16839774412090332581,6175936314696381872,11193039760488984581,11547134567498078645,17994807399740340827,5845491068602044277,1537171085917660581,13237404300093486357,17328480210289457922,16336982656040480905,15477084878123628211,12222502862770373360,12684313389128473088,979862963225085623,940574759937731597,8282930617289983791,12751712657405352859,12752803335530149679,1832809953071136785,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w314,w4,w18,w56,w296],[w0,w360,w4,w18,w56,w296],[w138,w0,w360,w4,w56,w296],[w0,w2,w4,w343,w74,w56,w296],[w138,w0,w2,w4,w343,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 246 [11208100969952233519,1642047732629335148,9870957206907326270,1621185482642809196,1081701256066564353,15778765481484347835,11218734822006026139,3137649029582272127,6044291269580708026,73712489398859098,17849931228538150481,2166762157944765216,2173850009357396779,6897874137351131825,16546804841431571034,2166764752641987857,5556897577532619643,5484330962980446236,16268161908018859280,4331479998960616640,17734133490408288847,4738436911950090020,147107801556284188,4754425696319681602,13554852036006059076,17796816906763356815,1852173]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w138,w17,w0,w361,w4,w56,w296],[w327,w0,w4,w18,w56,w287,w296],[w138,w327,w0,w2,w4,w56,w296],[w17,w0,w4,w345,w317,w18,w56,w296],[w17,w0,w4,w345,w18,w56,w287,w296],[w138,w17,w0,w2,w4,w345,w56,w296],[w78,w0,w2,w4,w345,w18,w56,w296],[w78,w0,w2,w4,w345,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 146 [13527440520955842171,4304099543521672127,13509527552392297147,14635761095528889323,8064606538771979227,4354113785569736378,17302696964544968767,12948149712729651365,7185711474395037631,13524798121517449720,18139301603407856587,18195062029670923057,110479480274292507,9868504228950835023,12698896958651349401,16137787900597660811,9947248]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w362,w0,w2,w4,w345,w18,w296],[w0,w4,w345,w317,w18,w56,w296],[w0,w4,w345,w18,w56,w287,w296],[w0,w2,w4,w345,w74,w56,w296],[w138,w0,w2,w4,w345,w56,w296],[w17,w78,w0,w2,w4,w74,w56,w296],[w138,w17,w78,w0,w2,w4,w56,w296],[w0,w4,w318,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 257 [13526716028901099672,12790519362123431947,10321269685059124155,5693957066465274109,17685486169808424896,5696684765028805507,4389673640061025983,14689576277326561167,13793287602958232380,2319292505682319344,18158937046125629376,18166439178139584528,8302305708598348028,17910752727984465980,13526839053588232373,18093246382188011563,13277318601215291423,8005700858216909299,14756190345425332326,17577550583253731363,12699794509717025240,13505375458261994427,4341113166507064299,4376158240732085435,14679144008455534687,14678296319114525631,16135249196768218038,18432512957215014256,259175485030275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w17,w0,w4,w74,w56,w287,w296],[w138,w17,w0,w4,w56,w287,w296],[w78,w0,w2,w4,w18,w363,w56,w296],[w78,w0,w2,w4,w18,w363,w296],[w362,w0,w2,w4,w18,w363,w296],[w0,w4,w18,w363,w364,w56,w296],[w0,w4,w18,w363,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 243 [17658556075167894623,17293838971598261072,3815481137006898055,5835644408091246095,17658493187250242831,13046864294324202320,3814811349027606782,12816880667415244251,16933793655398452430,12508183622156598251,12234526039927815295,5542782825549184698,9007567606119348543,6630970544630012236,3500200473863704825,5495223625188115339,10661357963002115525,4561122320866847916,6448085893058343833,10937342765709718725,1495560066058997007,3417372183910698069,15802246926678707221,13670875445323553612,13022192875399512573,14631268016328742132,17566787092901835968,15801728872778903420,16090195210152910411,17856609554519080064,8585879448444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w4,w18,w365,w56,w296],[w0,w324,w4,w312,w18,w56,w296],[w327,w0,w324,w4,w18,w56,w296],[w0,w324,w4,w18,w56,w296,w366],[w348,w0,w324,w4,w18,w56,w296],[w78,w0,w324,w4,w18,w29,w56,w296],[w78,w0,w324,w4,w18,w56,w296,w292],[w78,w0,w324,w18,w56,w296,w292]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 274 [5408501318831522863,5423161102983017652,13669748762480866379,17632917655038129341,17633878554996907858,13420528822236470179,13672282770640842980,17379252413771593908,15326083008268082962,348136185039335876,8020151910428426497,12379621339514452375,9286291648085809849,15608191599183715007,9001546673931786188,289332906516199561,15060330425894254324,8983462433665031902,17078780822258756523,356885444715977131,13515191910875631695,18221300131989215930,11524033320295796720,12366545444950433491,1006492323383302841,5264983639750995241,17319142808836706751,16103864088275259152,16055631174654477120,17855879306457046748,1138599339084446905,3673705278640472289,16217385228175471407,17370306773867407856,10913796824848]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w340,w78,w0,w324,w18,w56,w296],[w78,w0,w324,w4,w18,w56,w296,w367],[w77,w78,w0,w2,w312,w18,w56,w296],[w78,w0,w2,w312,w18,w56,w296,w292],[w78,w0,w2,w4,w18,w56,w296,w368],[w78,w0,w2,w4,w312,w74,w56,w296],[w138,w78,w0,w2,w4,w312,w56,w296],[w0,w4,w312,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 121 [17972685020872110825,14796873416652174349,15654792491491519981,17689954590819147676,6537444997918154665,15038017031012334239,17562236175314286324,14608184877633947923,291248058284950455,4380297940204636113,2574864663199204562,12329901445524400973,13598688602280995819,12808239281571937725,68291783817910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w138,w0,w2,w4,w312,w56,w296],[w307,w78,w2,w4,w18,w56,w296],[w327,w78,w0,w4,w18,w56,w287,w296],[w129,w327,w78,w0,w4,w18,w56,w296],[w327,w78,w0,w2,w4,w74,w56,w296],[w138,w327,w78,w0,w2,w4,w56,w296],[w352,w78,w2,w4,w18,w56,w296],[w359,w78,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 148 [5556383373338025021,2283882601451863068,5459402619073600540,12721276787564962850,13896138314946253011,14035886244668062610,18396972052099405762,11526961846358354747,9731701288204209398,9822070601354816427,3183903687054704671,10343576130397617921,4925901227285852208,4941352346300709120,14361887593278057644,2255137505597119669,89949]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w78,w0,w4,w18,w29,w56,w287,w296],[w78,w0,w4,w74,w287,w296],[w369,w78,w0,w2,w4,w18,w56,w296],[w78,w0,w2,w4,w18,w110,w56,w296],[w77,w78,w370,w2,w4,w18,w56,w296],[w77,w307,w78,w2,w4,w18,w56,w296],[w138,w78,w0,w371,w2,w4,w56,w296],[w138,w78,w372,w2,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 149 [17724213179069611119,18064010531920056085,13668811126942182391,12748353177314213636,14180345090719528138,12343401163931719156,16162035814179253068,17299998307387702481,16147081081651927565,4842994502036532017,13096512728017225503,4268076797044993091,9008878499729714189,12970707835297262659,16705776075350553652,4801082686531356096,15294229424382855876,741624999238]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w138,w352,w78,w0,w2,w4,w56,w296],[w138,w352,w78,w2,w4,w56,w296],[w138,w0,w2,w4,w373,w56,w296],[w162,w0,w2,w4,w18,w110,w56,w296],[w77,w162,w307,w2,w4,w18,w56,w296],[w162,w307,w2,w4,w18,w56,w296],[w162,w352,w2,w4,w18,w56,w296],[w138,w162,w352,w2,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 196 [6070645589828650036,15480051004636181573,5841541481264117190,12413175067476553732,12415137146901843884,17526659240474835116,18087021547415215953,10104820018533048241,13102976175678325288,14988362139834725409,14952297298233897906,18266367626524672219,17492755020722015648,4845665128397463500,5841542745474417476,5138375372985663556,8429911040166478659,1230963559043970036,203461151290347765]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w77,w331,w0,w4,w18,w56,w296],[w331,w0,w4,w74,w56,w296],[w138,w331,w0,w4,w56,w296],[w21,w0,w4,w18,w56,w287,w296],[w0,w4,w18,w110,w56,w287,w296],[w307,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 256 [12017512149441839866,7779616717288163018,13822374893566905088,17294028444286311671,6421949584722914540,17717244024339036447,2258871399853716881,406442305381550937,5429405293408553247,3424971987280722495,360621203691344625,1365119156860108619,2184333979214830240,16865893721611083776,17924250779513404933,13668953540784012284,13672291549956585933,1626155132176124,13578258378495738101,12253719944108426182,3602242465580905775,5415847768864781087,6866805312223660885,337852488570506748,15801807122037726027,11592101828177895243,14672972838460966651,13672291549743533747,3386709955414329804,214975875560370880,13775504237066468459,3388147276825201910,254656]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w355,w0,w2,w4,w18,w56,w296],[w353,w0,w2,w4,w18,w56,w296],[w138,w77,w0,w370,w2,w4,w56,w296],[w307,w0,w269,w4,w18,w56,w296],[w77,w307,w0,w374,w4,w18,w56,w296],[w138,w77,w307,w0,w2,w4,w56,w296],[w307,w0,w374,w4,w18,w56,w296],[w307,w0,w2,w4,w74,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 218 [16073647588402475011,8121032124673866912,6155062988829923123,3399423639575773081,13310688975080166105,10608634320195285176,10760992303673770871,9001022188208768447,15128960331275014905,36856802507766529,11257902972314321052,15048989465329310720,940473022617278144,937577422520899791,4269556417661211661,10028439437189057851,966014539688132884,11037211615551884561,979465585836166413,2306618238144363533,7061687581739545088,14106332591347203135,17357647966034457282,997283176734199664]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w138,w307,w0,w2,w4,w56,w296],[w138,w351,w352,w0,w2,w4,w56,w296],[w138,w375,w0,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 82) (nx := stop_x_6) (decHints stop_P 96 [3202326245263237875,18157154774483449915,16079290987532394498,3182984161972282193,16081277113519591903,7885032257861047889,18424541712632203093,1292953183801384721,1233618996878512625,2211814893821080059,2283872435240825313,33058013042171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ (((stop_d_7_7 ++ stop_d_7_8) ++ (stop_d_7_9 ++ stop_d_7_10)) ++ ((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ stop_d_7_14))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_7 stop_l_7_8) (LevelN_append stop_l_7_9 stop_l_7_10)) (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 stop_l_7_14))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 105 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w17,w0,w36,w4,w18,w56,w296],[w26,w0,w36,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 186 [12083403938045038203,13671568728049655210,9725184404287648505,7762951274838670187,11924158144084495562,15900149936300733819,8910566338282170479,6122886310301903802,8897799478485616378,10019939827813906360,6363655669525655419,1006702904034317887,13746440902689339531,279988097196208354,1093085168118444075,6171428060763579058,6549347850891999867,3145102030248715610,3145102040180827422,15181889095811889950,129402004155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w78,w0,w36,w4,w18,w56,w296],[w78,w36,w4,w18,w56,w296],[w162,w36,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 211 [3427590797145470176,3121757318328859327,16355585927426457003,14573927395253529358,15901118872034606541,13952433125096874997,15901699959933558221,2257782200099276513,1144756734211981340,6638043067765875444,6193592009081576479,17401844072318040911,2220817980879389121,1140804951666188398,3450588610049458676,17370384994856288510,12682420146325565377,14617744001948782600,12447910482815591853,14042506212761787612,18212394234106017110,1224998666461211851,1105218982959]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w294,w0,w4,w18,w56,w296],[w0,w36,w4,w18,w29,w56,w296],[w77,w0,w36,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 202 [17302795181132132352,5043403477063031958,4106664312087765067,16162177672654085134,4105434825720043249,17635620083910708591,16506243618712800056,6723691923029287602,1348034426999803742,3111519359090101803,1098450785806461819,17789987988192683954,3128609944030423847,3395187413015990030,5184627950371009271,8282120302906504929,16046570850164112317,18013008088762776347,8863091467161827119,13240214428414310959,11487751298917406407,8876051571748028655,18027763077613072670,1224998490324564985,106937461396910303,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w36,w4,w74,w56,w296],[w138,w0,w36,w4,w18,w56,w296],[w138,w0,w36,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 205 [15609199202000302080,17951142441868399083,16145894350865239562,17604307065411284497,15079442089067458314,11593021973871714235,3141525908923682347,3102980671776979726,7714150632243245745,11737142777948212987,16258574465276903441,8875238168576720907,1115620641378872875,72070587036526514,84209109023046955,3160105138123320065,12830521261880454011,1901638874119741682,1877467756256890881,1154014302933352510,2373871421868846971,257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w2,w4,w343,w18,w56,w296],[w0,w2,w4,w23,w74,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 212 [667012943069895748,4887603997671801012,4739075594338288713,10023905292954223644,4738943776641823327,13565339178268302348,2241414974077082379,2025244052319618004,15275028781844929307,4752209324670054991,11367045837106398279,2065168844928122303,15285003013973818652,5700673059737773299,2369754948449546482,14132064891188487695,13961656666453045476,17307599660035023588,1094639901941494064,17645964584834626755,13997735615040113760,17481863204012691233,16568994573552324448,13842941324129235999,7262547938361762020,18329441569196864034,503305190808589]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w138,w0,w2,w4,w23,w56,w296],[w17,w0,w361,w4,w18,w56,w296],[w327,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 271 [16298793005259832546,16442119001553019969,16435037198110432805,17573681413585898993,4918001499780555412,8871692101479253062,2109016734627052302,13482434908343139101,13171816920599212417,8908959796536521139,8883267507335187643,10140852615785446173,12814917679621847483,13488835504837998519,13238382213615893388,2106456435447805875,2124324612970412827,13271856431958101115,12803767928841013427,12915606513396201656,12950785840673087283,141503580392184006,12951166838204068600,9843284652203572163,9491543526711282191,11495525496546885663,13563641961226706825,13554493183140346939,17578631822246361997,9860785919835232863]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w17,w0,w2,w4,w18,w56,w376,w296],[w17,w0,w2,w4,w345,w18,w56,w296],[w0,w2,w4,w345,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 262 [1945760721177422875,13258739931244534556,13526792072530128769,13261844277500162491,13602783719091596096,1962174710048918731,9404222035201067149,18194815240180916472,1953274696128972987,12952287791651209352,17417902120085717425,1149809577726557109,14740154902807019704,13434194776566463680,18333902549259695024,10223439107293389392,9712290673842851725,1117158453187407100,18162822734746255544,9824311766221452575,17622573227407900559,13769909777545624757,10358710952245591056,10360714529397573884,12733957749361146108,9804332544607386689,17622334107548760091,2248738222513221504,10334553816115444789,17906488024912753124,17663113692683804497,138999989]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w17,w78,w0,w2,w4,w18,w56,w296],[w362,w17,w0,w2,w4,w18,w56,w296],[w17,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 293 [13884606494532548923,4614238092487540923,17942351463175276500,14738219548511924087,12950395177714322569,5832765213938258865,2273699953258663748,885103270920248462,9259548127354405471,10960419542042413835,13261918706550474956,17879898003800097203,15987232803071204688,18434429543999674381,16109245025364204009,15944111581335230410,16999848104906263564,13046721691106445692,4380684113121489868,14519562252913129551,7785614005007986883,1006624246400188172,11271160765481958652,4666944147538330780,14189677953992616716,1124840648734946557,17002770587589720517,14970210612788608235,13743120539181905401,16999694760396411646,3815972979390483468,18162452918346501355,16152544890859]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w17,w0,w2,w4,w74,w56,w296],[w138,w17,w0,w2,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 188 [13964555355654242850,5833022763093200076,9259879977488343511,15050778639208149424,287329630794396609,2742451131167936204,14449358847910991119,14042489517543055604,6858643710893894860,5832674014906346697,6985676075202310786,2112454122620988943,3612505384241040911,17940965762155941858,3440668541485322746,11522724081577179940,18099751067329717169,2460600681249654450,3407869531607999012,15590609479081779787,3396324550897048961,9121675]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w2,w4,w18,w143,w56,w296],[w0,w2,w4,w18,w363,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 177 [16401320268381084740,4944235518925998545,4548127520933036607,2736132757561362610,2589781734895588491,2453091681384546911,4007485833939394738,7269766251774097203,3408182711468353131,6858474130387551428,652873576403685616,1146149953071611007,14463661077195529833,6705288894735675156,10661039894164491403,802171928327868639,1113271081073947170,7774216750349103993,268010972779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w26,w78,w0,w2,w4,w18,w56,w296],[w362,w26,w0,w2,w4,w18,w56,w296],[w26,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 269 [9040931379051181507,4421409329594613885,17708154131505790044,18274135912701140935,15263522587952302572,14286675434978789155,5176217340504009418,12404585475704047572,8104224450058149804,4557859009101116311,3691106830352568004,1143868777730177021,5609688327616663833,14618261168544811412,5331493389866478999,18273290293564151028,15803958946062709071,5466204241356626958,13023774276604069040,12807970003676868621,894825285294077629,868855919835562180,9364466545629350731,5425521375109718516,2270360414807180591,3372029740046217698,13267583526873517019,5413877298712224244]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w78,w0,w324,w4,w18,w56,w296],[w78,w0,w2,w4,w312,w18,w56,w296],[w0,w2,w4,w312,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 271 [5330769444242764768,13506174958432901625,1448874485443265786,15759150158101343725,330052038528347678,16171885941802205185,1153404164306972177,1291698535711285229,138968347569885440,13030214777820814337,12950615281846317514,10647586850458364865,15760568825412047071,14501661828881143284,17985595338078065089,9033196646959275816,17708062040753192969,3598873980234964156,124906392241651644,15263755474703223611,15620683489225774019,10024093700056714392,2034813482501783867,2031670768871152717,13554457446069325084,12808744488843066427,14103263858101305779,13889584190687755123,4281670093100925105,2025278888691469339,14466621763858939164,29938120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w327,w78,w0,w2,w4,w18,w56,w296],[w78,w0,w2,w4,w18,w358,w56,w296],[w359,w78,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 207 [1232024492550372540,9194052209738354697,142015986246899447,11225678377027739529,15265619250992716603,11009467707521869299,17077033616109253880,12325828811765315964,2941095902295679055,15219292444678044989,12442428558169567463,6399861107574497110,2592332717802675357,12369998465043657279,6655384205110566076,14610803766961396893,11239116014871759557,6646569781683099072,12419848036821130428,10665918773197384796,9017283780725832991,14611441484258161500,5711766718617285994,18071480552743761041,23557]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w78,w0,w4,w18,w56,w287,w296],[w78,w0,w2,w4,w18,w29,w56,w296],[w77,w78,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 227 [18216967707680436224,13455828496739225564,6845542675498380285,16406520446602862338,884029391590832816,14173951478578012235,16162237147722500928,18217305937003131893,10235484590740029242,15409313188557832011,2300510339700621007,4268018184079871479,3700994578136119051,1122229527680856924,15345768712412881628,6727745574114252575,14974714888151174159,14252426900639434715,12419801894358469077,12736375155326757980,5899593172944962480,1187816864553897025,848882100220452880,48429149032865708,1962207076891496464,1090558238836735803,1787225192704024823,17294029279988998160,3772714509]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w78,w0,w2,w4,w74,w56,w296],[w138,w78,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 185 [6625580051088806880,11346769550968930075,7840850546300837789,2162010397451870319,2206057159579716767,5478335157322965117,15552583986065708000,500022485400934873,11348237428441152671,4007486083240598909,6647528950966245172,14111398175521676281,12419991383649029061,4408953322871061248,15219285151515791933,4528530509547385,1005956657274274973,9055802742594649114,26085211880032720]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w138,w78,w0,w2,w4,w56,w296],[w0,w2,w4,w18,w29,w56,w377,w296],[w378,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 250 [6663589426458653532,5899527624019222004,848299427645886470,18094912197448024221,14928253812079595536,289001082259991547,1157432440554452652,12413011599404286432,7926793701169611508,778049323399917484,15856966752132879646,73623027842207973,15374943150489777329,12746927695538905845,7129953956661343152,8319889533644763967,15221942371518460915,3743335938395443957,16128304341814565107,12818382789271313765,13308664733458170033,8341576028392194056,10199645157422137520,1945556140340026171,13970238286464301892,4340128649450884168,13319608875591393339,135262178609217027]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w379,w0,w2,w4,w56,w296],[w0,w2,w4,w380,w18,w56,w296],[w0,w2,w4,w381,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 153 [4505676029328611,4468100925447216672,1153456013928440294,15932393232600518656,13677911114811715355,1120303408791794624,16180026123619437722,15942183844774268959,3726513443153189691,10091209970548978492,16171084366130920299,349682341624003,3594468858315813346,2755677281348476958,8551878819541794]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w362,w0,w2,w4,w18,w29,w56,w296],[w0,w2,w4,w373,w18,w56,w296],[w162,w0,w2,w4,w18,w29,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 270 [17081577514682047581,4268018184067740735,418966694715053835,15649811848829612893,10706558650198418165,17005239652387771860,18293056525780586512,6772813497257344782,12532390349850345565,4878603529306561668,4324593890348466420,4667009356888560116,17404368703182572831,9839555451846953937,5247248621559216140,4259139648199593796,4290834487491098639,17526729659393215515,13261845737529127761,15618962580062712752,16091916179522106296,15604000999633110865,17807163652125449608,17072294125830663437,815700952080977675,3761399878839908107,15446432998444876019,13904144723569107666,1179310839632446164,15057802916469149456,3283390084823191341,3255490045972861407,3375]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w77,w162,w0,w2,w4,w18,w56,w296],[w162,w0,w2,w4,w74,w56,w296],[w138,w162,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 246 [11597807778571961403,4920762726763203355,74962364725285343,1139677693190553089,17789464191887552264,11596964616379302098,8138198839824423739,7930268025087266594,3317480568456268303,16205911754813736975,5484060692042485781,15056393995025445390,16485021044306889735,1089391851619811424,14042307257113153789,10447523950588985828,10355761200671815951,472711915036961014,10447523825964747023,3762554303167394272,1203901409958709063,580732706943524880,950027721234239728,5905059116892561328,321799789857960996,7927148983046521558,1093580114510403599,17497290696221593357,210]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w138,w162,w0,w2,w4,w56,w296],[w331,w0,w4,w18,w56,w296],[w0,w4,w18,w29,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 232 [14203775862812472372,9291723311094432000,950027721234223344,5746507225448381214,7206887795977215810,2162010397308368372,71496723620692452,17536877256766782767,11936137474212159698,13920536060020590768,18022857921533762733,7828370345264269842,18005636582879649536,4544969718186679821,4608622731802779130,711813937306943322,16130520350205951132,17632926932782657633,2259697929251721152,15789281102580883960,5448295943300198091,2277732835338763339,15793785088112296434,7052596466801127115,17081573865341781169,1070567047978856523,9367151619252007455,12835060484557381451,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w77,w0,w4,w18,w56,w287,w296],[w0,w4,w74,w56,w287,w296],[w138,w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 193 [17307126402150584124,14822415875025413661,16203670654530403763,13763834663260970762,14108025767736374223,7927660458938776003,4610559841562087903,14330625558403335352,11386172292485346249,14265398677046898507,13542357940051730252,2446796344994428640,2446667762746831951,13596443081737368095,17645137201492380431,13021233485970595873,13021233485970716381,13856169550917449437,13176886773010576574,13668685151690770886,14847793399519296956,13672011136373159668,11310508369017441468,16198054438278922095,12748773212762914744,1577119677]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w138,w0,w4,w56,w287,w296],[w21,w0,w2,w4,w18,w56,w296],[w0,w2,w4,w18,w110,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 216 [5466045977986812891,15801965524465749168,2159160035076512843,14258483759704760309,16203941537089844985,1120150781161435068,12865529949634236764,806341639989045024,17955580174406973811,13905263171519002141,13905213717044469653,3598907295803031801,17153633870296251407,2460722561669819407,17807053836786045683,3594714788507623207,17955650708027264798,15406904344608458269,15123965104590495221,17921460721236965557,7052458195886771090,3616925267123893713,7341555734793990686,12930691287588745762,12891109094515077936,7782]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w382,w0,w2,w4,w18,w56,w296],[w383,w0,w2,w4,w56,w296],[w77,w0,w370,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 189 [10055163582695911904,15499995445112540092,792827050371267891,1006852544360003840,13555273032245410831,16148568221534658075,71504366975880595,17418729152638107068,1963008399909850893,3690609948892142397,2162257785759211063,7197348568802140646,4916553221974942242,2004656192603929103,17645592759378228292,7798892656960805876,1126165240782469996,49547022191823066,12682337826305536176,211721463204477120,2157708907272670747,86]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w77,w307,w0,w2,w4,w18,w56,w296],[w307,w0,w2,w4,w18,w56,w296],[w77,w0,w269,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 284 [13406964419478032155,7358302149631127987,8138781641652574989,13317634333604780827,1258226063519761393,2814480386942337777,10199962709937320178,5899499163664744332,9435093504353443314,16076598442685443293,2157462483762264161,10055274572167319958,1084203139195407325,854970411538882423,7765314841337839660,3200867420157095804,2007904988005957389,17974140582570745118,4586104755380300923,15986722437221513164,14033448164498723520,15186920998376447474,15956532557048238784,18290717995843706156,3183101684273322826,1136023177879486111,4263882946068333559,459893945161489179,12804791143040584448,13957694954021306803,2246760583346239704,13957134399351011779,39562133347827731,13385746764126880993,13957703904704633875,1984980227750360569,16878652]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w77,w0,w2,w4,w74,w56,w296],[w138,w77,w0,w2,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 163 [16076527116687711036,8579196765754886753,7188345829103564303,72165009890791195,12805720721592480256,2306439000113574129,6985676075207360768,1972842727729145615,17417406723220529394,2820140823509736304,2161515869302161662,13122917988468765782,215041513514667952,11886048692381397474,13970199166892115596,2873329722804118776,135145553933508642]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w384,w0,w2,w4,w18,w56,w296],[w352,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 157 [13308664733458170675,517411689493302056,482701458929026816,4468664973838520336,3595629530328211942,16599758268417696286,17384199438632694577,3509115597230748995,18235022423859940919,2685363940445547367,16091313759985132318,4917682517709843281,16293515366937935691,8556279181222499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w138,w0,w372,w2,w4,w56,w296],[w138,w352,w0,w2,w4,w56,w296],[w138,w0,w385,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 105) (nx := stop_x_7) (decHints stop_P 175 [3329901331014173667,16087388539192619830,1271417263867446353,4631747582966342676,5423658046324631360,3683489445079817828,4896789374084330292,18157198952570639611,7052363577444783586,16077328695161120380,2158478714434614609,4560814085522056901,16582858826230154420,16221469651156811313,2189030970698898930,7197348606698828258,1991202]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ ((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)))) ++ (((stop_d_8_13 ++ (stop_d_8_14 ++ stop_d_8_15)) ++ ((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19))) ++ ((stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22)) ++ ((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ stop_d_8_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_13 (LevelN_append stop_l_8_14 stop_l_8_15)) (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19))) (LevelN_append (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22)) (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 stop_l_8_26)))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 74 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w36,w4,w18,w56,w296],[w0,w2,w4,w23,w18,w56,w296],[w17,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 259 [15722051996006420107,1226093246411832779,7714128490948607964,1270562364384549423,12785462820417413617,1270854959386459094,8044257343866057023,14194025586463856305,12785462841219051371,12736708326827344966,17585501856118207200,4704207851919295636,883566728625198219,12984146216800875279,823892615109853360,9154819901481705230,14153570015743361089,5757278953480777920,16569469764929216301,5723809005665490162,17399077480366661817,10055270291086580641,8201937997269765131,17545744529355591451,12617796397995601735,13893375107476992758,1011915795736759804,903236487189701149,13970371856435301167,16126432525701730860,843013985270810608,15193722172313350014,12660447709427830561,187656950]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w2,w4,w18,w25,w56,w296],[w26,w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 165 [2193783047237463276,2171269661210717811,14898251384633373159,806679925937324238,3995293636117967667,230786336177992423,8207365251460936499,10024513725714183031,3978661110318412683,3702921239895158835,16289217357632423603,17577769589259073393,18360825929223235084,7197348629031349448,534493432541730]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w78,w0,w2,w4,w18,w56,w296],[w0,w2,w4,w18,w56,w377,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 195 [79410155247677920,18342892812342178255,8777723755866976119,17357092441827524495,1183253671256746946,15272215414864549199,11350461710462660364,17351295193139118272,17294105147903586086,718835417769373847,14047183538650471743,15865942881377645167,8042769194741163769,685048085019088,884446332038414337,13890240348143225860,11668827234973789424,17969189837815351472,49539643917872938,17487245299472333695,505255311150780204,10332090491331182339,481934569439452677]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w362,w0,w2,w4,w18,w56,w296],[w162,w0,w2,w4,w18,w56,w296],[w0,w4,w18,w56,w287,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 263 [16186482420869091072,12682182661629327537,535931716455368448,1154803870542621470,14974689277719015424,14803051337188504560,18230850625247017200,10364737541064292207,4471352570340669687,1780576441715310589,5240132505421607180,8361790379957095435,2085378590835426060,7725345462490810036,4669599569576844304,3391172035802124,72343519731056832,1157427711291949313,1040209461406071055,17536768987421952496,10444902156233711504,8858639786434426511,922101000923051504,729314861346765967,14919418378369042975,17725252649944397491,17778556566576275200,18209939849085177660,729525041507532808,7767339325898858992,17324058301086502539,27553]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w2,w4,w18,w29,w56,w296],[w0,w2,w4,w18,w56,w89,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 153 [8205753060612369644,716286621034345246,2164857451054561631,14898251384633373159,8349869310795868670,16662768194917174027,3688504422493710130,72091020483048299,17501017985259539200,16140634951824629851,13105512307108667376,794850922425155592,1012182976612577291,3634460357784896000,16144853953519795440,30135349715928754]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w77,w0,w2,w4,w18,w56,w296],[w0,w2,w4,w74,w56,w296],[w0,w2,w4,w18,w56,w186,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 228 [13766407902757539611,1882255944573811702,792836637783613185,5696503161634891547,11887443749274965690,792666451335909483,5327760142045944606,2165005433885620815,526698802057760,10012311969426247696,17924080427373104651,1155365763232674468,15779855947385541983,5717865112348292623,16649825710821579508,16649825477926121475,17991705683879289073,9202952248805953434,281516567711518,3332610062397895138,12915762873499772428,16293585734588904248,2477580337567435569,2190130384962010738,460470826675]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w138,w0,w2,w4,w18,w56,w296],[w138,w0,w2,w4,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 74) (nx := stop_x_8) (decHints stop_P 157 [3714125811057476403,3509301964275589115,7163874501393593138,1079655546211447603,37708247133024738,3978779770750919359,8607768369149246327,3667937969163432819,4233157039594353639,2592942244524408223,14195275339809650467,756370057800584955,4538338352225991664,12621548100485362319,480460634013739770]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w18,w56,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 54 [16280707166630808459,16426708049364825423,9153556026498479199,814742191970236080,15343959089662180431,8552475377731141387,9183543211542836831,30126552019331952]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18374705248504979231
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 5) (p2 := 21) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127621__k13

theorem PEqualNP.Outside.V_meta_127621__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374705248504979231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374705248504979231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127621__k13.upper, PEqualNP.Outside.V_meta_127621__k13.lower⟩
