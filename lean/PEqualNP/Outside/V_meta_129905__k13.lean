import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129905__k13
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

def w0 : Nat := 0xeeeeeeeeeeeeeeee
def w1 : Nat := 0xfafafafafafafafa
def w2 : Nat := 0x4444444444444444
def w3 : Nat := 0x5050505050505050
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xf0f0f0f0f0f0f0f0
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xdcdcdcdcdcdcdcdc
def w8 : Nat := 0xbabababababababa
def w9 : Nat := 0xfcfcfcfcfcfcfcfc
def w10 : Nat := 0x3030303030303030
def w11 : Nat := 0xd0d0d0d0d0d0d0d0
def w12 : Nat := 0xecececececececec
def w13 : Nat := 0x2222222222222222
def w14 : Nat := 0xa0a0a0a0a0a0a0a0
def w15 : Nat := 0x8888888888888888
def w16 : Nat := 0xe0e0e0e0e0e0e0e0
def w17 : Nat := 0xc8c8c8c8c8c8c8c8
def w18 : Nat := 0xa8a8a8a8a8a8a8a8
def w19 : Nat := 0xc0c0c0c0c0c0c0c0
def w20 : Nat := 0xe0e0e0e0e0e0e0e
def w21 : Nat := 0x3232323232323232
def w22 : Nat := 0x5454545454545454
def w23 : Nat := 0xa0a0a0a0a0a0a0a
def w24 : Nat := 0xc0c0c0c0c0c0c0c
def w25 : Nat := 0xc4c4c4c4c4c4c4c4
def w26 : Nat := 0xa2a2a2a2a2a2a2a2
def w27 : Nat := 0xff00ff00ff00ff00
def w28 : Nat := 0xcc00cc00cc00cc00
def w29 : Nat := 0xd5c0d5c0d5c0d5c0
def w30 : Nat := 0xf000f000f000f000
def w31 : Nat := 0x5500550055005500
def w32 : Nat := 0x88cc88cc88cc88cc
def w33 : Nat := 0xa0f0a0f0a0f0a0f0
def w34 : Nat := 0x1500150015001500
def w35 : Nat := 0xc000c000c000c000
def w36 : Nat := 0x30f030f030f030f0
def w37 : Nat := 0xccc0ccc0ccc0ccc
def w38 : Nat := 0xea00ea00ea00ea00
def w39 : Nat := 0xeaaaeaaaeaaaeaaa
def w40 : Nat := 0x4400440044004400
def w41 : Nat := 0x5000500050005000
def w42 : Nat := 0xeaeaeaeaeaeaeaea
def w43 : Nat := 0x3f003f003f003f00
def w44 : Nat := 0x7676767676767676
def w45 : Nat := 0xfe00fe00fe00fe00
def w46 : Nat := 0x9898989898989898
def w47 : Nat := 0xee00ee00ee00ee00
def w48 : Nat := 0xfeeefeeefeeefeee
def w49 : Nat := 0xfa00fa00fa00fa00
def w50 : Nat := 0xfeccfeccfeccfecc
def w51 : Nat := 0xaa00aa00aa00aa00
def w52 : Nat := 0xfc00fc00fc00fc00
def w53 : Nat := 0xfeaafeaafeaafeaa
def w54 : Nat := 0xbbaabbaabbaabbaa
def w55 : Nat := 0xddccddccddccddcc
def w56 : Nat := 0xf8f8f8f8f8f8f8f8
def w57 : Nat := 0x6666666666666666
def w58 : Nat := 0x7070707070707070
def w59 : Nat := 0xfefefefefefefefe
def w60 : Nat := 0x1010101010101010
def w61 : Nat := 0x1100110011001100
def w62 : Nat := 0xf000f000f000f00
def w63 : Nat := 0x7272727272727272
def w64 : Nat := 0x3300330033003300
def w65 : Nat := 0xeecceecceecceecc
def w66 : Nat := 0x7474747474747474
def w67 : Nat := 0xeeaaeeaaeeaaeeaa
def w68 : Nat := 0x8f888f888f888f88
def w69 : Nat := 0xefeeefeeefeeefee
def w70 : Nat := 0x2f222f222f222f22
def w71 : Nat := 0x4f444f444f444f44
def w72 : Nat := 0x3200320032003200
def w73 : Nat := 0xcd00cd00cd00cd00
def w74 : Nat := 0x32fa32fa32fa32fa
def w75 : Nat := 0x88aa88aa88aa88aa
def w76 : Nat := 0x54fc54fc54fc54fc
def w77 : Nat := 0x5400540054005400
def w78 : Nat := 0xab00ab00ab00ab00
def w79 : Nat := 0x8c888c888c888c88
def w80 : Nat := 0xafaaafaaafaaafaa
def w81 : Nat := 0x2322232223222322
def w82 : Nat := 0x8a888a888a888a88
def w83 : Nat := 0xcfcccfcccfcccfcc
def w84 : Nat := 0x4544454445444544
def w85 : Nat := 0x8800880088008800
def w86 : Nat := 0x7700770077007700
def w87 : Nat := 0xf2f2f2f2f2f2f2f2
def w88 : Nat := 0x2200220022002200
def w89 : Nat := 0xdd00dd00dd00dd00
def w90 : Nat := 0xf4f4f4f4f4f4f4f4
def w91 : Nat := 0xbb00bb00bb00bb00
def w92 : Nat := 0x44cc44cc44cc44cc
def w93 : Nat := 0xfaf0faf0faf0faf0
def w94 : Nat := 0x500050005000500
def w95 : Nat := 0x22aa22aa22aa22aa
def w96 : Nat := 0xfcf0fcf0fcf0fcf0
def w97 : Nat := 0x300030003000300
def w98 : Nat := 0x8080808080808080
def w99 : Nat := 0x4c4c4c4c4c4c4c4c
def w100 : Nat := 0x2a2a2a2a2a2a2a2a
def w101 : Nat := 0xf050f050f050f050
def w102 : Nat := 0xffccffccffccffcc
def w103 : Nat := 0xaa0aaa0aaa0aaa0a
def w104 : Nat := 0xff0aff0aff0aff0a
def w105 : Nat := 0xf500f500f500f500
def w106 : Nat := 0xff50ff50ff50ff50
def w107 : Nat := 0xaf00af00af00af00
def w108 : Nat := 0xf0faf0faf0faf0fa
def w109 : Nat := 0xaafaaafaaafaaafa
def w110 : Nat := 0xffaaffaaffaaffaa
def w111 : Nat := 0xaa00aa00aa00aa
def w112 : Nat := 0xfff0fff0fff0fff0
def w113 : Nat := 0xf000f000f000f0
def w114 : Nat := 0xffff0000ffff0000
def w115 : Nat := 0xff44ff44ff44ff44
def w116 : Nat := 0xffc0ffc0ffc0ffc0
def w117 : Nat := 0x3f3f00003f3f0000
def w118 : Nat := 0x3333000033330000
def w119 : Nat := 0xf0f00000f0f0000
def w120 : Nat := 0xaeaeaeaeaeaeaeae
def w121 : Nat := 0xf3f30000f3f30000
def w122 : Nat := 0xcfcf0000cfcf0000
def w123 : Nat := 0xffccff00ffccff00
def w124 : Nat := 0xfff0ff00fff0ff00
def w125 : Nat := 0xcc00cc00cc00cc
def w126 : Nat := 0xcccc0000cccc0000
def w127 : Nat := 0xf0f00000f0f00000
def w128 : Nat := 0xff88ff88ff88ff88
def w129 : Nat := 0x7777000077770000
def w130 : Nat := 0x77ff000077ff0000
def w131 : Nat := 0x7700000077000000
def w132 : Nat := 0x88ff000088ff0000
def w133 : Nat := 0xff000000ff000000
def w134 : Nat := 0xff000000ff0000
def w135 : Nat := 0xbb330000bb330000
def w136 : Nat := 0x55ff000055ff0000
def w137 : Nat := 0xdd550000dd550000
def w138 : Nat := 0x33ff000033ff0000
def w139 : Nat := 0xcc44cc44cc44cc44
def w140 : Nat := 0xaa22aa22aa22aa22
def w141 : Nat := 0xf0fffff00000000
def w142 : Nat := 0x5555000055550000
def w143 : Nat := 0xeeeeffff00000000
def w144 : Nat := 0x1111000011110000
def w145 : Nat := 0xd5d5c0c0d5d5c0c0
def w146 : Nat := 0xffffffff00000000
def w147 : Nat := 0x3333ffff00000000
def w148 : Nat := 0xfafaffff00000000
def w149 : Nat := 0x505000005050000
def w150 : Nat := 0x1515000015150000
def w151 : Nat := 0xffaaffffff00ff00
def w152 : Nat := 0xffff000000000000
def w153 : Nat := 0x1111c0c01111c0c0
def w154 : Nat := 0xf0f0f0f00000000
def w155 : Nat := 0xcccc0000ffff0000
def w156 : Nat := 0x3333333300000000
def w157 : Nat := 0x505c0c00505c0c0
def w158 : Nat := 0xf0f00000ffff0000
def w159 : Nat := 0x1515c0c01515c0c0
def w160 : Nat := 0x3f3fffff00000000
def w161 : Nat := 0xc0c00000c0c00000
def w162 : Nat := 0xc0c00000ffff0000
def w163 : Nat := 0x3f3f3f3f00000000
def w164 : Nat := 0xfcfc0000fcfc0000
def w165 : Nat := 0x101c0c00101c0c0
def w166 : Nat := 0x303ffff00000000
def w167 : Nat := 0xc0ff0000c0ff0000
def w168 : Nat := 0xffffffff3f003f00
def w169 : Nat := 0xffeaffffff00ff00
def w170 : Nat := 0xeaeaffffea00ff00
def w171 : Nat := 0xc0ff003f00000000
def w172 : Nat := 0xc3c3030300000000
def w173 : Nat := 0x3f0cffcc3f0cffcc
def w174 : Nat := 0x3f30fff03f30fff0
def w175 : Nat := 0xababffff00000000
def w176 : Nat := 0xc3c3000000000000
def w177 : Nat := 0x1514151415001500
def w178 : Nat := 0x3f3c3f3c3f003f00
def w179 : Nat := 0xc0c3c0c300000000
def w180 : Nat := 0xbfbf000000000000
def w181 : Nat := 0xbfbfffff00000000
def w182 : Nat := 0xb0b0f0f0b0b0f0f0
def w183 : Nat := 0xbbbbffff00000000
def w184 : Nat := 0xff44ff00ff44ff00
def w185 : Nat := 0xbb00ff00bb00ff00
def w186 : Nat := 0x4444000044440000
def w187 : Nat := 0xd0d0c0c0d0d0c0c0
def w188 : Nat := 0x1d1dcccc1d1dcccc
def w189 : Nat := 0xd1d1ccccd1d1cccc
def w190 : Nat := 0xffd0ffc0ffd0ffc0
def w191 : Nat := 0xe0e0f0f0e0e0f0f0
def w192 : Nat := 0xffeeffffff00ff00
def w193 : Nat := 0xc4c4c0c0c4c4c0c0
def w194 : Nat := 0xd1d1c0c0d1d1c0c0
def w195 : Nat := 0xf0f0000000000000
def w196 : Nat := 0xc0ccccccccccccc
def w197 : Nat := 0x1f1fffff11110000
def w198 : Nat := 0x8c8ccccc8c8ccccc
def w199 : Nat := 0xafafffff00000000
def w200 : Nat := 0xff50ff00ff50ff00
def w201 : Nat := 0xaf00ff00af00ff00
def w202 : Nat := 0x5050000050500000
def w203 : Nat := 0xffc4ffc0ffc4ffc0
def w204 : Nat := 0x3535f0f03535f0f0
def w205 : Nat := 0xc5c5f0f0c5c5f0f0
def w206 : Nat := 0xc8c8ccccc8c8cccc
def w207 : Nat := 0xfffaffffff00ff00
def w208 : Nat := 0xc5c5c0c0c5c5c0c0
def w209 : Nat := 0xcccc000000000000
def w210 : Nat := 0x3030f0f0f0f0f0f0
def w211 : Nat := 0x3737ffff05050000
def w212 : Nat := 0x55000000ff00ff00
def w213 : Nat := 0xaaaaffff00000000
def w214 : Nat := 0xeaeaffffc0c0c0c0
def w215 : Nat := 0x55400000ffc0ffc0
def w216 : Nat := 0xf3f3000000000000
def w217 : Nat := 0xcfcf000000000000
def w218 : Nat := 0xcfcf0f0f00000000
def w219 : Nat := 0x3030f0f03030f0f0
def w220 : Nat := 0xf3f3333300000000
def w221 : Nat := 0xc0ccccc0c0ccccc
def w222 : Nat := 0xffc00000ffc00000
def w223 : Nat := 0xd5d50000d5d50000
def w224 : Nat := 0xffcc0000ffcc0000
def w225 : Nat := 0xfff00000fff00000
def w226 : Nat := 0xeaeaffff00000000
def w227 : Nat := 0xffffffff55550000
def w228 : Nat := 0xc0ffc0ff00000000
def w229 : Nat := 0xffffffffc0c0c0c0
def w230 : Nat := 0xffff0000c0c00000
def w231 : Nat := 0x1515ffff00000000
def w232 : Nat := 0xffffffff15150000
def w233 : Nat := 0xffff000015150000
def w234 : Nat := 0x15000000ff00ff00
def w235 : Nat := 0xffffffffff00ff00
def w236 : Nat := 0xffff0000ff000000
def w237 : Nat := 0xffff000000ff0000
def w238 : Nat := 0xff00ff00000000
def w239 : Nat := 0x3f00ffc03f00ffc0
def w240 : Nat := 0xaa80ffc0aa80ffc0
def w241 : Nat := 0x3c3cfcfc3c3cfcfc
def w242 : Nat := 0xf3f33333c0c00000
def w243 : Nat := 0xcfcf0f0fc0c00000
def w244 : Nat := 0xffc0ff00ffc0ff00
def w245 : Nat := 0x3f00ff003f00ff00
def w246 : Nat := 0xc0c0000000000000
def w247 : Nat := 0x1515000055550000
def w248 : Nat := 0xff54ff00ff54ff00
def w249 : Nat := 0x5454000054540000
def w250 : Nat := 0xc3c30000c3c30000
def w251 : Nat := 0xc3c3c3c300000000
def w252 : Nat := 0x3c3c3c3c3c3c3c3c
def w253 : Nat := 0xfcfc000000000000
def w254 : Nat := 0xfffcfffcff00ff00
def w255 : Nat := 0xfff0fff0ff00ff00
def w256 : Nat := 0xffccffccff00ff00
def w257 : Nat := 0xf0f000000000000
def w258 : Nat := 0x3333000000000000
def w259 : Nat := 0xaeaeffff00000000
def w260 : Nat := 0xbabaffff00000000
def w261 : Nat := 0xaabbffff00000000
def w262 : Nat := 0xf0cffcc0f0cffcc
def w263 : Nat := 0xaa00ff00aa00ff00
def w264 : Nat := 0x3330fff03330fff0
def w265 : Nat := 0xaaafffff00000000
def w266 : Nat := 0xeaea0000eaea0000
def w267 : Nat := 0xebebebeb00000000
def w268 : Nat := 0xffffc0c0c0c0c0c0
def w269 : Nat := 0xffffffff15001500
def w270 : Nat := 0xeaffeaff00000000
def w271 : Nat := 0xffffffff1500ff00
def w272 : Nat := 0xeaff00ff00000000
def w273 : Nat := 0x1515ffff1500ff00
def w274 : Nat := 0xffeaffeaff00ff00
def w275 : Nat := 0x15001500ff00ff00
def w276 : Nat := 0xeaeaaaaaeaeaaaaa
def w277 : Nat := 0xffffffff3f00ff00
def w278 : Nat := 0xc0ff00ff00000000
def w279 : Nat := 0x3f3f000000000000
def w280 : Nat := 0xc3c3ffff00000000
def w281 : Nat := 0xffffffff3f000000
def w282 : Nat := 0xc0ffffff00000000
def w283 : Nat := 0x3c3c0000ffff0000
def w284 : Nat := 0xc3c3ffffc0c0c0c0
def w285 : Nat := 0xffffffff3300ff00
def w286 : Nat := 0xccff00ff00000000
def w287 : Nat := 0xffffffff0f00ff00
def w288 : Nat := 0xf0ff00ff00000000
def w289 : Nat := 0xff40ff00ff40ff00
def w290 : Nat := 0x4040000040400000
def w291 : Nat := 0xff44ff00ff00ff00
def w292 : Nat := 0xddddccccddddcccc
def w293 : Nat := 0xc0c00000c0c0000
def w294 : Nat := 0xd0d00000d0d00000
def w295 : Nat := 0xd0dcccc0d0dcccc
def w296 : Nat := 0xf5f5f0f0f5f5f0f0
def w297 : Nat := 0xf0f0f0f000000000
def w298 : Nat := 0x7070303070703030
def w299 : Nat := 0xff50ff00ff00ff00
def w300 : Nat := 0xc4c40000c4c40000
def w301 : Nat := 0x3131f0f03131f0f0
def w302 : Nat := 0x3030000030300000
def w303 : Nat := 0xcccccccc00000000
def w304 : Nat := 0x4c4c0c0c4c4c0c0c
def w305 : Nat := 0xff55ff00ff55ff00
def w306 : Nat := 0x3f153f003f153f00
def w307 : Nat := 0x55000000550000
def w308 : Nat := 0x5555000000000000
def w309 : Nat := 0xaeaeffff0c0c0c0c
def w310 : Nat := 0xf3f3f3f300000000
def w311 : Nat := 0xbabaffff30303030
def w312 : Nat := 0xcfcfcfcf00000000
def w313 : Nat := 0xff15ff00ff15ff00
def w314 : Nat := 0xea00ff00ea00ff00
def w315 : Nat := 0xff00ff0000000000
def w316 : Nat := 0xff00ff00
def w317 : Nat := 0x5540000055400000
def w318 : Nat := 0x5515000055150000
def w319 : Nat := 0xffc0ffc0ff00ff00
def w320 : Nat := 0xfc00fc00fc00fc
def w321 : Nat := 0xfcfcfcfc00000000
def w322 : Nat := 0xfcfcf0f0fcfcf0f0
def w323 : Nat := 0xfcfcccccfcfccccc
def w324 : Nat := 0x5151000051510000
def w325 : Nat := 0xc0cffff00000000
def w326 : Nat := 0x4545000045450000
def w327 : Nat := 0x3030ffff00000000
def w328 : Nat := 0x5544000055440000
def w329 : Nat := 0xf0c00000f0c00000
def w330 : Nat := 0xf0c0f0c0f0c0f0c0
def w331 : Nat := 0x30f0f00030f0f0
def w332 : Nat := 0xf3f3ffff00000000
def w333 : Nat := 0x3030f0f000000000
def w334 : Nat := 0x5500000055000000
def w335 : Nat := 0xffccff00ff00ff00
def w336 : Nat := 0xf3f3fffff0f0f0f0
def w337 : Nat := 0xc0c00000f0f0f0f0
def w338 : Nat := 0xccc00000ccc00000
def w339 : Nat := 0xccc0ccc0ccc0ccc0
def w340 : Nat := 0xcfcf0f0fcccc0000
def w341 : Nat := 0xc0c00000cccc0000
def w342 : Nat := 0xc0c0c0c0cccccccc
def w343 : Nat := 0xcfcf00000f0f0000
def w344 : Nat := 0x5544000055000000
def w345 : Nat := 0xffcc0000ff000000
def w346 : Nat := 0xc0ccccc00000000
def w347 : Nat := 0xff44ff00ff55ff00
def w348 : Nat := 0xc0c00000f0f00000
def w349 : Nat := 0xc0c0c0c0f0f0f0f0
def w350 : Nat := 0xc0c00000f0f0000
def w351 : Nat := 0x3030f0f00000f0f0
def w352 : Nat := 0xf3f33333f0f00000
def w353 : Nat := 0x5550000055500000
def w354 : Nat := 0xccccc000ccccc
def w355 : Nat := 0xcfcfffff00000000
def w356 : Nat := 0xfff0ff00ff00ff00
def w357 : Nat := 0xcfcfffffcccccccc
def w358 : Nat := 0xc0c00000cccccccc
def w359 : Nat := 0xf3f3000033330000
def w360 : Nat := 0x5550000055000000
def w361 : Nat := 0xfff00000ff000000
def w362 : Nat := 0xff50ff00ff55ff00
def w363 : Nat := 0xc0ccccc0000cccc
def w364 : Nat := 0x3030000033330000
def w365 : Nat := 0xf0f0303030303030
def w366 : Nat := 0xc0c0f0f0f0f0f0f0
def w367 : Nat := 0xcccc0c0c0c0c0c0c
def w368 : Nat := 0xc0c0cccccccccccc
def w369 : Nat := 0x1515151500000000
def w370 : Nat := 0xc0c0c0c000000000
def w371 : Nat := 0x1414141414141414
def w372 : Nat := 0xc0ffc0c0c0ffc0c0
def w373 : Nat := 0xffeaffeaffeaffea
def w374 : Nat := 0xffea0000ffea0000
def w375 : Nat := 0xff150000ff150000
def w376 : Nat := 0xea00ea00ea00ea
def w377 : Nat := 0xffffffffeaeaeaea
def w378 : Nat := 0xffeaff00ffeaff00
def w379 : Nat := 0x1500ff001500ff00
def w380 : Nat := 0xffffffffeaea0000
def w381 : Nat := 0xeaeaeaea00000000
def w382 : Nat := 0xeaeaeaea
def w383 : Nat := 0x15150000ffff0000
def w384 : Nat := 0xeaea0000ffff0000
def w385 : Nat := 0x5555555500000000
def w386 : Nat := 0xeaeaeaeaaaaaaaaa
def w387 : Nat := 0xbfbfbfbfaaaaaaaa
def w388 : Nat := 0xaaaa0000aaaa0000
def w389 : Nat := 0xffffffffc0c00000
def w390 : Nat := 0xeaeaaaaaaaaaaaaa
def w391 : Nat := 0x2a2aaaaa2a2aaaaa
def w392 : Nat := 0x3c3c00003c3c0000
def w393 : Nat := 0x3f0000003f000000
def w394 : Nat := 0x3f0000003f0000
def w395 : Nat := 0x3f3f0000
def w396 : Nat := 0x2a2a00002a2a0000
def w397 : Nat := 0xeaeaffffaaaaaaaa
def w398 : Nat := 0xc0c0ffff00000000
def w399 : Nat := 0x3c3c3c3cfcfcfcfc
def w400 : Nat := 0x3f003f00ff00ff00
def w401 : Nat := 0xeaea0000aaaa0000
def w402 : Nat := 0x3f3f0000ffff0000
def w403 : Nat := 0x3c3c3c3c00000000
def w404 : Nat := 0xf3f3c0c000000000
def w405 : Nat := 0xcfcfc0c000000000
def w406 : Nat := 0xaaeafafaaaeafafa
def w407 : Nat := 0x3300ff003300ff00
def w408 : Nat := 0xffffffffcccc0000
def w409 : Nat := 0x3c3cf0f03c3cf0f0
def w410 : Nat := 0x3f3f0f0f00000000
def w411 : Nat := 0xeaeafafaeaeafafa
def w412 : Nat := 0xc0c0f0f0c0c0f0f0
def w413 : Nat := 0xeaeafafaaaaaaaaa
def w414 : Nat := 0x33003300ff00ff00
def w415 : Nat := 0xeaeafafaaaaafafa
def w416 : Nat := 0xeaeaeeeeaaaaaaaa
def w417 : Nat := 0xc0c0ccccc0c0cccc
def w418 : Nat := 0xeaeaeeeeeaeaeeee
def w419 : Nat := 0xaaeaeeeeaaeaeeee
def w420 : Nat := 0xf00ff000f00ff00
def w421 : Nat := 0xfffffffff0f00000
def w422 : Nat := 0x3c3ccccc3c3ccccc
def w423 : Nat := 0x3f3f333300000000
def w424 : Nat := 0xf000f00ff00ff00
def w425 : Nat := 0xeaeaeeeeaaaaeeee
def w426 : Nat := 0x44000000440000
def w427 : Nat := 0x4444000000000000
def w428 : Nat := 0xd0d0c0c0d0d0c0c
def w429 : Nat := 0xff11ff00ff11ff00
def w430 : Nat := 0x8888cccc8888cccc
def w431 : Nat := 0x50000000500000
def w432 : Nat := 0x5050000000000000
def w433 : Nat := 0x3131303031313030
def w434 : Nat := 0xff05ff00ff05ff00
def w435 : Nat := 0xa0a0f0f0a0a0f0f0
def w436 : Nat := 0xcc44cc00cc44cc00
def w437 : Nat := 0xf050f000f050f000
def w438 : Nat := 0x44440000cccccccc
def w439 : Nat := 0x50500000f0f0f0f0
def w440 : Nat := 0xc000c000c000c0
def w441 : Nat := 0xff0cff0cff0cff0c
def w442 : Nat := 0xff30ff30ff30ff30
def w443 : Nat := 0x5511000055110000
def w444 : Nat := 0xf030f030f030f030
def w445 : Nat := 0xcc000000cc0000
def w446 : Nat := 0x1111000055550000
def w447 : Nat := 0x30303030f0f0f0f0
def w448 : Nat := 0x4444000055550000
def w449 : Nat := 0x5505000055050000
def w450 : Nat := 0xcc0ccc0ccc0ccc0c
def w451 : Nat := 0xf0000000f00000
def w452 : Nat := 0x505000055550000
def w453 : Nat := 0xc0c0c0ccccccccc
def w454 : Nat := 0x5050000055550000
def w455 : Nat := 0xcccccccccccc
def w456 : Nat := 0xf0f0f0f0f0f0
def w457 : Nat := 0xaaeaaaeaaaeaaaea
def w458 : Nat := 0xff3f0000ff3f0000
def w459 : Nat := 0xff330000ff330000
def w460 : Nat := 0xf3f3c0c0f3f3c0c0
def w461 : Nat := 0xccccffff00000000
def w462 : Nat := 0x33330000ffff0000
def w463 : Nat := 0xff0f0000ff0f0000
def w464 : Nat := 0xcfcfc0c0cfcfc0c0
def w465 : Nat := 0xf0f0ffff00000000
def w466 : Nat := 0xf0f0000ffff0000
def w467 : Nat := 0xc0f0f000c0f0f0
def w468 : Nat := 0xc0c0f0f000000000
def w469 : Nat := 0xffccffffff00ff00
def w470 : Nat := 0x3f3f0f0f33330000
def w471 : Nat := 0xc0c0f0f00000f0f0
def w472 : Nat := 0xc0c0cccc00000000
def w473 : Nat := 0x3f3f00000f0f0000
def w474 : Nat := 0x3f3f33330f0f0000
def w475 : Nat := 0xc0cccc00c0cccc
def w476 : Nat := 0xfff0ffffff00ff00
def w477 : Nat := 0xc0c0cccc0000cccc
def w478 : Nat := 0x3f3f000033330000
def w479 : Nat := 0xff33ff00ff33ff00
def w480 : Nat := 0xc0c0c0c00000000
def w481 : Nat := 0xff0fff00ff0fff00
def w482 : Nat := 0x3030303000000000
def w483 : Nat := 0xcc00cccccc00cccc
def w484 : Nat := 0xf000f0f0f000f0f0

def s0_T : Nat := 0x1414141414141414
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x10]
def s0_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w5],[w2,w4,w5],[w4,w6,w1],[w3,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x1010]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x7676767676767676
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s1_QM : List Nat := [0x1,0x8,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w4,w7],[w8,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w6,w1],[w3,w4,w6],[w4,w6,w9],[w10,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x1c1c1c1c1c1c1c1c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x4,0x8,0x10]
def s2_QM : List Nat := [0x1,0x2,0x20,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w11],[w12,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w0,w5],[w13,w6,w5],[w14,w6,w5],[w3,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x6868686868686868
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x20,0x40]
def s3_QM : List Nat := [0x1,0x2,0x4,0x10,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,6,4,5,7,8,9,10,11]]
def s3_d_1 : List (List Nat) := [[w15,w16],[w14,w17],[w18,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 3 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w15,w0,w5],[w4,w6,w16],[w20,w4,w6],[w14,w6,w1],[w4,w17,w5],[w21,w4,w5],[w4,w19,w9],[w18,w6,w5],[w22,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 3) (nx := s3_x_1) (decHints s3_P 6 [0x221100]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 9 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w15,w4,w6,w5],[w4,w6,w0,w5],[w13,w4,w6,w5],[w2,w4,w6,w5],[w14,w4,w6,w5],[w4,w6,w5,w1],[w23,w4,w6,w5],[w3,w4,w6,w5],[w4,w19,w6,w5],[w4,w6,w5,w9],[w24,w4,w6,w5],[w10,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 9) (nx := s3_x_2) (decHints s3_P 12 [0x487465332100]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0xba9874653210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0x7878787878787878
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x8,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x2,0x4,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w15,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w15,w4,w5],[w15,w6,w5],[w15,w5],[w13,w4,w5],[w2,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0x0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x9090909090909090
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,7],[0,1,2,3,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x10,0x80]
def s5_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w10,w14],[w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w14,w6,w5],[w3,w6,w5],[w4,w19,w5],[w10,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x110]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0xe2e2e2e2e2e2e2e2
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x20,0x40,0x80]
def s6_QM : List Nat := [0x1,0x4,0x8,0x10]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0xb8b8b8b8b8b8b8b8
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x8,0x10,0x20,0x80]
def s7_QM : List Nat := [0x1,0x2,0x4,0x40]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s8_QM : List Nat := [0x1,0x10,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w4,w25],[w26,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w14,w4,w6],[w23,w4,w6],[w4,w19,w6],[w24,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x7272727272727272
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x4,0x8,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x1514151415141514
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,4,8,10,12],[0,1,3,5,6,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x4,0x10,0x100,0x400,0x1000]
def s10_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 0x14c014c014c014c0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,2)]),(3,[(3,0,1)]),(2,[(3,0,2)]),(0,[(3,1,2)]),(3,[(3,0,2)]),(1,[(3,0,2)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[6,7,10,12],[0,1,2,3,4,5,8,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x40,0x80,0x400,0x1000]
def s11_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 14 14 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,2,6,14,15,18,10,17,19,20,9,25,23,16],[21,22,12,13,24,26,28,4,5,7,8,11,27,29]]
def s11_d_2 : List (List Nat) := [[w28,w29,w5],[w6,w29,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w31,w32,w28,w5],[w31,w33,w6,w30],[w6,w29,w5,w27],[w34,w6,w5,w27],[w31,w35,w6,w5],[w31,w19,w28,w5],[w31,w19,w6,w30],[w36,w31,w6,w5],[w37,w31,w6,w5],[w6,w38,w5,w27],[w6,w39,w5,w27],[w4,w19,w28,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 7 [0x2650605]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 12 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w40,w31,w6,w5,w27],[w31,w32,w6,w5,w27],[w41,w31,w6,w5,w27],[w31,w33,w6,w5,w27],[w31,w19,w6,w5,w27],[w31,w28,w6,w5],[w31,w6,w30,w5],[w19,w6,w42,w5,w27],[w6,w42,w5,w27],[w4,w35,w6,w5,w27],[w43,w4,w6,w5,w27],[w4,w19,w28,w5,w27],[w4,w19,w6,w30,w27],[w36,w4,w6,w5,w27],[w4,w28,w6,w30,w5],[w37,w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 12) (nx := s11_x_3) (decHints s11_P 58 [0x4b610fbeb510dbcb,0x5b71154000ba4179,0x111b0b6b761b004a,0xb22a90709b93b0c0,0x6b2b25b2b330b2]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 16 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w31,w6,w5,w27],[w4,w19,w6,w5,w27],[w4,w28,w6,w5,w27],[w4,w6,w30,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 16) (nx := s11_x_4) (decHints s11_P 96 [0x470e091b1b4b6445,0xb801e10b2e1a141b,0x32278828380806b5,0xab32b31e29b113b2,0xb31a17b117b07b02,0xbb310e32b331c223,0x3b0b18b118b08b01,0x212e211bb2ab32c3]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 4 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 4) (nx := s11_x_5) (decHints s11_P 15 [0x1293134b32265ae0,0x2]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 0x15c015c015c015c0
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,8,10,12],[0,1,2,3,4,5,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x40,0x80,0x100,0x400,0x1000]
def s12_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x200,0x800,0x2000,0x4000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x4e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 0x7688768876887688
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(1,[(1,0,2)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,9,10,12,13,14],[0,1,2,4,5,6,8,11,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x8,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x800,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 20 20 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1,8,7,4,5,21,20,23,25,22,27,28,6],[38,26,29,30,36,46,11,15,9,24,37,40,43,48,52,53],[57,65,66,74,87,33,35,41,42,44,45,49,50,56,59,61],[62,63,68,69,79,80,81,83,31,32,34,39,51,54,55,58],[60,64,71,72,73,75,76,77,78,14,82,19,12,13,17,18],[47,67,70,84,85,86,88,89,90,91,92,10,16]]
def s13_d_2 : List (List Nat) := [[w44,w0,w27],[w15,w0,w45],[w46,w0,w27],[w15,w47,w30],[w15,w48,w27],[w15,w28,w49],[w15,w50,w27],[w15,w51,w52],[w15,w53,w27],[w21,w54,w27],[w22,w55,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e2]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 11 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w15,w0,w5,w27],[w13,w15,w9,w27],[w2,w15,w1,w27],[w15,w0,w56,w27],[w57,w4,w5,w27],[w15,w0,w1,w27],[w3,w15,w0,w27],[w57,w6,w5,w27],[w15,w0,w9,w27],[w10,w15,w0,w27],[w57,w15,w5,w27],[w57,w0,w5,w27],[w58,w15,w0,w27],[w15,w0,w59,w27],[w60,w15,w0,w27],[w15,w47,w5,w27],[w61,w15,w5,w27],[w15,w0,w30,w27],[w62,w15,w0,w27],[w63,w15,w6,w27],[w21,w15,w6,w27],[w15,w28,w1,w27],[w64,w15,w1,w27],[w15,w6,w49,w27],[w15,w65,w5,w27],[w15,w51,w9,w27],[w31,w15,w9,w27],[w66,w15,w4,w27],[w22,w15,w4,w27],[w15,w4,w52,w27],[w15,w67,w5,w27],[w68,w4,w6,w27],[w21,w4,w0,w27],[w22,w6,w0,w27],[w4,w6,w0,w45],[w4,w6,w47,w30],[w4,w6,w69,w27],[w13,w22,w6,w27],[w13,w22,w4,w27],[w13,w4,w52,w27],[w70,w4,w6,w27],[w21,w2,w4,w27],[w21,w2,w6,w27],[w2,w6,w49,w27],[w71,w4,w6,w27],[w31,w4,w6,w49],[w72,w4,w6,w27],[w4,w6,w73,w27],[w21,w4,w28,w27],[w21,w64,w4,w27],[w74,w4,w6,w27],[w4,w28,w6,w49],[w54,w6,w1,w27],[w75,w6,w1,w27],[w4,w6,w50,w27],[w76,w4,w6,w27],[w22,w51,w6,w27],[w51,w4,w6,w52],[w4,w55,w9,w27],[w32,w4,w9,w27],[w77,w4,w6,w27],[w22,w31,w6,w27],[w4,w78,w6,w27],[w64,w4,w6,w52],[w4,w6,w53,w27],[w79,w4,w80,w27],[w81,w4,w80,w27],[w81,w4,w6,w27],[w81,w4,w27],[w82,w6,w83,w27],[w84,w4,w6,w27],[w84,w6,w83,w27],[w84,w6,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 11) (nx := s13_x_2) (decHints s13_P 63 [0x22aeb2a221b897e2,0x222b220b6b20b220,0x22541a54822b3b20,0x16b7b010b7b04225,0x242513b8b008b2b1]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 73 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := [[w13,w15,w6,w5,w27],[w2,w15,w4,w5,w27],[w15,w4,w6,w56,w27],[w85,w4,w6,w5,w27],[w86,w4,w6,w5,w27],[w15,w4,w0,w5,w27],[w15,w6,w0,w5,w27],[w15,w0,w5,w27],[w15,w4,w6,w1,w27],[w15,w6,w1,w27],[w15,w51,w6,w5,w27],[w31,w15,w6,w5,w27],[w15,w4,w6,w9,w27],[w15,w4,w9,w27],[w15,w4,w28,w5,w27],[w64,w15,w4,w5,w27],[w62,w15,w4,w6,w27],[w13,w4,w0,w5,w27],[w2,w6,w0,w5,w27],[w4,w6,w0,w1,w27],[w4,w6,w0,w9,w27],[w4,w6,w0,w59,w27],[w4,w6,w47,w5,w27],[w61,w4,w6,w5,w27],[w62,w4,w6,w0,w27],[w13,w4,w6,w87,w27],[w88,w4,w6,w5,w27],[w4,w6,w89,w5,w27],[w13,w2,w4,w5,w27],[w13,w2,w6,w5,w27],[w13,w4,w6,w1,w27],[w13,w4,w6,w9,w27],[w13,w4,w9,w27],[w13,w4,w28,w5,w27],[w13,w64,w4,w5,w27],[w62,w13,w4,w6,w27],[w2,w4,w6,w90,w27],[w40,w4,w6,w5,w27],[w4,w91,w6,w5,w27],[w2,w4,w6,w1,w27],[w2,w6,w1,w27],[w2,w51,w6,w5,w27],[w2,w31,w6,w5,w27],[w2,w4,w6,w9,w27],[w62,w2,w4,w6,w27],[w51,w4,w6,w1,w27],[w31,w4,w6,w1,w27],[w21,w4,w6,w27],[w4,w28,w6,w1,w27],[w64,w4,w6,w1,w27],[w4,w6,w49,w27],[w4,w6,w65,w5,w27],[w92,w4,w6,w5,w27],[w51,w4,w6,w93,w27],[w31,w51,w4,w6,w5],[w51,w4,w6,w9,w27],[w4,w6,w55,w5,w27],[w32,w4,w6,w5,w27],[w94,w31,w4,w6,w27],[w31,w4,w6,w9,w27],[w22,w4,w6,w27],[w4,w28,w6,w9,w27],[w64,w4,w6,w9,w27],[w4,w6,w52,w27],[w4,w6,w67,w5,w27],[w95,w4,w6,w5,w27],[w4,w28,w6,w96,w27],[w64,w4,w28,w6,w5],[w4,w54,w6,w5,w27],[w75,w4,w6,w5,w27],[w97,w64,w4,w6,w27],[w4,w80,w6,w27],[w4,w6,w83,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 73) (nx := s13_x_3) (decHints s13_P 328 [0x122a01b2908290,0xb27b3b2b26b0beb1,0xbbcfd0e2acedadd8,0xf71b21b0b65bfb9,0xc3321cdccc0c2e20,0x68283b7ab29bfc2e,0x320dabfc2c2e251f,0x2110fdc29b2cc1d3,0x13c70b4095095b2,0x3c54c4ac0164c3b,0x2d9b1030f01bc20f,0x42b5eb10015025b1,0x650285c80154b2,0x50f533553d540f55,0xb4d1b01100140251,0x446d45d440074021,0x2f4160f44b2433,0x61f7c110c0e066c1,0xf1cc8d7d5d4d3c0c,0x17c90f80f70f7d71,0x8c6cbb006d1c8ddc,0x1013ec11bb70f7c,0xf3c0fb0ffca0f10e,0xf6ce0f09d0110d0,0xe0711bdab1ad9dd,0x5c40f4c2cf0fad2c,0x3d0dcd1012fbdb0f,0xcdcb00cbc0fad81f,0x380f0e010131d11,0xf11cd01f090f011,0x1f9ca1f2d91fe0fe,0x1fe1fd1f2dc1f00b,0x1f01f11f]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 73 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := [[w15,w4,w6,w5,w27],[w4,w6,w0,w5,w27],[w13,w4,w6,w5,w27],[w2,w4,w6,w5,w27],[w4,w6,w1,w27],[w51,w4,w6,w5,w27],[w31,w4,w6,w5,w27],[w4,w6,w9,w27],[w4,w28,w6,w5,w27],[w64,w4,w6,w5,w27],[w62,w4,w6,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 73) (nx := s13_x_4) (decHints s13_P 286 [0x3a004b0e11b07869,0x7b23b892b6b0beb3,0xd4b2ac2eddd8b4b2,0xbfb2b6b0b9b4bbcf,0xdb0cfb6db00f5b75,0x1c33dc00db0e1cc0,0xe1fc0dbfb4b9ecdb,0x2cfb951f33ab0060,0xf4c663c610f61d0d,0x2d04b8db5b30f620,0x5b840f335c0070e1,0x5d4d7750f73d0d2c,0x1d00f7b3b60f776d,0x7cbbbb6c0e050f3d,0xf18dbbbb7d61f2e1,0x80fab70fa331e171,0xb38c0011f0e190f0,0xa0f8c0e311f6c4d8,0xc0f1cb0f5c1e311f,0xd38c011d0f10021f,0xf9d0e38c21f7c5dd,0xd3c10f0caced3321,0x9dcbcba0fad2e16,0xe1cd1f0fcbcbbd0e,0x7d4cfd5c91f81fa1,0x31f0e1a1f03331f,0x339c0e331fbd39c0,0x41f33c1f1cb1fab,0x20fbc39c011d1f10,0x2e39c41ff0f41f8d,0xe00e1f1f2e1e1f11,0x5e360f30fec9b0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 11 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 11) (nx := s13_x_5) (decHints s13_P 25 [0x330b0e0eb00a1b89,0x7b333b0e02b006b,0x8b2e]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 0xeb00eb00eb00eb00
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[8,9,11,13,14,15],[0,1,2,3,4,5,6,7,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x1000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 0xea2aea2aea2aea2a
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,9,11,13,14,15],[0,2,4,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x8,0x20,0x200,0x800,0x2000,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x400,0x1000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0x0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0xaba0aba0aba0aba0
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,8,9,11,13,15],[0,1,2,3,4,6,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x20,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s16_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x400,0x1000,0x4000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0xee20ee20ee20ee20
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,9,10,11,13,14,15],[0,1,2,3,4,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x20,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x100,0x1000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0x8900890089008900
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[8,11,15],[0,1,2,3,4,5,6,7,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x100,0x800,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 8191 3 13 8192 67117057 549755813887 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x7e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0xe300e300e300e300
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[8,9,13,14,15],[0,1,2,3,4,5,6,7,10,11,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x100,0x200,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x7e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x9700970097009700
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,5,[0,1,2],true) := mkSlice (w := 8) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],true),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[8,9,10,12,15],[0,1,2,3,4,5,6,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x100,0x200,0x400,0x1000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x800,0x2000,0x4000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 7 7 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,3,7,4,5,6,9,8,10,12,11,13]]
def s20_d_3 : List (List Nat) := [[w15,w14,w19,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 3 [0x200]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w98,w4,w6,w5,w27],[w58,w4,w6,w5,w27],[w15,w14,w6,w5,w27],[w15,w4,w19,w5,w27],[w99,w4,w6,w5,w27],[w14,w4,w19,w6,w27],[w100,w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 12 [0x432243004200]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 7 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w15,w4,w6,w5,w27],[w14,w4,w6,w5,w27],[w4,w19,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 7) (nx := s20_x_4) (decHints s20_P 74 [0x31e2511590042322,0xb2240055252a3538,0xb3631e0386116031,0xb2a32b3400e600,0x2721e07117020077,0x7]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 3 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 3) (nx := s20_x_5) (decHints s20_P 16 [0x120083e130093224,0x9e]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 0x1cdc1cdc1cdc1cdc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,6,7,10,11,12],[0,1,5,8,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x1000]
def s21_QM : List Nat := [0x1,0x2,0x20,0x100,0x200,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x5e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x78f878f878f878f8
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,11,12,13,14],[0,1,2,8,9,10,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x100,0x200,0x400,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x8e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0xbf8cbf8cbf8cbf8c
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,7,8,9,10,11,12,13,15],[0,1,4,5,6,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x4,0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s23_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x4000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0x0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0x1f0c1f0c1f0c1f0c
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,8,9,10,11,12],[0,1,4,5,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x8,0x100,0x200,0x400,0x800,0x1000]
def s24_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 0xa504a504a504a504
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xcccccccccccccccc,4,[0,2,3],true) := mkSlice (w := 2) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,8,10,13,15],[0,1,3,4,5,6,7,9,11,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x100,0x400,0x2000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000,0x4000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,10,11,12,13,14,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s25_d_2 : List (List Nat) := [[w4,w101,w102],[w103,w5,w102]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 2 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w14,w6,w1,w27],[w4,w6,w5,w104],[w4,w6,w5,w105],[w4,w6,w5,w106],[w4,w107,w6,w5],[w4,w6,w108,w27],[w4,w6,w101,w27],[w109,w6,w5,w27],[w103,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 2) (nx := s25_x_2) (decHints s25_P 2 [0x32]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 9 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w14,w4,w6,w5,w27],[w4,w6,w5,w1,w27],[w23,w4,w6,w5,w27],[w3,w4,w6,w5,w27],[w51,w4,w6,w5,w27],[w4,w6,w5,w27,w110],[w111,w4,w6,w5,w27],[w31,w4,w6,w5,w27],[w4,w6,w30,w5,w27],[w4,w6,w5,w27,w112],[w113,w4,w6,w5,w27],[w62,w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 9) (nx := s25_x_3) (decHints s25_P 42 [0x165014301012201,0x3b012b8701011b0b,0x16b01a9015b4b01,0x7b]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 12 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 12) (nx := s25_x_4) (decHints s25_P 25 [0x987654320e0100,0xab9b8ba0e012e01]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0xf544f544f544f544
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,6,8,10,12,13,14,15],[0,1,3,4,5,7,9,11])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s26_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x200,0x800]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0x1514c0c01514c0c0
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,14,15,18,20,24,26,28],[0,1,2,3,4,5,8,9,10,11,12,13,16,17,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x40,0x80,0x4000,0x8000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x20fe0]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 0xeaeb2a00eaeb2a00
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xffff0000ffff0000,5,[0,1,2,3],true) := mkSlice (w := 16) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (0xff000000ff0000,4,[0,1,2],true) := mkSlice (w := 16) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (0x5555000055550000,4,[1,2,3],true) := mkSlice (w := 16) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (0x303030303030303,3,[0,3,4],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (0xf000f000f000f000,3,[0,1,4],false) := mkSlice (w := 12) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],true),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xff000000ff0000,4,[0,1,2],true),(0x55005500550055,4,[1,2,4],false),(0x5555000055550000,4,[1,2,3],true),(0x303030303030303,3,[0,3,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xf000f000f000f000,3,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[9,11,13,16,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,5,6,7,8,10,12,14,15,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x200,0x800,0x2000,0x10000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 14 14 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,1,2,0,4,5,7,6,11,10,8,9,14,15,17,23],[24,25,16,18,19,20,21,22,13,12,26,27,28,29,30,31]]
def s28_d_4 : List (List Nat) := [[w19,w0,w1,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0xb]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 1 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w6,w0,w5,w1,w27,w114],[w4,w19,w0,w5,w27,w114],[w4,w6,w5,w115,w114],[w4,w19,w6,w1,w27,w114],[w4,w6,w5,w106,w114],[w4,w6,w42,w5,w27,w114],[w6,w42,w5,w27,w114],[w4,w6,w5,w116,w114],[w117,w4,w6,w5,w27,w114],[w4,w19,w9,w27,w114],[w118,w4,w19,w5,w27,w114],[w119,w4,w19,w6,w27,w114],[w4,w120,w6,w5,w27,w114],[w4,w6,w5,w121,w27,w114],[w4,w8,w6,w5,w27,w114],[w4,w6,w122,w5,w27,w114],[w4,w6,w5,w123,w114],[w4,w6,w5,w124,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 1) (nx := s28_x_4) (decHints s28_P 44 [0x1b2658540b1b201b,0x400408400608040b,0x806585a94a94488,0x6]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 18 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w4,w6,w0,w5,w27,w114],[w2,w4,w6,w5,w27,w114],[w4,w6,w5,w1,w27,w114],[w3,w4,w6,w5,w27,w114],[w4,w19,w6,w5,w27,w114],[w4,w6,w5,w9,w27,w114],[w24,w4,w6,w5,w27,w114],[w10,w4,w6,w5,w27,w114],[w4,w6,w5,w27,w102,w114],[w125,w4,w6,w5,w27,w114],[w4,w126,w6,w5,w27,w114],[w118,w4,w6,w5,w27,w114],[w4,w6,w5,w27,w112,w114],[w113,w4,w6,w5,w27,w114],[w4,w6,w127,w5,w27,w114],[w119,w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 18) (nx := s28_x_5) (decHints s28_P 433 [0xb72b0e21b5250e2,0x5733916710440977,0x11557b65104400e2,0xb590b58522529335,0x22744543b0201e21,0x20433916419440b,0x3011008b60122507,0x9b2090b080220293,0x4003b52b0202ab0,0x5cb3301100bb6010,0xb00eb5b55db004b0,0x1440e044b0582426,0x440024fb24338164,0x40540840c3341461,0x10610040201c2488,0x178870500872c330,0x60e15117db0b2726,0xb2733a165140401,0x85a3351504401125,0x440339552921151,0x3a5853511553c651,0x10440332792a350e,0xe357a75b7935176,0x7445164eb0b24261,0xb2433a1601e1011,0x80a3301011507020,0x8005709002921101,0x3a03011004c60133,0x13354742492a300e,0xe304a46b4930146]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 16 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 16) (nx := s28_x_6) (decHints s28_P 40 [0x20b13b27b22b21b2,0xcb1bbab9b8b93321,0xc10cfb16b335b14b,0xa3312c331]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 0xeb3f0000eb3f0000
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,26,27),(1,20,22),(2,18,22),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xffff0000ffff0000,7,[0,1,2,3],true) := mkSlice (w := 16) s29_B s11_B s11_L (by decide +kernel)
def s29_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[16,17,18,19,20,21,24,25,27,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,22,23,26,28])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x400000,0x800000,0x4000000,0x10000000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_7 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x20fe0]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 0x15c0d5c015c0d5c0
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s30_B s12_B s12_L (by decide +kernel)
def s30_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,7,8,10,12,14,15,22,23,24,26,28],[0,1,2,3,4,5,9,11,13,16,17,18,19,20,21,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x40,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x400000,0x800000,0x1000000,0x4000000,0x10000000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x200,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0xae0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0xabffa0f0abffa0f0
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s31_B s16_B s16_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,13,15,16,17,18,19,20,21,22,23,24,25,27,29,31],[0,1,2,3,8,9,10,11,12,14,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x10,0x20,0x40,0x80,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x1000,0x4000,0x4000000,0x10000000,0x40000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0xee332030ee332030
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
def s32_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,13,16,17,20,21,25,26,27,29,30,31],[0,1,2,3,6,7,8,9,10,11,12,14,15,18,19,22,23,24,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x10,0x20,0x2000,0x10000,0x20000,0x100000,0x200000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x10000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x1efe0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 0x8977007089770070
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xffff0000ffff0000,7,[0,1,2,3],true) := mkSlice (w := 16) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],true) := mkSlice (w := 4) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],true) := mkSlice (w := 6) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],true) := mkSlice (w := 5) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (0xf0f00000f0f00000,4,[0,1,3],true) := mkSlice (w := 20) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (0xff000000ff000000,4,[0,1,2],true) := mkSlice (w := 24) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SliceProp true s33_R s33_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],true),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],true),(0x5555555555555555,4,[1,2,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],true),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],true),(0xf000f000f000f00,4,[0,1,4],false),(0xf0f00000f0f00000,4,[0,1,3],true),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xff000000ff000000,4,[0,1,2],true),(0x1111111111111111,3,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_14
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(0,0,1)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,3)]),(2,[(0,0,2)]),(3,[(0,0,2)]),(0,[(0,0,1),(0,1,3)]),(1,[(0,0,2)]),(0,[(0,0,3)]),(1,[(0,1,2)]),(0,[(0,1,3)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,16,17,18,20,21,22,24,27,31],[0,1,2,3,7,8,9,10,11,12,13,14,15,19,23,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x10,0x20,0x40,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x8000000,0x80000000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 27 27 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[2,4,3,6,5,7,8,1,0,9,13,10,14,11,18,21],[29,20,12,27,28,16,30,31,33,34,24,26,32,35,19,36],[37,38,39,17,22,15,23,40,41,25,42]]
def s33_d_5 : List (List Nat) := [[w4,w6,w56,w27,w128,w114],[w86,w4,w6,w56,w27,w114],[w129,w4,w6,w56,w27,w114],[w130,w4,w6,w5,w27,w114],[w58,w86,w4,w6,w27,w114],[w131,w4,w6,w5,w27,w114],[w132,w4,w6,w5,w27,w114],[w86,w4,w6,w5,w133,w114],[w134,w86,w4,w6,w5,w114],[w4,w135,w6,w5,w27,w114],[w136,w4,w6,w93,w27,w114],[w4,w6,w137,w5,w27,w114],[w138,w4,w6,w96,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 7 [0x8745533]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 13 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w15,w4,w6,w56,w27,w114],[w4,w6,w56,w27,w114],[w85,w4,w6,w5,w27,w114],[w15,w4,w6,w5,w27,w128,w114],[w86,w15,w4,w6,w5,w27,w114],[w86,w4,w6,w5,w27,w114],[w15,w51,w6,w5,w27,w114],[w15,w4,w28,w5,w27,w114],[w92,w4,w6,w5,w27,w114],[w51,w4,w6,w93,w27,w114],[w4,w6,w93,w27,w114],[w4,w139,w6,w5,w27,w114],[w95,w4,w6,w5,w27,w114],[w4,w28,w6,w96,w27,w114],[w4,w6,w96,w27,w114],[w140,w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 13) (nx := s33_x_5) (decHints s33_P 373 [0x2b39b38b376350e3,0x56939336336535b3,0x393931e453636565,0xe4656565651e4939,0x730e43750e31e2b5,0xb130b8bbb883ab37,0x9b022010252038ca,0x2002022053ab33cb,0x5533db881c337447,0xe10e322010102ceb,0xc3223366330e0330,0x212003c1b6b1b993,0x662525250e10e521,0x500559654b1b4b1b,0x200274473310019c,0xe36b56b5334c885,0x35c32b3937931b36,0x931e4663660e3939,0xb5e45e61e4939393,0xa113303030b2b0b2,0x1a8850220744711a,0x3022074471001331,0x1b954b34b3536c88,0x7c52b565760e5655,0x5e91e450e690e565,0x2b5e4656565651e4,0x74475003110b2b0b,0xaa1e153a8832002]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 16 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w15,w4,w6,w5,w27,w114],[w51,w4,w6,w5,w27,w114],[w111,w4,w6,w5,w27,w114],[w4,w28,w6,w5,w27,w114],[w125,w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 16) (nx := s33_x_6) (decHints s33_P 297 [0xb439b48b673021e0,0xccb131bb5b377ac7,0x4e03b3b8383b3b31,0x1e23b2e2db2262e2,0x1e03b2e0eb0091e0,0x1e3b67b67b67b67b,0x32c1b0301b5b3212,0x277bc0b435c44c97,0xdb2fbfb838afb30e,0x11b0b990b3e219e2,0xb9110b6baa1b6b1,0x100e12121a1a90b9,0x10e270e141716c10,0x2a3e216e2a18180e,0xe11ea1e10b990b1e,0x21b5b51e190b90b1,0x660b1e0eb0257c1b,0x104baa1b4b111b0b,0x7ec0b45dc4cc6750,0xc0c858a0c50e07,0xb60b6110b3e015e,0x10fc12121e1a1a6,0x180e10e070e14171,0xa1e10b660b1e0a18,0x1e11e0a3e012e01e,0x1e160b60b]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 5 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 5) (nx := s33_x_7) (decHints s33_P 24 [0xe825b29b1e72008b,0x1e71e80cb0bb1e71,0x5e8]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 0xff777070ff777070
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s34_B s26_B s26_L (by decide +kernel)
def s34_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,6,12,13,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31],[0,1,2,3,7,8,9,10,11,15,19,23])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x10,0x20,0x40,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x80,0x100,0x200,0x400,0x800,0x8000,0x80000,0x800000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w4,w6,w5,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0x0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def stop_T : Nat := 0xeaeb3f3f2a003f00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,0,8),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x5555555500000000,7,[1,2,3,4],true) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x55005500550055,7,[1,2,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff00ff00000000,7,[0,1,2,4],true) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x5050505050505050,6,[1,3,4,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x3333333333333333,5,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0x5555000055550000,5,[1,2,3,5],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xffff000000000000,5,[0,1,2,3],true) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf000f000f000f0,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xff00ff0000000000,5,[0,1,2,4],true) := mkSlice (w := 40) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,4,5],true) := mkSlice (w := 12) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,2,4,5],true) := mkSlice (w := 10) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,4,5],true) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x55005500000000,5,[1,2,4],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],false) := mkSlice (w := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,4,[0,1,3,5],false) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x1111111111111111,4,[2,3,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x3333000033330000,4,[0,2,3,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[0,2,3,5],false) := mkSlice (w := 18) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x8888888888888888,4,[2,3,4,5],false) := mkSlice (w := 3) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x303030303030303,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[0,1,2,5],false) := mkSlice (w := 24) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],true) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x44004400440044,4,[2,4,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xf000f00000000000,4,[0,1,4],true) := mkSlice (w := 44) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xcc00cc0000000000,4,[0,2,4],true) := mkSlice (w := 42) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x5500550000000000,4,[1,2,4],true) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x5000500050005000,4,[1,4,5],true) := mkSlice (w := 12) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xf000f000000000,4,[0,1,4],true) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x4400440044004400,4,[2,4,5],true) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],true) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x5555000000000000,4,[1,2,3],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x55000000550000,4,[1,2,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x50005000500050,4,[1,4,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xf0000000f0000000,3,[0,1,5],false) := mkSlice (w := 28) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x303000003030000,3,[0,3,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x101010101010101,3,[3,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xcc000000cc000000,3,[0,2,5],false) := mkSlice (w := 26) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(0x5555555555555555,9,[1,2,3,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xffffffff00000000,8,[0,1,2,3,4],true),(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],false),(0x5555555500000000,7,[1,2,3,4],true),(0x55005500550055,7,[1,2,4,5],false),(0xff00ff00000000,7,[0,1,2,4],true),(0xff00ff00ff00ff00,6,[0,1,2,4,5],true),(0x5050505050505050,6,[1,3,4,5],false),(0x4444444444444444,6,[2,3,4,5],false),(0x3333333333333333,5,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0x5555000055550000,5,[1,2,3,5],false),(0xffff000000000000,5,[0,1,2,3],true),(0xf000f000f000f0,5,[0,1,4,5],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xff00ff0000000000,5,[0,1,2,4],true),(0xff000000ff0000,5,[0,1,2,5],false),(0xf000f000f000f000,5,[0,1,4,5],true),(0xcc00cc00cc00cc00,5,[0,2,4,5],true),(0x5500550055005500,5,[1,2,4,5],true),(0x55005500000000,5,[1,2,4],true),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],false),(0xf0f00000f0f00000,4,[0,1,3,5],false),(0x1111111111111111,4,[2,3,4,5],false),(0x3333000033330000,4,[0,2,3,5],false),(0xcccc0000cccc0000,4,[0,2,3,5],false),(0x8888888888888888,4,[2,3,4,5],false),(0x303030303030303,4,[0,3,4,5],false),(0x505050505050505,4,[1,3,4,5],false),(0xff000000ff000000,4,[0,1,2,5],false),(0xff000000000000,4,[0,1,2],true),(0x44004400440044,4,[2,4,5],false),(0xf000f00000000000,4,[0,1,4],true),(0xcc00cc0000000000,4,[0,2,4],true),(0x5500550000000000,4,[1,2,4],true),(0x5000500050005000,4,[1,4,5],true),(0xf000f000000000,4,[0,1,4],true),(0x4400440044004400,4,[2,4,5],true),(0xcc00cc00000000,4,[0,2,4],true),(0x5555000000000000,4,[1,2,3],true),(0x55000000550000,4,[1,2,5],false),(0x50005000500050,4,[1,4,5],false),(0xf0000000f0000000,3,[0,1,5],false),(0x303000003030000,3,[0,3,5],false),(0x101010101010101,3,[3,4,5],false),(0xcc000000cc000000,3,[0,2,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(0,[(0,0,1),(3,5,3)]),(0,[(0,0,1),(3,5,3),(0,3,4)]),(37,[(3,0,2)]),(1,[(3,0,1),(1,5,3)]),(0,[(0,0,4),(3,5,3)]),(11,[(3,2,3)]),(6,[(0,0,3)]),(0,[(0,0,3)]),(1,[(3,0,1)]),(2,[(3,0,3),(0,2,3)]),(11,[(1,2,3)]),(4,[(0,3,4),(3,0,3)]),(1,[(1,0,2),(1,0,1)]),(5,[(3,0,3),(1,5,1)]),(1,[(1,0,1)]),(1,[(0,1,2),(1,0,1)]),(38,[(3,0,2)]),(4,[(3,0,3),(0,1,3)]),(0,[(0,0,1),(0,5,3)]),(4,[(3,0,3),(1,5,1)]),(0,[(3,0,3),(0,0,1),(0,1,3)]),(0,[(3,1,3),(0,0,1),(0,0,3)]),(4,[(3,0,3),(1,5,1),(0,1,3)]),(5,[(3,0,3),(1,5,1),(0,1,3)]),(1,[(1,0,2),(1,0,1),(0,1,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(3,0,3),(0,1,3)]),(1,[(3,0,2),(1,5,3)]),(0,[(0,1,4),(3,5,3)]),(10,[(3,2,3)]),(6,[(0,1,3)]),(2,[(3,0,3),(0,1,3)]),(10,[(1,2,3)]),(1,[(3,0,2)]),(0,[(0,1,3)]),(5,[(3,0,3),(0,1,3)]),(1,[(0,1,2),(1,0,2)]),(1,[(1,0,2)]),(0,[(0,0,1),(0,1,3)]),(0,[(3,1,3),(0,0,3)]),(8,[(3,0,3)]),(0,[(0,0,1),(2,3,4)]),(2,[(3,0,3),(0,1,2)]),(2,[(0,1,2),(0,5,3),(3,0,3)]),(2,[(3,0,3),(0,1,2),(0,1,3)]),(2,[(3,0,3),(0,1,2),(0,2,3)]),(1,[(0,1,2),(1,5,0)]),(0,[(0,0,1),(3,5,4)]),(10,[(1,0,2)]),(45,[(3,0,2)]),(45,[(3,1,2)]),(3,[(0,1,2),(3,0,4)]),(1,[(0,1,2),(1,5,3)]),(8,[(3,0,3),(0,1,2)]),(8,[(3,0,3),(1,1,2),(0,1,2)]),(41,[(3,0,2)]),(8,[(3,0,3),(0,1,3),(0,1,2)]),(8,[(3,0,3),(0,2,3),(0,1,2)]),(3,[(0,1,2),(0,5,4),(3,0,4)]),(1,[(0,1,2)]),(0,[(0,1,3),(3,5,0)]),(0,[(0,0,3),(3,5,1)]),(1,[(0,1,2),(3,5,4)]),(1,[(1,1,2),(0,1,2)]),(1,[(0,1,2),(3,1,4)]),(1,[(0,1,2),(3,2,4)]),(1,[(1,1,2)]),(1,[(2,1,2),(1,5,0)]),(1,[(2,1,2)]),(1,[(2,1,2),(3,5,4)]),(1,[(3,1,2),(1,5,0)]),(1,[(3,1,2)]),(1,[(3,1,2),(3,5,4)]),(44,[(1,0,2)]),(1,[(1,1,3)]),(3,[(1,1,3),(0,5,4),(3,0,4)]),(8,[(3,0,3),(0,1,3)]),(43,[(3,0,2)]),(1,[(2,1,3)]),(10,[(0,0,2)]),(3,[(0,1,4),(3,5,2),(3,0,4)]),(1,[(0,1,4),(1,5,3)]),(1,[(0,1,4)]),(8,[(3,0,3),(0,2,3)]),(1,[(3,1,4)]),(44,[(1,1,2)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(11,[(0,0,2)]),(3,[(0,2,4),(3,5,1),(3,0,4)]),(1,[(0,2,4)]),(1,[(0,2,4),(1,5,3)]),(1,[(3,2,4)]),(0,[(0,0,1)]),(2,[(0,1,2),(1,5,0)]),(37,[(1,0,1)]),(24,[(0,0,1)]),(41,[(1,0,1)]),(6,[(0,0,1)]),(38,[(1,0,1)]),(2,[(0,1,2)]),(2,[(0,1,3),(0,1,2)]),(2,[(0,2,3),(0,1,2)]),(2,[(0,1,2),(0,5,3)]),(0,[(0,0,1),(1,5,2)]),(7,[(0,0,1)]),(2,[(0,1,2),(3,5,3)]),(8,[(0,1,2)]),(8,[(0,1,3),(0,1,2)]),(8,[(0,2,3),(0,1,2)]),(3,[(0,1,2),(0,5,4)]),(3,[(0,1,2),(3,5,4)]),(4,[(3,1,3)]),(5,[(3,1,3)]),(6,[(0,0,1),(1,0,1)]),(10,[(0,0,3)]),(2,[(0,2,3),(0,1,3),(0,1,2)]),(2,[(0,1,3)]),(6,[(0,0,3),(0,0,1)]),(0,[(3,1,4),(3,0,3),(0,0,1)]),(6,[(3,0,3),(0,0,1)]),(0,[(3,1,3),(3,0,4),(0,0,1)]),(2,[(0,2,3)]),(6,[(0,1,3),(0,0,1)]),(6,[(3,1,3),(0,0,1)]),(0,[(0,3,4),(1,0,1)]),(10,[(0,2,3)]),(11,[(0,2,3)]),(3,[(1,1,3),(0,5,4)]),(8,[(0,1,3)]),(3,[(0,1,4),(3,5,2)]),(2,[(0,1,3),(3,5,2)]),(11,[(3,0,3)]),(0,[(0,0,4),(3,5,1)]),(6,[(1,0,2)]),(8,[(0,2,3)]),(0,[(3,1,3),(3,5,0),(3,0,4)]),(3,[(0,2,4),(3,5,1)]),(2,[(0,2,3),(3,5,1)]),(10,[(3,0,3)]),(0,[(0,1,4),(3,5,0)]),(6,[(1,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,25,27,29,32,33,34,35,36,37,40,41,42,43,44,45,48,49,51,53,54,55,57,59,61,62,63],[0,1,2,3,4,5,6,7,14,15,16,17,18,19,20,21,22,23,24,26,28,30,31,38,39,46,47,50,52,56,58,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x2000000,0x8000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000,0x4000000000,0x8000000000,0x400000000000,0x800000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 193 193 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[25,10,12,11,13,4,15,5,9,28,21,16,1,37,29,17],[44,6,23,14,22,7,27,26,40,32,48,18,3,2,8,19],[38,0,30,20,42,31,35,36,53,24,45,47,149,33,39,34],[50,57,81,67,110,146,113,41,68,145,62,130,46,86,115,116],[91,51,97,69,98,147,139,102,155,151,49,107,108,158,159,160],[94,103,119,122,135,144,60,93,143,109,76,82,89,154,95,96],[123,120,58,114,163,64,111,112,133,141,85,168,173,208,104,117],[161,196,199,201,209,215,219,332,340,438,152,153,157,73,195,200],[210,211,214,220,221,223,247,309,318,336,339,357,376,132,142,193],[194,197,202,203,205,206,213,216,218,222,246,251,267,268,288,293],[300,302,305,335,338,344,356,392,162,198,204,207,212,52,235,240],[256,266,274,295,297,298,301,303,304,310,311,320,324,325,327,329],[331,343,345,346,384,386,389,393,403,510,186,217,224,225,230,233],[234,248,252,265,269,273,277,279,280,292,294,296,307,308,321,323],[330,337,341,342,347,348,349,371,373,378,379,380,381,408,409,411],[461,477,54,78,134,43,164,129,138,156,180,238,241,242,244,245],[249,250,253,257,258,259,275,276,282,285,287]]
def stop_d_4 : List (List Nat) := [[w141,w142,w19,w143,w27],[w144,w145,w127,w116,w146],[w147,w142,w19,w148,w27],[w149,w126,w145,w116,w146],[w150,w6,w5,w151,w152],[w153,w145,w5,w116,w146],[w147,w145,w5,w116,w146],[w154,w126,w145,w116,w146],[w155,w145,w5,w116,w146],[w156,w145,w127,w116,w146],[w157,w6,w145,w116,w146],[w141,w6,w145,w116,w146],[w6,w145,w158,w116,w146],[w159,w145,w9,w27,w146],[w160,w145,w9,w27,w146],[w161,w145,w102,w112,w146],[w162,w145,w9,w27,w146],[w163,w145,w164,w27,w146],[w163,w145,w9,w27,w152],[w165,w19,w145,w27,w146],[w166,w19,w145,w27,w146],[w150,w167,w6,w5,w168],[w166,w150,w19,w27,w146],[w150,w6,w5,w169,w152],[w6,w170,w5,w27,w152],[w142,w171,w6,w5,w116],[w142,w19,w172,w27,w146],[w173,w142,w19,w112,w146],[w174,w142,w19,w102,w146],[w142,w175,w19,w27,w152],[w142,w19,w176,w27,w146],[w177,w178,w19,w114,w146],[w178,w4,w19,w179,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 6 [0xaddb1efb5b5b]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 33 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w142,w180,w6,w5,w27,w146],[w142,w181,w6,w5,w27,w152],[w141,w142,w182,w6,w27,w146],[w142,w183,w6,w5,w184,w152],[w142,w19,w127,w184,w146],[w142,w185,w183,w6,w5,w152],[w142,w183,w19,w127,w27,w146],[w142,w183,w19,w5,w27,w152],[w10,w142,w183,w5,w27,w152],[w141,w186,w142,w19,w27,w146],[w149,w126,w187,w27,w146],[w188,w142,w126,w5,w27,w146],[w142,w126,w189,w5,w27,w146],[w142,w126,w187,w190,w146],[w141,w142,w6,w191,w27,w146],[w142,w19,w143,w127,w27,w146],[w142,w19,w143,w5,w27,w152],[w142,w6,w5,w192,w152],[w141,w142,w6,w143,w5,w27],[w144,w193,w127,w27,w146],[w149,w144,w19,w116,w114,w146],[w149,w144,w43,w19,w114,w146],[w149,w144,w161,w19,w27,w146],[w149,w144,w19,w27,w152,w146],[w142,w161,w194,w5,w27,w146],[w142,w19,w194,w127,w27,w146],[w144,w145,w5,w116,w114,w146],[w144,w161,w145,w5,w27,w146],[w144,w19,w145,w127,w27,w146],[w144,w142,w19,w127,w116,w146],[w144,w43,w142,w19,w127,w146],[w144,w142,w19,w195,w27,w146],[w141,w144,w142,w19,w27,w146],[w196,w144,w142,w5,w27,w146],[w197,w142,w6,w5,w27,w146],[w147,w142,w198,w5,w27,w146],[w142,w199,w6,w5,w200,w152],[w142,w19,w126,w200,w146],[w142,w201,w199,w6,w5,w152],[w142,w199,w19,w126,w27,w146],[w142,w199,w19,w6,w27,w152],[w24,w142,w199,w6,w27,w152],[w147,w202,w142,w19,w27,w146],[w142,w193,w127,w203,w146],[w204,w142,w6,w127,w27,w146],[w142,w205,w6,w127,w27,w146],[w147,w142,w206,w5,w27,w146],[w142,w19,w126,w148,w27,w146],[w142,w19,w6,w148,w27,w152],[w147,w142,w6,w5,w148,w27],[w142,w6,w5,w207,w152],[w142,w161,w208,w6,w27,w146],[w142,w19,w208,w126,w27,w146],[w149,w6,w145,w116,w114,w146],[w149,w161,w6,w145,w27,w146],[w149,w19,w126,w145,w27,w146],[w149,w142,w19,w126,w116,w146],[w149,w43,w142,w19,w126,w146],[w149,w142,w19,w209,w27,w146],[w149,w147,w142,w19,w27,w146],[w149,w210,w142,w6,w27,w146],[w211,w142,w6,w5,w27,w146],[w150,w6,w5,w151,w114,w146],[w142,w161,w6,w5,w151,w146],[w142,w19,w126,w5,w151,w146],[w142,w19,w6,w127,w151,w146],[w142,w19,w6,w5,w151,w152],[w150,w212,w6,w5,w114,w146],[w150,w213,w6,w5,w27,w152],[w142,w6,w214,w5,w27,w152],[w215,w142,w6,w5,w114,w146],[w142,w213,w6,w5,w116,w152],[w142,w213,w19,w164,w27,w146],[w142,w213,w19,w9,w27,w152],[w142,w213,w6,w5,w216,w27],[w142,w213,w6,w217,w5,w27],[w142,w213,w6,w218,w5,w27],[w219,w212,w142,w6,w5,w146],[w142,w213,w6,w5,w220,w27],[w221,w212,w142,w6,w5,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 33) (nx := stop_x_4) (decHints stop_P 127 [0xfbbb0dfb3b3bcb3b,0x5b5b660dbbbbfb,0x5fdb5bcc05dfb003,0xd4d0d0d4d4d0d5b4,0xfc5b5b3b3b6645f4,0x40df5ba40df124f3,0xc55f24f55f9bbcba,0x45f5bfc55fb40dff,0xcfbfb7c5dfb1e05b,0x10dfbdb0e3b5d7c7,0x4d34f5d5b9c34f5b,0xbac24f4d4d0d5d4d,0xdffc63f24f63f2db,0xf5b34f5bfc63fb40,0xd65f6fc6fc6ec665,0xccdb4d4d65f0dfc4,0xd5d5d0d0d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w150,w126,w145,w5,w27,w146],[w150,w6,w145,w127,w27,w146],[w142,w126,w145,w5,w116,w146],[w142,w6,w145,w127,w116,w146],[w142,w161,w145,w9,w27,w146],[w142,w19,w145,w164,w27,w146],[w126,w145,w5,w27,w116,w146],[w6,w145,w127,w27,w116,w146],[w6,w145,w5,w27,w222,w146],[w126,w145,w5,w116,w146],[w156,w145,w5,w116,w114,w146],[w6,w223,w145,w5,w116,w146],[w6,w145,w127,w116,w146],[w154,w6,w145,w116,w114,w146],[w6,w145,w5,w222,w116,w146],[w6,w145,w5,w116,w152,w146],[w159,w6,w145,w5,w27,w146],[w160,w6,w145,w5,w27,w146],[w161,w145,w9,w27,w146],[w161,w145,w5,w27,w102,w146],[w156,w161,w145,w5,w27,w146],[w161,w6,w145,w27,w112,w146],[w154,w161,w6,w145,w27,w146],[w162,w6,w145,w5,w27,w146],[w163,w145,w9,w27,w114,w146],[w163,w126,w145,w5,w27,w146],[w163,w6,w145,w127,w27,w146],[w163,w6,w145,w5,w27,w152],[w19,w145,w164,w27,w146],[w19,w145,w9,w27,w152,w146],[w19,w145,w102,w112,w114,w146],[w19,w145,w127,w27,w102,w146],[w19,w145,w5,w27,w224,w146],[w153,w19,w145,w5,w27,w146],[w147,w19,w145,w5,w27,w146],[w19,w126,w145,w27,w112,w146],[w154,w19,w126,w145,w27,w146],[w19,w155,w145,w5,w27,w146],[w156,w19,w145,w127,w27,w146],[w19,w6,w145,w27,w225,w146],[w157,w19,w6,w145,w27,w146],[w141,w19,w6,w145,w27,w146],[w19,w6,w145,w158,w27,w146],[w142,w6,w226,w5,w27,w152],[w150,w6,w5,w27,w152,w227],[w150,w6,w5,w27,w222,w146],[w150,w6,w5,w222,w116,w146],[w150,w6,w5,w116,w152,w146],[w150,w167,w6,w5,w27,w146],[w150,w6,w5,w27,w114,w168],[w150,w228,w6,w5,w27,w114],[w150,w43,w5,w102,w114,w146],[w150,w43,w6,w112,w114,w146],[w150,w43,w167,w6,w5,w146],[w150,w43,w6,w5,w114,w168],[w150,w43,w228,w6,w5,w114],[w150,w156,w43,w5,w114,w146],[w154,w150,w43,w6,w114,w146],[w150,w43,w6,w5,w152,w146],[w150,w160,w6,w5,w27,w146],[w150,w6,w5,w27,w152,w229],[w150,w6,w5,w27,w230,w146],[w150,w162,w6,w5,w27,w146],[w150,w163,w6,w5,w27,w152],[w150,w19,w164,w27,w146],[w150,w19,w9,w27,w152,w146],[w150,w19,w102,w112,w114,w146],[w150,w19,w127,w27,w102,w146],[w150,w19,w5,w27,w224,w146],[w150,w147,w19,w5,w27,w146],[w150,w19,w126,w27,w112,w146],[w154,w150,w19,w126,w27,w146],[w150,w19,w155,w5,w27,w146],[w150,w156,w19,w127,w27,w146],[w150,w19,w6,w27,w225,w146],[w141,w150,w19,w6,w27,w146],[w150,w19,w6,w158,w27,w146],[w150,w231,w6,w5,w27,w146],[w150,w6,w5,w27,w152,w232],[w150,w6,w5,w27,w233,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 33) (nx := stop_x_4) (decHints stop_P 128 [0x4f3b55f063fcb606,0x73f9e6f9bb1cbfb2,0x9975f83f44f063f0,0x85f075f3b55f3b00,0xa5f90944f95ff6f0,0xe0fb0a5f00907f0,0xffbfb24f24ffb07f,0x4f23f24f24f23f24,0xffb54f93f93f24f2,0x964f603b5b095b64,0xb17ffb54f0e0cb00,0xccc23ffb64f0b5ff,0x73fb40dffce6ffcf,0xf560df44ffc460df,0xc460df75f460df83,0xdff6fb40dffc85ff,0x74f4d560df95f560,0xb0a3ffb0e0cb074f,0x3e5bf]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w150,w6,w5,w169,w114,w146],[w234,w150,w6,w5,w114,w146],[w150,w6,w226,w5,w27,w152],[w150,w147,w6,w5,w27,w146],[w141,w150,w6,w5,w27,w146],[w6,w170,w5,w27,w114,w146],[w150,w6,w5,w27,w152,w235],[w150,w6,w5,w27,w236,w146],[w150,w6,w5,w27,w237,w146],[w238,w150,w6,w5,w27,w152],[w239,w142,w6,w5,w116,w146],[w160,w142,w6,w5,w116,w146],[w142,w162,w6,w5,w116,w146],[w163,w142,w6,w5,w116,w152],[w142,w19,w164,w116,w146],[w147,w142,w19,w5,w116,w146],[w154,w142,w19,w126,w116,w146],[w142,w19,w155,w5,w116,w146],[w156,w142,w19,w127,w116,w146],[w141,w142,w19,w6,w116,w146],[w142,w19,w6,w158,w116,w146],[w142,w240,w6,w5,w222,w146],[w43,w160,w142,w6,w5,w146],[w156,w43,w142,w161,w5,w146],[w154,w43,w142,w161,w6,w146],[w43,w142,w19,w164,w146],[w142,w19,w5,w220,w27,w146],[w142,w19,w6,w218,w27,w146],[w160,w142,w19,w9,w27,w146],[w241,w142,w19,w27,w146],[w173,w142,w19,w5,w27,w146],[w142,w161,w19,w102,w112,w146],[w142,w19,w5,w242,w27,w146],[w174,w142,w19,w6,w27,w146],[w142,w19,w6,w243,w27,w146],[w160,w142,w6,w5,w244,w146],[w245,w160,w142,w6,w5,w146],[w238,w142,w246,w6,w5,w27],[w160,w6,w223,w5,w27,w146],[w247,w6,w5,w27,w152,w146],[w43,w142,w162,w6,w5,w146],[w142,w162,w19,w9,w27,w146],[w163,w142,w19,w164,w27,w146],[w163,w142,w19,w9,w27,w152],[w142,w19,w248,w114,w146],[w142,w175,w19,w27,w114,w146],[w249,w142,w19,w27,w152,w146],[w142,w19,w250,w27,w146],[w142,w19,w251,w27,w114,w146],[w252,w142,w19,w27,w152,w146],[w142,w19,w253,w27,w146],[w166,w142,w19,w27,w146],[w142,w19,w254,w114,w146],[w142,w19,w253,w27,w152,w146],[w142,w19,w126,w218,w27,w146],[w142,w19,w126,w255,w146],[w142,w19,w127,w256,w146],[w142,w19,w127,w220,w27,w146],[w257,w142,w19,w209,w27,w146],[w258,w142,w19,w195,w27,w146],[w142,w175,w6,w5,w27,w152],[w142,w259,w6,w5,w27,w152],[w24,w142,w6,w218,w27,w146],[w142,w260,w6,w5,w27,w152],[w10,w142,w5,w220,w27,w146],[w142,w261,w6,w5,w27,w152],[w262,w142,w263,w6,w5,w146],[w238,w210,w142,w6,w5,w27],[w264,w142,w263,w6,w5,w146],[w142,w265,w6,w5,w27,w152],[w238,w196,w142,w6,w5,w27],[w257,w210,w142,w6,w27,w146],[w196,w258,w142,w5,w27,w146],[w156,w43,w266,w5,w114,w146],[w43,w266,w5,w102,w114,w146],[w43,w6,w266,w112,w114,w146],[w43,w6,w266,w5,w114,w168],[w43,w228,w6,w266,w5,w114],[w154,w43,w6,w266,w114,w146],[w19,w251,w42,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 33) (nx := stop_x_4) (decHints stop_P 123 [0xd5f09f09fc5fc5f,0x3f44f73f0dfbcc1e,0xecec0995ff6f75f8,0xba60df0e01ecc0cc,0xb07ffb7cbba60dff,0x3fcc84f1e0b3ffbf,0xffb93f94f94f84f2,0xdf64f0fba60df54,0xcccbcccbcbfbfb96,0xe5f10ddc0dfbfbdb,0x4ffba4f1e0e5f1dc,0xd0dbbbb5efba4fa,0x60df0da3fb5ffbbb,0xbdbccccdbdbfbfba,0xddcdbdb0dfbdbfbd,0x5dfb9c2e07cbbdc0,0x5b5bbb0dfbdb2e3b,0x4d4de5f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w19,w42,w267,w27,w114,w146],[w166,w19,w42,w27,w114,w146],[w19,w42,w254,w114,w146],[w42,w9,w27,w114,w268,w146],[w19,w266,w102,w112,w114,w146],[w19,w42,w127,w27,w224,w146],[w19,w126,w42,w27,w225,w146],[w6,w266,w5,w27,w114,w168],[w228,w6,w266,w5,w27,w114],[w6,w266,w5,w27,w114,w269],[w6,w266,w270,w5,w27,w114],[w6,w266,w5,w27,w114,w271],[w6,w266,w272,w5,w27,w114],[w273,w6,w5,w27,w114,w146],[w6,w266,w5,w27,w236,w146],[w150,w6,w5,w274,w114,w146],[w275,w150,w6,w5,w114,w146],[w150,w6,w223,w5,w116,w146],[w163,w6,w223,w5,w116,w146],[w4,w171,w6,w5,w116,w114],[w43,w276,w5,w102,w114,w146],[w43,w6,w276,w112,w114,w146],[w43,w6,w276,w5,w114,w168],[w43,w228,w6,w276,w5,w114],[w156,w43,w276,w5,w114,w146],[w154,w43,w6,w276,w114,w146],[w6,w276,w5,w27,w114,w168],[w228,w6,w276,w5,w27,w114],[w19,w276,w102,w112,w114,w146],[w4,w19,w172,w27,w114,w146],[w173,w4,w19,w112,w114,w146],[w174,w4,w19,w102,w114,w146],[w6,w276,w5,w27,w114,w277],[w278,w6,w276,w5,w27,w114],[w245,w6,w276,w5,w114,w277],[w245,w278,w6,w276,w5,w114],[w6,w276,w5,w27,w236,w146],[w279,w6,w223,w5,w27,w146],[w4,w19,w280,w27,w114,w146],[w166,w117,w4,w19,w27,w146],[w150,w6,w5,w27,w114,w281],[w150,w282,w6,w5,w27,w114],[w162,w6,w223,w5,w27,w146],[w163,w4,w19,w251,w27,w114],[w4,w19,w176,w27,w114,w146],[w283,w4,w19,w27,w114,w146],[w4,w19,w284,w27,w114,w146],[w178,w4,w19,w114,w146],[w6,w276,w5,w27,w114,w285],[w6,w286,w276,w5,w27,w114],[w6,w276,w5,w27,w114,w287],[w6,w276,w5,w288,w27,w114]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 33) (nx := stop_x_4) (decHints stop_P 35 [0xb0edb0eebcceba3f,0x3fd5f11ebdbdbfbf,0xba4fcda3f94f84fb,0xbebeb29f2baa19fd,0x2bebeb0dfbd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2) ++ stop_d_5_3)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 292 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w142,w6,w5,w289,w114,w146],[w142,w181,w6,w5,w27,w114,w146],[w290,w142,w6,w5,w27,w152,w146],[w142,w182,w6,w127,w27,w146],[w142,w182,w6,w5,w27,w152,w146],[w142,w183,w6,w5,w184,w114,w146],[w186,w142,w6,w5,w184,w152,w146],[w142,w19,w5,w184,w114,w146],[w10,w142,w5,w184,w114,w146],[w142,w126,w6,w5,w184,w146],[w142,w6,w127,w5,w184,w146],[w142,w6,w5,w184,w152,w146],[w142,w185,w183,w6,w5,w114,w146],[w186,w142,w185,w6,w5,w152,w146],[w142,w6,w5,w291,w114,w146],[w186,w142,w183,w6,w5,w27,w152],[w142,w183,w19,w5,w27,w114,w146],[w10,w142,w183,w5,w27,w114,w146],[w142,w183,w6,w127,w5,w27,w146],[w142,w183,w6,w5,w27,w152],[w186,w142,w19,w127,w27,w146],[w186,w142,w19,w5,w27,w152,w146],[w10,w186,w142,w5,w27,w152,w146],[w141,w186,w142,w6,w5,w27,w146],[w238,w186,w142,w6,w5,w27,w152],[w149,w126,w292,w5,w27,w146],[w149,w6,w187,w27,w114,w146],[w142,w161,w126,w292,w5,w27,w146],[w293,w142,w126,w292,w5,w27,w146],[w142,w126,w187,w5,w27,w146],[w142,w126,w187,w27,w146],[w142,w6,w5,w190,w114,w146],[w142,w6,w187,w127,w27,w146],[w142,w6,w187,w190,w114,w146],[w142,w6,w294,w187,w27,w146],[w295,w142,w6,w5,w27,w146],[w142,w6,w191,w127,w27,w146],[w142,w6,w191,w5,w27,w152,w146],[w142,w19,w143,w5,w27,w114,w146],[w142,w6,w5,w192,w114,w146],[w142,w6,w143,w127,w5,w27,w146],[w142,w6,w143,w5,w27,w152],[w144,w193,w5,w27,w114,w146],[w144,w6,w127,w296,w27,w146],[w149,w144,w19,w27,w114,w146],[w149,w144,w6,w5,w27,w152,w146],[w142,w19,w194,w5,w27,w114,w146],[w144,w19,w145,w5,w27,w114,w146],[w144,w142,w19,w5,w116,w114,w146],[w144,w43,w142,w19,w5,w114,w146],[w144,w142,w161,w19,w5,w27,w146],[w144,w142,w19,w127,w27,w146],[w144,w142,w19,w297,w27,w114,w146],[w144,w142,w19,w5,w27,w152,w146],[w144,w142,w6,w195,w5,w27,w146],[w141,w144,w142,w6,w5,w27,w146],[w142,w298,w126,w5,w27,w146],[w142,w198,w126,w5,w27,w146],[w142,w198,w6,w5,w27,w152,w146],[w142,w199,w6,w5,w200,w114,w146],[w202,w142,w6,w5,w200,w152,w146],[w142,w19,w6,w200,w114,w146],[w24,w142,w6,w200,w114,w146],[w142,w126,w6,w5,w200,w146],[w142,w6,w127,w5,w200,w146],[w142,w6,w5,w200,w152,w146],[w142,w201,w199,w6,w5,w114,w146],[w202,w142,w201,w6,w5,w152,w146],[w142,w6,w5,w299,w114,w146],[w202,w142,w199,w6,w5,w27,w152],[w142,w199,w19,w6,w27,w114,w146],[w24,w142,w199,w6,w27,w114,w146],[w142,w199,w126,w6,w5,w27,w146],[w142,w199,w6,w5,w27,w152],[w202,w142,w19,w126,w27,w146],[w202,w142,w19,w6,w27,w152,w146],[w24,w202,w142,w6,w27,w152,w146],[w147,w202,w142,w6,w5,w27,w146],[w238,w202,w142,w6,w5,w27,w152],[w142,w6,w5,w203,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 800 [0x1b45f03d0e097b8b,0xb45f6b8c3d27f55f,0xf0901b1b661155f6,0xd8c63f3bcc00b334,0x91ecb3b963f3dcc3,0xcbdbcb993b3bcb3b,0xbdccbfbcbcb65f3b,0xbcbcccbacaccb3b3,0xfb1e9ac7b7b0ddcc,0x99cbcb7b7bac95d9,0xbcb3bcbcb65fcb3b,0x9dcdcfc3d7b7b0df,0xccc3b3b4d4dfbfb9,0x9e6fecccec3de6f8,0x3dcbcb99cbcb7b8b,0xf319e6f63f5b6b3b,0x3fbb383f344ffb73,0xb4d4d5b5b6b6bfb7,0xb5b95b983f44f1b1,0xe1360e16cbcb5bf,0x673f0ecb65fdbcb3,0xc675ffb3b3b6cb3b,0xf3dc5bfb944f3dcd,0xd34fbbbbd30df83,0xc5b8c4d4dec75fbc,0x65b5b6f30df0e6a,0x685f6ac6ac1e685f,0xfac365b60e0ac5b6,0xb95f0240dfcc9cf6,0x7c685f02e600e6f,0xc0e0335b5b0fb7c0,0x1e61e35b05b0cc09,0x7ccc0fb7c06e685f,0x5b7c5b7c5b5b7c9c,0xb05b0fccc0a5f9c0,0xdb07b7b9ccc9ccc5,0x3d7b7b007b7b09c,0x5bfb0113063602e6,0xcfc5b0e01b61b65b,0xa5f09cdb002d009,0x8d09c00cc09cfb0,0x1fb0600e63036366,0x33005b0e0665b5b1,0xd665bbb1b61b60bb,0x1b1b11001001bbd,0x9db15b00b027f07f,0xdbdb1e7b93fcb23f,0x7b7b4ddb4d9c7b7b,0xb023f4d4d54f3d4d,0x6b6b5b5b64f8cdbb,0x54f4d8d5b5bfd93f,0xb3b6cb661b1b8d4d,0xbcb5b6617f6cb693,0xf6617f63b6cb0e65,0x640dfcb5b5b6f30d,0xdfcba2fcb740dfcb,0x40dfa3f74fb5f840,0xbc5f27fb40dfc5fb,0xd5f1109fa2fcb5b5,0x3cb684ffcb3f9a2f,0xce5fb5fb3f9db94f,0x9f1a4ffc74ffc9c,0xf0ecb7ca3f84f3dd,0x4f623fcbcbdb11d5,0xfe5fcb740df6cb69,0xcb5bf0f329f19fa4,0xbc5f693f9dc19f9c,0xdf5b30dc0dc19f5,0x7fbbbb3e0df19f2e,0x3663329f5b64f0b0,0x661b1b335b5b663,0xdf0db90b14e0df90,0x5e0df3ddb3d8c5e0,0x1e0cb00accbcb0e0,0xacfb0039f0acdbac,0xcacacdb0ecb0e08d,0xfb1e0acac7b7b0dd,0xb7b7b0ac39f0ac5d,0xb7b0d0e0cb00d00c,0xd00fbfbdc8dfc3d7,0x3d7e0df8cdb004d4,0x7b8b07e0dfecdbec,0xf5b6b03d0e0accb0,0xe0df1307e0df5e0d,0xffb7c159f149ffb8,0x4d4d5b5b6b6b8e0d,0xb05bfb59f49f1b1b,0x313160e36ac05b05,0x68e0df0e039f9c01,0x18dfd637ffb00600,0xdf59f1dc5bfb049f,0xbc5d4e0df7c7c350,0xb7b5b8c4d4dec37f,0xb3bdb997b7bdb3b7,0x3b3d7b7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w142,w193,w126,w5,w27,w146],[w142,w193,w6,w127,w27,w146],[w142,w193,w5,w203,w114,w146],[w142,w300,w193,w5,w27,w146],[w142,w193,w127,w27,w146],[w301,w142,w6,w5,w27,w146],[w142,w161,w6,w127,w296,w27,w146],[w302,w142,w6,w127,w296,w27,w146],[w142,w206,w126,w5,w27,w146],[w142,w206,w6,w5,w27,w152,w146],[w142,w19,w6,w148,w27,w114,w146],[w142,w126,w6,w5,w148,w27,w146],[w142,w6,w5,w207,w114,w146],[w142,w6,w5,w148,w27,w152],[w142,w19,w208,w6,w27,w114,w146],[w149,w19,w6,w145,w27,w114,w146],[w149,w142,w19,w6,w116,w114,w146],[w149,w43,w142,w19,w6,w114,w146],[w149,w142,w161,w19,w6,w27,w146],[w149,w142,w19,w126,w27,w146],[w149,w142,w19,w303,w27,w114,w146],[w149,w142,w19,w6,w27,w152,w146],[w149,w142,w209,w6,w5,w27,w146],[w149,w147,w142,w6,w5,w27,w146],[w304,w142,w6,w127,w27,w146],[w150,w6,w5,w27,w305,w114,w146],[w306,w142,w6,w5,w27,w114,w146],[w142,w161,w6,w5,w27,w305,w146],[w142,w19,w126,w5,w27,w305,w146],[w142,w19,w6,w127,w27,w305,w146],[w142,w6,w5,w305,w224,w146],[w142,w6,w5,w305,w225,w146],[w307,w142,w161,w6,w5,w27,w146],[w307,w142,w19,w126,w5,w27,w146],[w307,w142,w19,w6,w127,w27,w146],[w308,w142,w6,w5,w116,w114,w146],[w308,w142,w161,w6,w5,w27,w146],[w308,w142,w19,w126,w5,w27,w146],[w308,w142,w19,w6,w127,w27,w146],[w219,w308,w142,w6,w5,w27,w146],[w221,w308,w142,w6,w5,w27,w146],[w142,w19,w6,w5,w151,w114,w146],[w142,w126,w6,w5,w151,w146],[w142,w6,w127,w5,w151,w146],[w142,w6,w5,w151,w152],[w150,w213,w6,w5,w27,w114,w146],[w142,w6,w214,w5,w27,w114,w146],[w142,w213,w6,w5,w116,w114,w146],[w142,w213,w161,w6,w5,w27,w146],[w142,w213,w19,w9,w27,w114,w146],[w142,w213,w19,w126,w5,w27,w146],[w142,w213,w19,w6,w127,w27,w146],[w142,w213,w19,w6,w5,w27,w152],[w142,w213,w6,w5,w164,w27,w146],[w142,w213,w6,w5,w9,w27,w152],[w142,w309,w6,w5,w27,w114,w146],[w142,w213,w6,w5,w121,w27,w146],[w142,w213,w6,w5,w310,w27,w114],[w24,w142,w213,w6,w127,w27,w146],[w24,w142,w213,w6,w5,w27,w152],[w142,w311,w6,w5,w27,w114,w146],[w142,w213,w6,w122,w5,w27,w146],[w142,w213,w6,w312,w5,w27,w114],[w10,w142,w213,w126,w5,w27,w146],[w10,w142,w213,w6,w5,w27,w152],[w219,w142,w213,w6,w5,w27,w146],[w221,w142,w213,w6,w5,w27,w146],[w150,w6,w145,w5,w27,w114,w146],[w142,w6,w145,w5,w116,w114,w146],[w142,w161,w6,w145,w5,w27,w146],[w142,w19,w145,w9,w27,w114,w146],[w142,w19,w126,w145,w5,w27,w146],[w142,w19,w6,w145,w127,w27,w146],[w6,w145,w5,w27,w116,w114,w146],[w6,w145,w5,w116,w114,w146],[w161,w6,w145,w5,w27,w146],[w163,w6,w145,w5,w27,w114,w146],[w19,w145,w9,w27,w114,w146],[w19,w145,w5,w27,w102,w114,w146],[w19,w126,w145,w5,w27,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 720 [0xb61b0e61961690e6,0xe60e5b9fb0e9331,0xbbb11617f3b2e63b,0xbdb3bfbbbbb0e3bb,0xb3b0e5b3b5b3bfc3,0x9db3bdb3b99dbfc3,0xfb3b3bce0df3bdb9,0x6191613bdc3bdbdb,0x335b0e9fb92e690e,0x1e1617f1e65b5b99,0xfdb3bfbbbbb3b5e6,0x3b5b3bfcfc3bce0d,0xbb5b5bbbdbbbfc5b,0x11db5bdb5b5bbb5b,0xf665b7c001b61b6,0xbfcdbde0dfcb17c2,0x93993fb0cf750df3,0x27ffe0df9331b1b9,0x2d9cac47f35b90b9,0x8c9c47f2cf7c91cf,0x7b7b4d9cdb9c1e7b,0xf0df3d4d7b7b4ddb,0x1cf6b6b5b5b4d4d3,0xd3f0df4ddc5b5bdc,0xcf640dfac1b1bdc4,0xfcf5f2da2f4cf313,0x5f2ddb169fcb6b4f,0x74ffc2dcc5cfb5ff,0xfb4f1dd3cf36cffc,0xc9c334cfac00bba3,0xdf6ac669f647faca,0x9f06f6cf5cfac840,0xdc06fdbcb5bf0f17,0x8d06f5bc5f61cf2d,0xdf06f7cf5b19fd9,0x2cf0bfe0df7c7cef,0xb5b6611661179f5b,0xc6ab9cdb91bab8b5,0x8c8cdd3bdb620f09,0x8c8c4d3dbc7bacdb,0xeab4d3dbc7bcb9c,0xd6cbcb0fc6ac00fc,0xb05b6ac005b0e6b3,0xf0df6bb5b05b6cbc,0xcf8cfdb657ffc7bf,0xd57f0e6bc1e6acf9,0xe9c8cf5b5becec5,0xdb9cf0d57f6bc1e6,0xe6dbdb5b5becec66,0xc5d0d0dacf5e6ec6,0xc5bbcbc5bfc4d4df,0xc5bbcbc5bfc4d4df,0x1dfff0df4dbcece,0x1b9ab7b8b501df04,0xf07b701df7b601df,0x51f57f6b6c6b801d,0x667f89f01ccdbfb1,0xf3bdd632f8cf020f,0x601df501df642f9c,0x6c67fec801dfacf6,0xb167f0d89fccdb6b,0xdb116f10fdb6b6c1,0x30d16f0b10fdb16f,0x9c326fcc9c6b6c1b,0x165d26f0bcc9c26f,0x36e01df5d020f99f,0x6011df0d9ddf01df,0x7f060f0a9fcbcb96,0x7b0bcf3bf5fb3f7,0x970fb4f084f96ccf,0xfbb9fa2ffbcb0b9f,0x9f06a9f0611df011,0xac3240df3fcbcf6,0xb1fcccf94f3b677f,0xfd9f7bc9f750df1c,0xdcf09b3f3b6911d,0x11dff5f0b11df3b0,0xe0ecf007b07b7bc,0x90036f0fcfe11df,0x221df2e070f121df,0xe9f00321df0984f9,0x7f00f9fb4f046f99,0xba7f97f0af65b5b8,0xcb056f0b21df90f3,0x7f0e0321df1e0fb0,0xf1011360dfa2ffb9,0x2ffb00b7f0fbfba2,0x2fc7f3e9ffc066fa,0xa9f0966076fd7fa,0xb0fcfc00dcfc9f1e,0xaf909231df9a7f05,0xc4f002af69f01]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w156,w19,w145,w5,w27,w114,w146],[w19,w6,w223,w145,w5,w27,w146],[w19,w6,w145,w27,w112,w114,w146],[w19,w6,w145,w127,w27,w146],[w154,w19,w6,w145,w27,w114,w146],[w19,w6,w145,w5,w27,w152,w146],[w126,w6,w145,w5,w27,w146],[w126,w145,w5,w27,w146],[w6,w145,w127,w5,w27,w146],[w6,w145,w127,w27,w146],[w150,w142,w6,w5,w116,w114,w146],[w150,w43,w142,w6,w5,w114,w146],[w150,w142,w161,w6,w5,w27,w146],[w150,w142,w19,w126,w5,w27,w146],[w150,w142,w19,w6,w127,w27,w146],[w142,w6,w226,w5,w27,w114,w146],[w150,w263,w6,w5,w27,w114,w146],[w150,w6,w5,w27,w114,w146,w227],[w150,w142,w6,w5,w27,w152,w146],[w150,w6,w5,w27,w116,w114,w146],[w150,w6,w5,w116,w114,w146],[w150,w43,w6,w5,w27,w114,w146],[w150,w43,w6,w5,w114,w146],[w150,w161,w6,w5,w27,w146],[w150,w6,w5,w27,w114,w146,w229],[w150,w163,w6,w5,w27,w114,w146],[w150,w19,w9,w27,w114,w146],[w150,w19,w5,w27,w102,w114,w146],[w150,w19,w126,w5,w27,w146],[w150,w156,w19,w5,w27,w114,w146],[w150,w19,w6,w27,w112,w114,w146],[w150,w19,w6,w127,w27,w146],[w154,w150,w19,w6,w27,w114,w146],[w150,w19,w6,w5,w27,w152,w146],[w150,w6,w5,w27,w313,w114,w146],[w150,w6,w314,w5,w27,w114,w146],[w150,w6,w266,w5,w27,w146],[w150,w6,w5,w27,w114,w146,w232],[w150,w6,w226,w5,w27,w114,w146],[w150,w126,w6,w5,w27,w146],[w150,w6,w127,w5,w27,w146],[w150,w6,w5,w315,w27,w114,w146],[w150,w6,w5,w27,w114,w146,w235],[w316,w150,w6,w5,w27,w114,w146],[w238,w150,w6,w5,w27,w114,w146],[w150,w6,w5,w27,w152,w146],[w142,w161,w6,w5,w27,w116,w146],[w142,w19,w126,w5,w27,w116,w146],[w142,w19,w6,w127,w27,w116,w146],[w142,w19,w6,w5,w27,w222,w146],[w142,w161,w6,w5,w116,w146],[w163,w142,w6,w5,w116,w114,w146],[w142,w19,w9,w116,w114,w146],[w142,w19,w126,w5,w116,w146],[w156,w142,w19,w5,w116,w114,w146],[w142,w19,w6,w127,w116,w146],[w154,w142,w19,w6,w116,w114,w146],[w142,w19,w6,w5,w222,w116,w146],[w142,w19,w6,w5,w116,w152,w146],[w142,w6,w5,w27,w222,w146],[w317,w142,w6,w5,w116,w114,w146],[w142,w240,w6,w5,w116,w114,w146],[w142,w126,w6,w5,w116,w146],[w142,w6,w127,w5,w116,w146],[w142,w6,w5,w222,w116,w146],[w142,w6,w5,w116,w152,w146],[w318,w6,w5,w27,w114,w146],[w43,w142,w161,w6,w5,w146],[w43,w142,w19,w9,w114,w146],[w43,w142,w19,w126,w5,w146],[w43,w142,w19,w6,w127,w146],[w221,w142,w19,w5,w27,w146],[w219,w142,w19,w6,w27,w146],[w160,w142,w19,w6,w5,w27,w146],[w163,w142,w161,w6,w5,w27,w146],[w142,w161,w19,w9,w27,w146],[w142,w161,w19,w5,w27,w102,w146],[w156,w142,w161,w19,w5,w27,w146],[w142,w161,w19,w6,w27,w112,w146],[w154,w142,w161,w19,w6,w27,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 817 [0x460dfb11dfe7fa2f,0xdf60f60f7f35b46f,0x130360df319fcc11,0xf12afa2fc7ff9ffc,0xe066077f03b0831d,0x5b0fcfc00ecfd9f0,0xd7f0094f3bb21df0,0xdf0931df0f7f3b3b,0xe11dfb31dfa2fa31,0x7f1c4f5b87f560df,0x66f56f5b00fc36f2,0xfb01e65b9001e609,0x665b95b9fc9fc909,0x9fc909fb03e65b5b,0xbe65b5b95b5b9fc,0x63e5b05b5b0fc0fc,0x5e65b5b03bfb0906,0x65b05b0fc0fc05b0,0xfc3bfc3b03bfb03e,0xbe65b5b3b5b5b3b,0x93e5b05b5b0fc0fc,0xc00a9fac3660f6c9,0xb8bcbcb077fcb16a,0xd31dfc31df1b9ab7,0xfc31df6b96b060f,0x90d4f501dfd31df6,0xb008f0f31df0e090,0x8f4af241df3af00c,0x28f3b18f0928f1,0xb09841df38f641df,0xf058f5af0e048f3,0xf0cbc3f2e0906c06,0x4f86f00e41dfd41d,0xb1e0cb000ecb0cbe,0xfcbfb006af0cbfbc,0xafd3fcbf4f18f096,0x9092e09ac060a9f7,0xfcb5ba6f0068f8af,0xcbf4f28f88f48f78,0xcbcb6077f9af68f,0x88f3b3bd3f3e0cb,0xa6f5af5bbafcbaaf,0x4fd41df0058f08f6,0xdf9009908b0996fe,0xdf0061dff51dfe51,0xc361df09261df161,0xcb00b6f91e09ac9a,0xb05f0e0cb0900cb0,0x1dfcb0ac3b661df8,0xdf961df00861df76,0xdff51df9061dfa61,0x61df761df0099361,0x9c32fc9f8c7b00a,0x1db3bdb42fd9f39c,0x1b051f7bd4f911df,0x907b07b07b0bbdb,0xc61df08cb61df0e,0xdbfb00e61dfd61df,0xf00edb00cc0db009,0xdc0dbdbfb00f61d,0xe095cf0e0dcf0bcf,0x9c071df90932f1,0x11df271dfdb171df,0xb00ecf0ccfcafecb,0xb0042f0e03b0e5f3,0xdb471df0caf3b3bd,0xf171dfece11dfdaf,0x9db51f00f31dffc,0x61df3d008c08f36f,0xb96c6c51f7b09dce,0x7b4d3d3d7b07b00b,0xe099c7b7b671df0e,0x7b7b9c9005d99c91,0xd0db0e03b0900db,0xe099671df0e7bdb0,0xd7b7b3d7b4d3d7b0,0x4d3d3d0099801df3,0xf03d0e097b8b004d,0x1f051f951f61f051,0xe090ab0ab0ab51f5,0x971df015f9771df0,0xfb000ecc0cccc0cc,0xc960df0e0cc009cc,0x960dfccfb00eaf0c,0x32f032f932f032f0,0x8c6cf0e0fc0fc32f,0xf001f90901f0e08c,0xf042f3b42f042f01,0x4f3b00fc0fc42f42,0x3b0011f08c8c3b0a,0xfbb0bb0bb11f011f,0xbb00bb1e0bb0e0fa,0xc00907c9000bf2e0,0x221df0bb01b7c997,0xf00771dfc61dfc3f,0xf10101090f0b091b,0xe0ddfb00321df0b9,0xb01bf0e0e71dffb0,0xce9f3ddfbfbdd00f,0xdfdd98f51ff71df7,0xf115f7c46f3dd181,0xfdd98f51fa8fbbf9,0x71dfbb87f1dd381d,0x9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w221,w142,w161,w5,w27,w146],[w219,w142,w161,w6,w27,w146],[w142,w161,w6,w5,w27,w244,w146],[w142,w161,w6,w5,w244,w146],[w245,w142,w161,w6,w5,w146],[w142,w246,w6,w5,w27,w146],[w160,w142,w161,w6,w5,w27,w146],[w160,w142,w6,w5,w27,w146],[w238,w142,w161,w6,w5,w27,w146],[w247,w6,w5,w27,w114,w146],[w142,w6,w5,w319,w114,w146],[w142,w162,w19,w6,w5,w27,w146],[w163,w142,w19,w9,w27,w114,w146],[w163,w142,w19,w126,w5,w27,w146],[w163,w142,w19,w6,w127,w27,w146],[w163,w142,w19,w6,w5,w27,w152],[w163,w142,w162,w6,w5,w27,w146],[w142,w162,w6,w5,w27,w146],[w163,w142,w126,w6,w5,w27,w146],[w163,w142,w6,w127,w5,w27,w146],[w163,w142,w6,w5,w27,w152],[w249,w142,w19,w27,w114,w146],[w252,w142,w19,w27,w114,w146],[w320,w142,w19,w27,w114,w146],[w142,w19,w164,w27,w146],[w142,w19,w321,w27,w114,w146],[w142,w19,w9,w27,w152,w146],[w142,w19,w102,w112,w114,w146],[w142,w19,w127,w27,w102,w146],[w142,w19,w5,w27,w224,w146],[w125,w142,w19,w127,w27,w146],[w147,w142,w19,w6,w5,w27,w146],[w154,w142,w19,w126,w6,w27,w146],[w142,w19,w126,w322,w27,w146],[w219,w142,w19,w126,w27,w146],[w142,w19,w126,w5,w27,w123,w146],[w142,w19,w209,w5,w27,w146],[w147,w142,w19,w126,w5,w27,w146],[w147,w142,w19,w5,w27,w146],[w142,w19,w126,w27,w112,w146],[w113,w142,w19,w126,w27,w146],[w142,w19,w126,w297,w27,w146],[w154,w142,w19,w126,w27,w146],[w142,w19,w5,w256,w114,w146],[w142,w19,w303,w127,w27,w146],[w142,w19,w155,w5,w27,w146],[w156,w142,w19,w127,w5,w27,w146],[w156,w142,w19,w127,w27,w146],[w142,w19,w6,w27,w225,w146],[w141,w142,w19,w6,w5,w27,w146],[w142,w19,w127,w323,w27,w146],[w221,w142,w19,w127,w27,w146],[w142,w19,w6,w127,w27,w124,w146],[w142,w19,w6,w195,w27,w146],[w141,w142,w19,w6,w127,w27,w146],[w141,w142,w19,w6,w27,w146],[w142,w19,w6,w255,w114,w146],[w142,w19,w6,w158,w27,w146],[w142,w246,w6,w5,w27,w152,w146],[w279,w142,w6,w5,w27,w152,w146],[w142,w19,w209,w5,w27,w152,w146],[w258,w142,w19,w5,w27,w152,w146],[w142,w19,w6,w195,w27,w152,w146],[w257,w142,w19,w6,w27,w152,w146],[w142,w6,w5,w248,w114,w146],[w142,w175,w6,w5,w27,w114,w146],[w249,w142,w6,w5,w27,w152,w146],[w142,w6,w5,w253,w27,w146],[w166,w142,w6,w5,w27,w146],[w142,w6,w5,w254,w114,w146],[w142,w6,w5,w253,w27,w152,w146],[w142,w259,w6,w5,w27,w114,w146],[w324,w142,w6,w5,w27,w152,w146],[w142,w6,w5,w216,w121,w27,w146],[w142,w6,w5,w216,w27,w146],[w325,w142,w6,w5,w27,w146],[w142,w126,w6,w5,w310,w27,w146],[w24,w219,w142,w6,w27,w146],[w24,w147,w142,w6,w5,w27,w146],[w24,w142,w6,w195,w27,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 972 [0x7b51f7b0099e0bb,0xdf051f0e0907b07b,0xab51f51f051f481,0x6cb8f0e090ab0ab,0xe1fe1f2e0906c06c,0x1dfc3f781df681df,0x1e09bb6b6b0b8f48,0x908b681df6b0099,0x7b0e097b7b0c6f0e,0xbb1b086f0af03d7b,0xfba81dfc8fd61df0,0xf960df97fa81df01,0xf20f3c81dffbb81d,0xfb21dfdd10901fa7,0xdfe4f56f06b03b11,0xb09c81df0033fe61,0xbe1f0e0bb96c6c01,0xd4d4d660e00b0e90,0xcbfb11009900e1bb,0xe1cbcbd81dfdbcb,0x1cccbcbfbe81dfcb,0xcbcbfbf81df1efb1,0x91df0fb00dbdb11,0xdf1e01100191dffb,0xdb11dbcccbcb0291,0xccdb11fbfbccdbcc,0x7f611df00ddc0dfb,0xcbdbcb1e106afcbb,0xb0bb089fcbdccbcc,0xeafcc0f61dfdb0f,0xbbdbbbccb81df0dc,0x491dfbbfbbbd8ffb,0xcbcbfbfbdbccdbcc,0xbdb591dfdb6efb11,0xdbdb11fbfbd8f0ef,0xcf81df96f66ffbdc,0xcdc291df67fdc11d,0xcc81dfdc00960dfd,0xcfbd8f691dffbdcd,0xcf4fc7f000d0d0ed,0xd98fccccdb10fccc,0xbd3fd7f0ddc1edb0,0x10f42fdbcbcb42fd,0x3b0ddcbbbb0ddbdb,0x7af76fdbdcdcdb3b,0x32fdb3332fdbacac,0xdcdbdbdc7c7cdbdb,0x3bbbbb11cbcb0ddc,0x1b0dfb1e3bdc3bdb,0x7c7cbc5db6f5b0e0,0x331199bc5b337c9,0xb9c7c7c900997c90,0x91df009c901e37cf,0xc7c997c1e07c9007,0xb995b95b07c9c7cf,0x1f6e9fb90b0b06ff,0xb7c00e01ffbfb8d0,0x5b997c7c97c7c0b5,0x79f37f5b8af5b1af,0x5d5d01f071df7c7c,0x2f9c68f2af01f01f,0x9ccccc32f9cacac3,0x8d9c005d8d7c7c5d,0x9c007c33ac09c8d,0xe05b05b5dfb1e08d,0x1ffb07c1e033ac0,0xf01f20f0e02bf9c0,0x9c7c7c8d8dacac01,0x5ba6f5bc4f5b009c,0xfb3b3b0e01f171df,0x99db0e3bdb3b99db,0xbfb3b3b3bf3b0edb,0xb5b3b5b3bdc3bdbd,0xbbb1e3b11cbcb3b3,0xfbdd0e3b3bfdb3bb,0xb78f5be7f5b0e11f,0xc01f271df33acac5,0x1f01f9c9c01f97c7,0xcdccbcbbc5b11bb0,0xf5b3b3bdbdbbbbbd,0xe11fcaf5b88f5bf7,0xf9ccbcb9af831df0,0xbbbdbdb42f9c1142,0x1b5d8d8d9c9c8db,0xbbbbbc0d05f5b0bb,0xb0e0bb0e011330e0,0xb1e1bbfbdbbbbb0b,0xe0a91dfbbbbdb0b,0xbbbfcbb00bb1e0bb,0x9ffb005b05bbbbbd,0xbfbdc3e00b0bfb01,0xbbbb0e11f0e011ff,0xb00bbbb0bbbb0b5b,0x75f5baaf5ba31df5,0xd11f471dfbbbb29f,0xd9cfb0011f11f0d0,0xdbdb009c0e0db002,0xd09c9cfb002bf09c,0x5bbaf5bb31df5b08,0xbbbb11fdaf11cbcb,0x6b11f011f11fdbdb,0xb0b5b00bd8c3dc6f,0x9dc4bffb30fdcdc0,0xb0b5bc91df0b5b3b,0xc40f8dc91dffbfd0,0x8b7b8b4bf0b5b00d,0xccbcbd81dfcbac7b,0xdf1b14d3dcbcbaca,0xb16b8c3dd91dfe81,0xb6c6cf81dfd91df6,0xfb1e0bfbfbd8ffbf,0x1b6b6b0d0dbbbbfb,0xb491dfbb7cfbbb1e,0x591dfdb9c1e7bbbb,0x7b7b4d9c7b7bdbdb,0x91df4d3d7b7b4ddb,0xdf1b1ab7bbb8c3d6,0xcbbe91df6b16be91,0xb90dcdc16fdc6c6,0xbb6b6b0d0dbbbb0b,0xbbbbdc0ebb1b1b9,0x1ff91df7c007c90b,0xfb005b5b7c01f0be,0xd0dbbbb1e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w24,w141,w142,w6,w27,w146],[w24,w142,w6,w255,w114,w146],[w142,w6,w5,w216,w27,w152,w146],[w24,w142,w6,w195,w27,w152,w146],[w142,w260,w6,w5,w27,w114,w146],[w326,w142,w6,w5,w27,w152,w146],[w142,w6,w217,w122,w5,w27,w146],[w142,w6,w217,w5,w27,w146],[w327,w142,w6,w5,w27,w146],[w142,w6,w312,w127,w5,w27,w146],[w10,w142,w209,w5,w27,w146],[w10,w147,w142,w5,w27,w146],[w10,w142,w5,w256,w114,w146],[w221,w10,w142,w5,w27,w146],[w141,w10,w142,w6,w5,w27,w146],[w142,w6,w217,w5,w27,w152,w146],[w10,w142,w209,w5,w27,w152,w146],[w142,w261,w6,w5,w27,w114,w146],[w328,w142,w6,w5,w27,w152,w146],[w142,w6,w329,w5,w27,w146],[w142,w6,w330,w127,w27,w146],[w262,w142,w6,w5,w27,w146],[w331,w142,w6,w5,w27,w146],[w142,w126,w6,w5,w244,w146],[w160,w142,w126,w6,w5,w27,w146],[w142,w161,w6,w5,w27,w123,w146],[w147,w142,w161,w6,w5,w27,w146],[w142,w126,w6,w5,w332,w27,w146],[w293,w147,w142,w6,w5,w27,w146],[w142,w126,w6,w218,w5,w27,w146],[w219,w326,w142,w6,w5,w27,w146],[w333,w142,w6,w5,w27,w146],[w219,w142,w6,w218,w5,w27,w146],[w142,w6,w218,w5,w27,w146],[w219,w334,w142,w6,w5,w27,w146],[w219,w142,w263,w6,w5,w27,w146],[w219,w142,w6,w5,w315,w27,w146],[w142,w126,w6,w5,w335,w146],[w147,w142,w209,w6,w5,w27],[w210,w142,w6,w5,w27,w146],[w142,w209,w6,w5,w335,w146],[w147,w142,w6,w5,w336,w27,w146],[w147,w142,w337,w6,w5,w27,w146],[w142,w337,w6,w5,w27,w146],[w147,w142,w303,w6,w5,w27],[w142,w126,w6,w5,w256,w146],[w142,w338,w6,w5,w27,w146],[w264,w142,w6,w5,w27,w146],[w142,w339,w126,w5,w27,w146],[w142,w126,w6,w5,w255,w146],[w142,w6,w340,w5,w27,w146],[w142,w341,w6,w5,w27,w146],[w142,w342,w126,w5,w27,w146],[w142,w6,w343,w5,w27,w146],[w142,w209,w6,w5,w256,w146],[w344,w142,w6,w5,w256,w114,w146],[w142,w6,w127,w5,w256,w146],[w142,w6,w5,w345,w256,w146],[w346,w142,w6,w5,w27,w146],[w142,w6,w5,w347,w114,w146],[w142,w348,w6,w5,w27,w146],[w142,w349,w6,w127,w27,w146],[w142,w348,w155,w6,w5,w27,w146],[w350,w142,w155,w6,w5,w27,w146],[w351,w142,w6,w5,w27,w146],[w142,w6,w5,w352,w27,w146],[w142,w265,w6,w5,w27,w114,w146],[w353,w142,w6,w5,w27,w152,w146],[w354,w142,w6,w5,w27,w146],[w142,w6,w127,w5,w244,w146],[w160,w142,w6,w127,w5,w27,w146],[w142,w161,w6,w5,w27,w124,w146],[w141,w142,w161,w6,w5,w27,w146],[w142,w6,w127,w5,w220,w27,w146],[w221,w324,w142,w6,w5,w27,w146],[w221,w142,w6,w5,w220,w27,w146],[w142,w6,w5,w220,w27,w146],[w221,w334,w142,w6,w5,w27,w146],[w221,w142,w263,w6,w5,w27,w146],[w221,w142,w6,w5,w315,w27,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 585 [0xebb11fbbbb5bbbbb,0xc9c3edbecec00fb0,0xbdc0bbb0ddcdbdb9,0x36b0a1df1b3ab7bb,0x6f8d6c6c00a1df6b,0x5d5d1e0fdfd0b0b2,0x7c0fd2e01b1b6b6b,0xbfb99fbfb5b5b0b0,0xc5bbb7c5d5d7c7cf,0x3b3bfb0e7c01f7c7,0x3edbcccc9c9cecec,0x1a1dfbb0bb0ddc,0xcdc0b011fbb0be1f,0x36b3d2a1df1b3ab7,0x6cc70dffc2a1df6b,0x1b11660d2e0bb06c,0x1b1b0bb330d2e01b,0xbbbbb3a1dfdbdcbb,0xc0dc0e01b1b11dcd,0xd99c91e099c7b7b7,0xb6f5b8c7b990b005,0xb30fe1f90b0bc5d,0x6601791df0b30e7c,0x1007c052f2e01b1b,0xbf0b0b99f380df1,0x5d5d3e07c7cf91df,0x1e99c7b7bfb7c0db,0xd0b0b9c95d9bc9fb,0x17c0e90b0b97c7c5,0x7cf052f0e00b0b1,0xa1df380df380df09,0x9bc9fb1e98d7b7b4,0xb30f07c5d5dfb95d,0xe1f0e0bb06b6b00,0xb0b97c90b90be1f,0xe99c7b7b7c97c0e9,0xcbc99c95d9bc9fb1,0x115d0e900bbbb6c6,0xa1df9c8d7c001b1b,0x31b1b668d9c7c7c5,0xe0fb9c7b7b5d2e93,0xc2bf09c5dfb9c9c1,0x7c1b1b11bc0e9c09,0xbbbb6c6c052f007c,0xf9331b1b66e1f0e0,0xd003b00b0b6c6c01,0xb1e98d7b7b8d8d0f,0x9bc9fb95d98cbc9f,0xb99fbdb0e7b5d5d9,0x3bbcdbdb3b3bfdb3,0x7bdbdb0dfbdbdb3b,0xb7b99dbdbc70df0e,0xc7b4d3d7b3b4ddb7,0x2f0ebb1b1b9bb66b,0xcaccbcb7b8bbbbb6,0xbb06c6c4d3dcbcba,0xf01b1b1166e1f0e0,0xe01b1b1130f30011,0xbb0bbbb337c052f0,0xdf1b1abbb62f1b1b,0xc6a1df6b16b3d6a1,0xb1b1b9bb33880dff,0x900db7b7bbbbb8db,0xb000b0d0db0e03b0,0x91dfbc0d05f5b8c7,0x30ebb30b10ebb0ba,0xdffaff01dfc80df3,0xd1ebb0b0b0e901a1,0xfbbbbb9c0d0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w142,w6,w355,w127,w5,w27,w146],[w141,w302,w142,w6,w5,w27,w146],[w142,w6,w127,w5,w356,w146],[w141,w142,w6,w195,w5,w27],[w196,w142,w6,w5,w27,w146],[w142,w6,w195,w5,w356,w146],[w141,w142,w6,w357,w5,w27,w146],[w141,w142,w358,w6,w5,w27,w146],[w142,w358,w6,w5,w27,w146],[w141,w142,w6,w297,w5,w27],[w142,w6,w127,w5,w255,w146],[w142,w6,w5,w359,w27,w146],[w142,w6,w195,w5,w255,w146],[w360,w142,w6,w5,w255,w114,w146],[w142,w6,w5,w361,w255,w146],[w142,w6,w5,w362,w114,w146],[w142,w341,w6,w158,w5,w27,w146],[w363,w142,w6,w5,w27,w146],[w364,w142,w6,w158,w5,w27,w146],[w210,w142,w6,w5,w27,w152,w146],[w142,w209,w6,w5,w335,w152,w146],[w142,w6,w5,w335,w152,w146],[w147,w142,w209,w6,w5,w27,w152],[w257,w142,w209,w6,w5,w27,w146],[w142,w6,w365,w5,w27,w146],[w142,w366,w6,w5,w27,w152,w146],[w258,w142,w6,w195,w5,w27,w146],[w196,w142,w6,w5,w27,w152,w146],[w142,w6,w195,w5,w356,w152,w146],[w142,w6,w5,w356,w152,w146],[w141,w142,w6,w195,w5,w27,w152],[w142,w367,w6,w5,w27,w146],[w142,w368,w6,w5,w27,w152,w146],[w163,w6,w42,w5,w116,w114,w146],[w19,w42,w9,w116,w114,w146],[w156,w19,w42,w5,w116,w114,w146],[w154,w19,w6,w42,w116,w114,w146],[w6,w266,w5,w27,w116,w114,w146],[w6,w42,w5,w27,w222,w114,w146],[w6,w266,w5,w116,w114,w146],[w150,w6,w42,w5,w116,w114,w146],[w369,w6,w42,w5,w116,w114,w146],[w6,w42,w5,w222,w116,w114,w146],[w6,w42,w5,w116,w152,w114,w146],[w6,w42,w5,w116,w114,w146],[w43,w163,w6,w42,w5,w114,w146],[w43,w19,w42,w9,w114,w146],[w156,w43,w19,w42,w5,w114,w146],[w154,w43,w19,w6,w42,w114,w146],[w43,w303,w42,w5,w114,w146],[w156,w43,w42,w5,w114,w146],[w43,w6,w266,w5,w114,w146],[w150,w43,w6,w42,w5,w114,w146],[w369,w43,w6,w42,w5,w114,w146],[w43,w6,w42,w297,w114,w146],[w154,w43,w6,w42,w114,w146],[w43,w6,w42,w5,w152,w114,w146],[w6,w42,w5,w244,w114,w146],[w160,w6,w42,w5,w27,w114,w146],[w279,w6,w42,w5,w27,w114,w146],[w117,w6,w266,w5,w27,w146],[w117,w6,w42,w5,w27,w152,w146],[w6,w42,w5,w319,w114,w146],[w238,w370,w6,w42,w5,w27,w114],[w163,w19,w42,w9,w27,w114,w146],[w162,w6,w42,w5,w27,w114,w146],[w163,w6,w266,w5,w27,w114,w146],[w163,w6,w42,w5,w27,w152,w114],[w252,w19,w42,w27,w114,w146],[w371,w19,w42,w27,w114,w146],[w19,w266,w9,w27,w114,w146],[w320,w19,w42,w27,w114,w146],[w19,w42,w164,w27,w114,w146],[w19,w42,w321,w27,w114,w146],[w19,w42,w9,w27,w152,w114,w146],[w19,w266,w5,w27,w102,w114,w146],[w19,w42,w102,w112,w114,w146],[w19,w42,w127,w27,w102,w114,w146],[w19,w42,w5,w27,w224,w114,w146],[w147,w19,w42,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 548 [0xdb7b7b40fe1f00b0,0xb0d0bc0e0db00d00,0xb0bbb00bbbb0d0b0,0x62fbb0b0b0033000,0xdfc80df9002e0df9,0xdc7b7b7a1dfc80,0xb0e0d0bc0e0fb0fb,0xbbb6b6bbb0b40f9b,0xb00be1f9e1f0e0b,0xbb0e00b0bbb00bb0,0xe0db00d00db7b7b,0x90e06c6cbc00d0bc,0x7b7bdcdcbbdc0b0b,0x8cbc0e0fb0fb00dc,0x1e7b0d0d00bc00d0,0xb004d9cdb9c880df,0x8bbc7b4d3d7b07b7,0x3dcbcbacaccbac7b,0xfbb1b1b9bb33bb4d,0xfd0b40f19bbbb62,0xbc7b7b95d8c8a1df,0xdbcfb99dcdcc70df,0xb0b1b3b3b4d4dbc3,0x1df9fd0fd0bbc5d0,0x9005b335b5b4bf8a,0xc0dc00b0bc4e0b90,0xdc0bc91df9a1df0d,0xc7b7b00d8c9a1df9,0xbcfbdc8d880dfb,0xb0b1b004d4dbc3d,0xb5b5b95b110bbc0d,0xc0e0b000b0b000b0,0x99cc2eb29290b0b,0xbccdbdbeb00ebdb0,0x31df09092d4f10fd,0x490df10fcc0008ff,0x292ccccebcc2cc42,0xb1e099490df220eb,0xe2adeccceccccce,0xb9cc2a0fa0feba0f,0x1ecc22cccca0feb3,0xdfa0fa0f48faa1df,0xfda1df0ca1df9ba1,0x909aa1df0e9ea1d,0x4a0febad09fa1df0,0x400a0feba0fa0f0e,0xe10fdb449c10f10f,0xf5affa1dfa0fa0f0,0x7f00e98b0c3f0058,0x490df1eb6bcc0022,0xebdb1e1e4f286feb,0x10022110b1dfeb00,0xb1dfcbfbcbcbdb2e,0xfb011cb9cb0e9111,0xb00fb00f0cb991e0,0xeb11cbcbebeb00ff,0xfbfbebeb11ccebcc,0xaf0cb00cbcb3e011,0xcc2b1dfeb11ebdb6,0xbfbfbcbcb3eeb110,0x11fb0eeb3b1dfdbe,0x1eb96f24b1dfdbdb,0xccc00f5b1dfba1df,0xf5b1dfccccdb10fc,0xf17afe3f3dbd3ff4,0x8af1e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w19,w126,w42,w27,w112,w114,w146],[w154,w19,w126,w42,w27,w114,w146],[w154,w118,w19,w42,w27,w114,w146],[w19,w42,w5,w256,w114,w146],[w238,w19,w303,w42,w5,w27,w114],[w19,w155,w42,w5,w27,w114,w146],[w156,w19,w266,w5,w27,w114,w146],[w156,w19,w42,w127,w27,w114,w146],[w119,w156,w19,w42,w27,w114,w146],[w43,w6,w266,w5,w27,w114,w146],[w6,w266,w5,w27,w114,w146,w229],[w19,w6,w266,w27,w112,w114,w146],[w154,w19,w6,w266,w27,w114,w146],[w6,w145,w42,w5,w27,w114,w146],[w19,w6,w42,w27,w225,w114,w146],[w141,w19,w6,w42,w27,w114,w146],[w19,w6,w42,w255,w114,w146],[w238,w19,w6,w42,w297,w27,w114],[w19,w6,w42,w158,w27,w114,w146],[w372,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w27,w114,w268,w146],[w147,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w256,w114,w146],[w6,w266,w5,w27,w373,w114,w146],[w6,w42,w5,w27,w374,w114,w146],[w6,w42,w5,w27,w375,w114,w146],[w376,w150,w6,w5,w27,w114,w146],[w231,w6,w42,w5,w27,w114,w146],[w34,w6,w266,w5,w27,w114,w146],[w6,w266,w5,w27,w114,w146,w377],[w369,w6,w266,w5,w27,w114,w146],[w6,w266,w5,w27,w378,w114,w146],[w379,w6,w266,w5,w27,w114,w146],[w6,w266,w5,w27,w114,w146,w380],[w231,w6,w266,w5,w27,w114,w146],[w6,w266,w5,w315,w27,w114,w146],[w6,w266,w5,w27,w114,w146,w235],[w316,w6,w266,w5,w27,w114,w146],[w238,w6,w266,w5,w27,w114,w146],[w6,w42,w226,w5,w27,w114,w146],[w150,w6,w38,w5,w27,w114,w146],[w150,w6,w381,w5,w27,w114,w146],[w382,w150,w6,w5,w27,w114,w146],[w150,w6,w42,w5,w27,w152,w146],[w6,w42,w5,w274,w114,w146],[w383,w6,w42,w5,w27,w114,w146],[w238,w6,w381,w42,w5,w27,w114],[w6,w384,w42,w5,w27,w114,w146],[w141,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w255,w114,w146],[w238,w6,w42,w5,w27,w152,w114],[w6,w276,w5,w27,w116,w114,w146],[w117,w4,w6,w5,w27,w222,w146],[w142,w6,w42,w5,w116,w114,w146],[w385,w6,w42,w5,w116,w114,w146],[w150,w4,w6,w5,w116,w114,w146],[w369,w4,w6,w5,w116,w114,w146],[w19,w6,w223,w5,w116,w146],[w100,w163,w6,w5,w116,w114,w146],[w6,w276,w5,w116,w114,w146],[w239,w4,w6,w5,w116,w114,w146],[w160,w4,w6,w5,w116,w114,w146],[w279,w4,w6,w5,w116,w114,w146],[w117,w4,w6,w5,w222,w116,w146],[w117,w4,w6,w5,w116,w152,w146],[w6,w386,w5,w116,w114,w146],[w4,w387,w6,w5,w116,w114,w146],[w4,w162,w6,w5,w116,w114,w146],[w163,w388,w6,w5,w116,w114,w146],[w163,w4,w6,w5,w116,w152,w114],[w252,w4,w19,w116,w114,w146],[w4,w19,w164,w116,w114,w146],[w147,w4,w19,w5,w116,w114,w146],[w154,w4,w19,w126,w116,w114,w146],[w4,w19,w155,w5,w116,w114,w146],[w156,w4,w19,w127,w116,w114,w146],[w141,w4,w19,w6,w116,w114,w146],[w4,w19,w6,w158,w116,w114,w146],[w4,w6,w5,w116,w114,w268,w146],[w43,w6,w276,w5,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 269 [0x1a6f17b1df68f1db,0xb3b0e9db0e2eb292,0xf1a0fdbeb3b3bebd,0x9188f3aa1df00f78,0xba1df9b1df8b1df0,0xb1dfca1df09ca1df,0xcb61fa1df00f00f5,0x1df32d696136c8b9,0x42d4eb4aaf39af7b,0xeb00ebdbeb2d9c0e,0xdb231baf3a0f009c,0x2eb292b6f314b1df,0x51df098b8b03b9db,0xf09bb1dfab1df09e,0xf9e51dfdb1dfcb1d,0xb1df00f0eb1df9b0,0x1df0c1dfccdb8b0f,0x9db1e9061df0091c,0x5f8b08b98b0c1df,0x61df0db4002d4eb4,0xf090209206cd4fa,0x3d0abcc0e0d0f0d,0x99db00db099c9d0f,0x3c1dfdb00dbdb09c,0xdfb61df4c1df4c00,0xf00208f8f31dfc61,0xb24b99e61df2d61d,0x4b200222beb00a4,0xf61df0db00ebdb0,0xbeb4b4baa004b4b0,0x71df4b071df4baa2,0xf0ccaf0c4b271df1,0x5c1df420cdaf471d,0xc1df7c1df46c1df2,0xac1df4009c1df28]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w43,w160,w4,w6,w5,w114,w146],[w156,w43,w4,w161,w5,w114,w146],[w154,w43,w4,w161,w6,w114,w146],[w150,w43,w4,w6,w5,w114,w146],[w43,w279,w4,w6,w5,w114,w146],[w156,w43,w117,w4,w5,w114,w146],[w154,w43,w117,w4,w6,w114,w146],[w43,w117,w4,w6,w5,w152,w146],[w252,w43,w4,w19,w114,w146],[w43,w4,w19,w164,w114,w146],[w43,w6,w276,w5,w27,w114,w146],[w6,w276,w5,w27,w114,w146,w229],[w163,w6,w276,w5,w27,w114,w146],[w19,w276,w9,w27,w114,w146],[w19,w276,w5,w27,w102,w114,w146],[w156,w19,w276,w5,w27,w114,w146],[w19,w6,w276,w27,w112,w114,w146],[w154,w19,w6,w276,w27,w114,w146],[w4,w19,w5,w220,w27,w114,w146],[w4,w19,w6,w218,w27,w114,w146],[w100,w160,w6,w5,w27,w114,w146],[w117,w160,w4,w6,w5,w27,w146],[w160,w4,w19,w9,w27,w114,w146],[w241,w4,w19,w27,w114,w146],[w173,w4,w19,w5,w27,w114,w146],[w4,w161,w19,w102,w112,w114,w146],[w4,w19,w5,w242,w27,w114,w146],[w174,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w243,w27,w114,w146],[w6,w276,w5,w27,w244,w114,w146],[w6,w276,w5,w244,w114,w146],[w245,w6,w276,w5,w27,w114,w146],[w245,w6,w276,w5,w114,w146],[w6,w276,w5,w27,w114,w146,w389],[w160,w6,w276,w5,w27,w114,w146],[w6,w276,w5,w315,w27,w114,w146],[w6,w276,w5,w27,w114,w146,w235],[w316,w6,w276,w5,w27,w114,w146],[w238,w6,w276,w5,w27,w114,w146],[w160,w4,w6,w5,w244,w114,w146],[w245,w160,w4,w6,w5,w114,w146],[w6,w390,w5,w27,w114,w146],[w238,w4,w246,w6,w5,w27,w114],[w391,w160,w6,w5,w27,w114,w146],[w160,w142,w4,w6,w5,w27,w146],[w100,w279,w6,w5,w27,w114,w146],[w279,w4,w19,w9,w27,w114,w146],[w117,w4,w162,w6,w5,w27,w146],[w117,w163,w4,w6,w5,w27,w152],[w392,w4,w19,w27,w114,w146],[w117,w4,w19,w164,w27,w146],[w117,w4,w19,w9,w27,w152,w146],[w117,w4,w19,w102,w112,w114,w146],[w117,w4,w19,w127,w27,w102,w146],[w117,w4,w19,w5,w27,w224,w146],[w147,w117,w4,w19,w5,w27,w146],[w117,w4,w19,w126,w27,w112,w146],[w154,w117,w4,w19,w126,w27,w146],[w117,w4,w19,w155,w5,w27,w146],[w156,w117,w4,w19,w127,w27,w146],[w117,w4,w19,w6,w27,w225,w146],[w141,w117,w4,w19,w6,w27,w146],[w117,w4,w19,w6,w158,w27,w146],[w150,w117,w6,w266,w5,w27,w146],[w150,w393,w6,w5,w27,w114,w146],[w394,w150,w6,w5,w27,w114,w146],[w150,w279,w6,w5,w27,w114,w146],[w395,w150,w6,w5,w27,w114,w146],[w150,w117,w6,w5,w27,w152,w146],[w396,w279,w6,w5,w27,w114,w146],[w279,w4,w162,w6,w5,w27,w146],[w6,w397,w5,w27,w114,w146],[w238,w4,w398,w6,w5,w27,w114],[w147,w117,w4,w6,w5,w27,w146],[w141,w117,w4,w6,w5,w27,w146],[w238,w117,w4,w6,w5,w27,w152],[w43,w6,w386,w5,w114,w146],[w19,w386,w9,w27,w114,w146],[w399,w4,w19,w27,w114,w146],[w6,w386,w5,w319,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 288 [0x9c1df42771df3c3c,0x71dfecac1df15fec,0x3c58f5afec48fec9,0xbcdeb0024b994b4b,0xbcd220e0224b4b24,0xcc00ebcc003e4ba4,0xdeb4b4bcd2e0eaf0,0x1dfcc1dfbc1df42c,0x22cb211426c1df5c,0xcbeb00ebcb00cbcb,0xc1dfcbcb5bf5c1df,0x1dfcbcb5bf6c1df9,0xdf7c50bfbb5fafac,0xcbeb1bf5ebc3f781,0x2ec1dfeb00aa55cb,0xdf51e2e71df09002,0x98fcc5bffc1dff71,0x5181df0d1dffc1df,0x5381df0d1dfa8f5,0x3d1df2d1df1d1df0,0x8b9ac2c3f004d1df,0x8f481df05d1dfcb4,0x781df681df2c8b0b,0xf6c86f5eb6d1df6c,0xebaa0bbcbcb22e4,0x6afcb6e07d1dfeb,0xeb0e0bb004b4b550,0x4fcceb2296f8d1df,0x68f8af57af4bd3ff,0xf79af88f78fa6f0c,0xdf3af0cb08bbafaa,0xcb86fd4fad1df9d1,0x6c6d1df0e0e41df0,0xa61df05fb6f2c8b0,0x2a0fa0f4a0f2ad1c,0x22cb211a0f400a0f,0xcbeb00ebcb00cbcb,0x222beb00aa550e,0x2b2b1e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w400,w6,w386,w5,w114,w146],[w238,w370,w6,w386,w5,w27,w114],[w6,w401,w5,w27,w114,w146],[w238,w402,w4,w6,w5,w27,w114],[w100,w162,w6,w5,w27,w114,w146],[w43,w4,w162,w6,w5,w114,w146],[w4,w162,w19,w9,w27,w114,w146],[w403,w163,w4,w19,w27,w114,w146],[w403,w4,w19,w27,w114,w146],[w252,w163,w4,w19,w27,w114,w146],[w163,w4,w19,w164,w27,w114,w146],[w163,w4,w19,w321,w27,w114],[w163,w4,w19,w9,w27,w152,w114],[w163,w4,w162,w6,w5,w27,w152],[w142,w4,w162,w6,w5,w27,w146],[w4,w19,w250,w27,w114,w146],[w252,w4,w19,w251,w27,w114,w146],[w4,w19,w251,w27,w114,w146],[w252,w4,w19,w27,w152,w114,w146],[w4,w19,w253,w27,w114,w146],[w166,w4,w19,w27,w114,w146],[w4,w19,w254,w114,w146],[w4,w19,w9,w27,w114,w268,w146],[w4,w19,w253,w27,w152,w114,w146],[w4,w19,w127,w27,w224,w146],[w4,w19,w126,w218,w27,w114,w146],[w4,w19,w126,w27,w225,w146],[w4,w19,w126,w255,w114,w146],[w4,w19,w5,w404,w27,w114,w146],[w4,w19,w127,w256,w114,w146],[w4,w19,w127,w220,w27,w114,w146],[w4,w19,w6,w405,w27,w114,w146],[w6,w390,w5,w27,w152,w114,w146],[w257,w4,w19,w209,w27,w114,w146],[w258,w4,w19,w195,w27,w114,w146],[w257,w258,w4,w19,w27,w114,w146],[w24,w4,w6,w218,w27,w114,w146],[w10,w4,w5,w220,w27,w114,w146],[w406,w6,w5,w27,w114,w146],[w6,w276,w5,w27,w123,w114,w146],[w407,w6,w276,w5,w27,w114,w146],[w6,w276,w5,w27,w114,w146,w408],[w147,w6,w276,w5,w27,w114,w146],[w409,w4,w6,w27,w114,w146],[w142,w4,w6,w218,w5,w27,w146],[w238,w210,w4,w6,w5,w27,w114],[w410,w6,w411,w5,w27,w114,w146],[w154,w412,w6,w411,w27,w114,w146],[w6,w413,w5,w27,w114,w146],[w6,w386,w5,w256,w114,w146],[w414,w6,w386,w5,w114,w146],[w142,w4,w6,w343,w5,w27,w146],[w6,w415,w5,w27,w114,w146],[w6,w416,w5,w27,w114,w146],[w156,w417,w418,w5,w27,w114,w146],[w419,w6,w5,w27,w114,w146],[w6,w276,w5,w27,w124,w114,w146],[w420,w6,w276,w5,w27,w114,w146],[w6,w276,w5,w27,w114,w146,w421],[w141,w6,w276,w5,w27,w114,w146],[w422,w4,w5,w27,w114,w146],[w142,w4,w6,w5,w220,w27,w146],[w238,w196,w4,w6,w5,w27,w114],[w423,w6,w418,w5,w27,w114,w146],[w6,w386,w5,w255,w114,w146],[w424,w6,w386,w5,w114,w146],[w142,w4,w6,w5,w359,w27,w146],[w6,w425,w5,w27,w114,w146],[w257,w210,w4,w6,w27,w114,w146],[w257,w4,w366,w6,w27,w114,w146],[w196,w258,w4,w5,w27,w114,w146],[w258,w4,w368,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 292) (nx := stop_x_5) (decHints stop_P 367 [0xf8b8ba0f00a0fa0f,0xf3c3cc8f6b6bbd1d,0xd1df2b2b5eb5a81d,0xeb0ea0eebcbcbcdc,0xfbfbebeb2bebfbeb,0xbbebcdcd1df50eeb,0xa55eb2bebcdb81df,0xd2b2eebfbfbebeba,0xbcdc81df22b0eebc,0xf00cbcb006c6ce,0xebaa1e055091df0,0xa0df0b1dfebfb6bf,0x5191df6a0dfcbcb6,0xbfaacd1df2bcd2b5,0xeb2b2bebebed1df6,0xcbcbebeb291df6bf,0x6eebd8ffbf0ffbfb,0xe2bbbbb2bebeb0ea,0x55aabbfd1dfcbcb1,0xbb830df2b1dfebbb,0x2b491dfbb830dfbb,0xb0ebb2b8d1dfbbcd,0xeaebdbcc3b1dfdbe,0x591dfdbccdbdbcc3,0xe1df3ea2bcc2bcc,0xbeb2bebfbeb0deba,0xb1df1e2b4b4b5ea2,0xbb2b52b691df5eb4,0xa55cbcbacacdbe3f,0x570d0ea4b4b7a0df,0x7791df2ba2b2b70e,0xcaccbcb9c7b1df7c,0x9b0c0c7a0df9b77a,0xc9b5c5c575755daa,0xa2bf09c00eb9c005,0x9baa009b0c9b9b4b,0xb3b3b59b9b5ceb9b,0x9b3bf3bdb3b3bebd,0xeb1ea3b3ba4baa0c,0xc6f5bb5a91dfaa2b,0x59b5c91df5a74bf5,0xdf8b7b1a1dff91df,0x6c3b9b6f2e1df1e1,0xb9ad2eb28b04a1df,0xb06c6c3b9a0fa0f3,0x1df3e1df8b7b8b08,0xb47a1df6c0005f4e,0xb06c6c000ead400e,0x9a1df8a1df8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7) ++ stop_d_6_8)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7) stop_l_6_8)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 712 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w290,w142,w6,w5,w27,w114,w146],[w142,w182,w6,w5,w27,w114,w146],[w186,w142,w6,w5,w27,w184,w114,w146],[w186,w142,w6,w5,w184,w114,w146],[w142,w6,w5,w27,w184,w114,w146],[w142,w6,w5,w184,w114,w146],[w426,w142,w6,w5,w27,w114,w146],[w186,w142,w185,w6,w5,w114,w146],[w427,w142,w6,w5,w27,w114,w146],[w186,w142,w183,w6,w5,w27,w114,w146],[w142,w183,w6,w5,w27,w114,w146],[w186,w142,w19,w5,w27,w114,w146],[w10,w186,w142,w5,w27,w114,w146],[w186,w142,w6,w127,w5,w27,w146],[w238,w186,w142,w6,w5,w27,w114,w146],[w186,w142,w6,w5,w27,w152,w146],[w149,w6,w292,w5,w27,w114,w146],[w142,w126,w292,w5,w27,w146],[w142,w6,w187,w5,w27,w114,w146],[w142,w6,w187,w27,w114,w146],[w428,w142,w6,w27,w114,w146],[w142,w6,w292,w127,w5,w27,w146],[w142,w6,w191,w5,w27,w114,w146],[w142,w6,w5,w27,w429,w114,w146],[w142,w6,w143,w5,w27,w114,w146],[w144,w6,w5,w296,w27,w114,w146],[w149,w144,w6,w5,w27,w114,w146],[w144,w142,w19,w5,w27,w114,w146],[w144,w142,w6,w127,w5,w27,w146],[w144,w142,w6,w297,w5,w27,w114,w146],[w144,w142,w6,w5,w27,w152,w146],[w142,w298,w6,w5,w27,w114,w146],[w142,w430,w126,w6,w5,w27,w146],[w142,w430,w126,w5,w27,w146],[w142,w430,w6,w127,w5,w27,w146],[w142,w198,w6,w5,w27,w114,w146],[w202,w142,w6,w5,w27,w200,w114,w146],[w202,w142,w6,w5,w200,w114,w146],[w142,w6,w5,w27,w200,w114,w146],[w142,w6,w5,w200,w114,w146],[w431,w142,w6,w5,w27,w114,w146],[w202,w142,w201,w6,w5,w114,w146],[w432,w142,w6,w5,w27,w114,w146],[w202,w142,w199,w6,w5,w27,w114,w146],[w142,w199,w6,w5,w27,w114,w146],[w202,w142,w19,w6,w27,w114,w146],[w24,w202,w142,w6,w27,w114,w146],[w202,w142,w126,w6,w5,w27,w146],[w238,w202,w142,w6,w5,w27,w114,w146],[w202,w142,w6,w5,w27,w152,w146],[w142,w193,w6,w5,w27,w114,w146],[w142,w193,w5,w27,w114,w146],[w433,w142,w5,w27,w114,w146],[w142,w126,w6,w5,w296,w27,w146],[w142,w6,w127,w296,w27,w146],[w142,w206,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w434,w114,w146],[w142,w6,w5,w148,w27,w114,w146],[w149,w142,w19,w6,w27,w114,w146],[w149,w142,w126,w6,w5,w27,w146],[w149,w142,w303,w6,w5,w27,w114,w146],[w149,w142,w6,w5,w27,w152,w146],[w304,w142,w6,w5,w27,w114,w146],[w142,w435,w126,w6,w5,w27,w146],[w142,w435,w6,w127,w5,w27,w146],[w142,w435,w6,w127,w27,w146],[w142,w19,w6,w5,w27,w305,w114,w146],[w142,w6,w5,w305,w102,w114,w146],[w142,w436,w6,w5,w27,w114,w146],[w142,w126,w6,w5,w27,w305,w146],[w142,w6,w5,w305,w112,w114,w146],[w142,w6,w437,w5,w27,w114,w146],[w142,w6,w127,w5,w27,w305,w146],[w307,w142,w19,w6,w5,w27,w114,w146],[w307,w142,w126,w6,w5,w27,w146],[w307,w142,w6,w127,w5,w27,w146],[w308,w142,w19,w6,w5,w27,w114,w146],[w308,w142,w126,w6,w5,w27,w146],[w308,w142,w6,w127,w5,w27,w146],[w438,w142,w6,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 2973 [0xab08b3b8b60f8b8b,0xbabab8b8b45f7b8b,0x8b55f6b6b8b60f08,0xb8b1313034f0e090,0x7bab8b8b61160cb8,0x31b1b01b330ab7b,0x3f0e0fbcb0cb6b6b,0xfc8b8b065fcb0e06,0x8bcb8b3b0e8bccab,0x8b9c3b8babfc8bcb,0x90e8b3b8be6f8b3d,0xb3b73fcbcb99cbcb,0xb7bab3ab3fc8b7b8,0xab6ac7b7b3bdbdb7,0xcb7b7bdb4d9cab6,0x7b4d8b8b4ddb17b1,0xb1b37b3d7b3d7b3b,0x8b4d3d7b6b6b3d31,0x8bcb8bcb8b3b8bac,0x8b3d8b0e7bfc8b7b,0x83faccbcb44f3bfc,0xb3b75f3bac7b7b3b,0xdbac3bac3b3b7bf3,0xf3bcb85f0dcb7b7b,0x7b4dcb3dcbfbcb7b,0xf7bf7b3d7b3d7b3b,0xb0e8b7bf3b3d3bf6,0xb8b7bf7b8b0118b3,0xb7b8b3d6b6b8bcc3,0xe8b3b3dcbcb99cbc,0x8bcb8b3b8b7bffc0,0x5f8bec8bcc3b8bcb,0x99cbcb90e8b3b8b9,0xb3b0e8b3ba5fcbcb,0xb8b07f7b8bab0118,0x8b730df3b8babab8,0xbcb99cbcb90e8b5b,0xf95fe6f5b6b3b5bc,0x6b323f638b8b830d,0x6b6b68b8b1e5b6b3,0xdfab7b7bab01106,0xb8b31b1b5b1b3383,0xf3b3b5b6d54f93f8,0xb5b17f0e5bfb5b64,0xbcb0e1cb60e16335,0xfcb0e3cbcb44fdbc,0xb1e3cbcb6cb3b693,0xb5f3bcbfbcb993b3,0xcb33b74fcbfbcbcb,0x3fdbcb111e3cb336,0xb3354fcb0e3cbcb8,0x3066cbcbfba3fcbc,0xf0cb0e1cb03030e1,0xccbcb85fdbcb8c63,0xfb664f0b0bcbb1f8,0xb5fcb3b9966336cb,0xbec8bc5ffb66cbcb,0x5bfd09fccab7b8b7,0x3f8c65fdcdc34f66,0xbec8ca5f3df6f3d7,0x6b5b5b35b30e6b35,0x6fd5b617f5b23f0e,0x5b95b9a3f74f6633,0xb3b6609f5b5bfb5b,0xeac8b8b6ac0e6ac3,0xb3f06ac5b66d5f60,0xe365b6a2f16110e6,0xdf36e6d5f1e6362,0xccc7c94f7c84f314,0xb7c5b7c5b5b7c9c7,0x9cccae3a4fe5f335,0x9ccc9ccc1e5bcc9c,0x6b3f02e6010e6136,0x5b33e5f63e313133,0xab07b19f7b0ab0e3,0x6b011b1b61b110ab,0x629f60cc09c05b6b,0x1e36365b5b05b02e,0x31e60e32e6b3f1e6,0xc01e35b3e3a4f67e,0xe0df6fccc02e0df9,0xccc1e65b05b01e63,0x4fe11e65b69ccc9,0x6be31e60e11e61e3,0x2e65b6dbccdbcc1e,0xf0e63a2f3631e6fb,0x165b5b1edd6cb6a2,0x29f0614e0dfbb661,0xb65b6db68c61161,0xf08b018b5b5b0e6,0x4e31313308b08b16,0x1b80f00ab7b7bab,0xe0cbcb6b6b001b1b,0xb039fcb0e05e0df0,0xe3db33ab8bab0e8,0x7b10cb7b0e3ab3ab,0xd7bcc7b4d334ddb1,0xd7b6b6bcc7b1b1b4,0x336b8b6b8b5b34d3,0x37e0df36b36b8b8b,0xe0df7b8dab01102e,0xb6d5b8dabab8d7b8,0x5b49f335b1b1b5b1,0xb59f5b5b9c9ccbcb,0xbcb6cb6cb00665b5,0xb6640df6637f63bc,0xb5b66ce0df6cb8b8,0x60f8b8b65b36336c,0xf30df8b68b3b2e8b,0xcf30df8b00e8b68b,0xacaccbcbde0dfcba,0x3cb3f30df0cfcbcb,0xdf33db11313fe0df,0x47f67e0df3f1f240,0x1e3de0df1ecb6cb6,0x240df3f0df2cf1cf,0xcb3cf240dfcb9ccb,0xb240dff5fcb4cfcb,0xf0cb0e1cb066cbc,0xc5e0df0cb0e1cb08,0x49f0b0bcb8ccbdb8,0x3cb3d40df3fb66cb,0xb0edd6cbce0dfcb6,0x69fb4f66cbcb3cfc,0xf5b8b6f0f0103dc3,0x665bfd6b4fcc9c4c,0xc3d3d8c39fdcdcfd,0xb6d5bfd0e6b5b5b8,0xfd59f5bfd0e6b5b5,0xf5f66330cf5b5b66,0xd5b5bb4f1e5bfdfd,0x3b118b3e63131665,0xe1b61ab7b7bab66,0x6ac3b05b6b6b0110,0xe365b60ac5b665cf,0x63631b1b36c5e364,0xc60b68c6ac6ac6ac,0x93939395b9fb936a,0x9e60e30e61e39393,0x5e65cf3e61b61b33,0xb5b9fc9fc9fb9fb9,0xe65e5b1efc5b5b95,0xbb6c13cb0e633fb2,0x6db6011610e61363,0x5b3b3b995b60b68c,0x8b8b31315b5b665b,0x7b7bab61168b8b99,0xb3b11b1b91b119ab,0x3b96cf3b900ac6b6,0xb8b3b06f3bfbac3b,0xc8bac0e8bdbabfc8,0xbdb08babfc8b08ba,0xe8b08b79f8b3d8,0x7b8b07cf0e0accb0,0x9c7b7bab1ab1fc8b,0x37b33bac7b7b9cdb,0xb6ab6cb7b7b04d9c,0x7b07b4d8b8b4ddba,0x3d11b1b17b3d7b3d,0x8bac8b4d3d7b6b6b,0xc8b7b8b08bcb8bac,0xdf0fc8b3d8b0e7bf,0xb9c0ff0dfcbcbef0,0xc8bf0057ffbac7b7,0xcb7b7b0ac3dacfba,0xcb0cb008bf008cf0,0xf7b3d7b3d7b07b4d,0xe8b8bf03d09cf8b,0x8b8bf7b8b08b3b33,0x7b8b3d6b6b8b10f0,0xc0e8b03d0e0accb0,0xb08bac8bac8b8bff,0x8bacf8bec8b10f08,0xdf0e0accb000e8b0,0xb08b3b330e8b0401,0xab8b8b501df7b8ba,0x8b5b8bf40df08bab,0x6b05b0e0accb000e,0xb8b050dfacf79f5b,0x5b6b16b1601df618,0xb6b63b333b8b8b1e,0x1050dfab7b7bab66,0xdf8b8b11b1b5b1b1,0xbfb5b89f801df701,0x5b67f5b5b005b7d5,0xc000e3060e36115b,0x1df00e100ef0df9,0xc1e01e1cbcb60067,0xfacfb0016f0acfba,0xb331e10116cb1026,0xb0e1cbcbff0dfdbc,0xb99facac11801dfc,0xac919131319acacf,0xcac8c666cf9ac0e3,0xbac02f8cacac57f9,0x6acfb0e61189f0b0,0x6f0ace01dffb000e,0xab7b8b7bec8b0ac1,0xfd34f5bdcf01dfdb,0xcf3d7cf8c6606ffd,0xb15bec8c401df3d9,0xf0e6b5b5b15b10e6,0x16dc5b667f5b601d,0x5b05bfb99f26f661,0xe6366f01df0e5b0,0x6e16637f3b2e63b3,0xb3b7b011df7b3bab,0x3b31b1b61b339aba,0xc3bdb3b1e15b6b6b,0xb3b5b3b2e6a9f69f,0x2e65b15b1177f615,0x60e11e61e161637f,0xfc3bbcfdb3b1e11e,0xb3b5b3b1e6ccf6fc,0x1e15b3e1b9f63e15,0xe65b6db5bdb5b1e6,0x1e61e1be31e11e31,0xdbcc1e6be11e60e1,0xdf1611e65b6dbcc,0x6fb66640df0e6164,0x67c3636320f20f3e,0x920f20f5b5b611df,0x5b5b6ac36363a9f6,0xdf2e60b65b69c68c,0xbc9f5e6162e16ce0,0xe1b9f177f1d9fbbb,0xdf11e5bfcdbdbfc2,0x5b5bbbdbbbfc1850,0xbdb5b5e15bbb5bbb,0x360f3b8b3b38bdb5,0xb7bab5e13b8b3b8b,0x1b1b91b80f3b9ab7,0x3bac11ac6b6b3b3b,0x1ac3b3b9911df3b9,0xab8bab0e8b3bdcf1,0xc37b33bac7b19c11,0xb4d2e1ab1ab114d9,0xb3d7b1b1b4d7b3d7,0x6b8b5b14d3d7b6b6,0x1b11df8b8b116b8b,0xcac5bc11df33b33b,0xf7bdcab2e16b16ba,0x7d5bdcababdc7bec,0xdbdb115b1b1b5b1b,0x1015b5be11df5b5b,0x50df119c0e131fcf,0xc636f6b11df112f7,0x1de0dfaccbaccb6a,0x21df221df121df1e,0x50dfacdbac750df3,0xf9fac46facace9f7,0xc0e3ac9acac750df,0xdf9ac0e3ac980f9a,0xbac8cac9c8c66911,0xc1a50df1c11df0b0,0xb66ac6acd5fac61a,0xc0af87f20f20f66f,0xb18d1acace9f20fa,0xfcdb5b8b6f0f3b33,0xcfddc5bdc46f687f,0x5b8c3d3d8c66dcfd,0x5b5b7d5bdc0e6b5b,0xf5be11df5bdc0e6b,0xcf9f66115b66dc0c,0x660d2e5bdc5b87fd,0xb7bab0118b663113,0xbcb33cb0e1b63ab7,0xf6cb69003e65b6b6,0x6110e65bcb5b6697,0xe631617c6c31fb2e,0x68c69c6ac6933630,0xb005b5b00665b60b,0xcb6cb63e164e15b5,0x6cb61611b1b16c11,0x60110fb0cb60b68c,0xe61e101010105b01,0xb61b1197fae60e14,0x5b1efc0fbfb06e61,0x5b05b5b0fc0fc01e,0x1df660ab7ba7f63e,0xb7f33bdbdb656fb2,0xb7b8babab66f109c,0xe7b3bacdbabab7b8,0xb7bdb7bacacabab0,0x7b8b7bf7b7b4ddbc,0xd7b7bc7f4d7bec7b,0x3e6ab3ab34d3d7b3,0xb8b7bf7b3bab0110,0xc6b6b3b31b1b3ab3,0xe693b7b7b3b9c3b9,0x6abab65b6fb9c3b1,0xfc9c5d56f3e68c0e,0xac9cb7f5b5b7c363,0xf66fbfc9c3639ac,0xab60b65b9c5b6ac2,0x9cabab7b8b7b8bab,0xb04d9cac7b9c7bcb,0xf7b7bcbcbabab0e7,0x7f4d7bec7b7b8b8b,0xab14d3d7b3d7b7bd,0xfbdb033b301e6ab1,0xab08b8bf7b0ab0e6,0x7b0db6b6b011b1b1,0xbab65bdb01e6007b,0x6f0d56f1e68c0e6a,0xb66dd66fbfcdbdb6,0xcbcb5b5bbb161fcd,0xb65bdb5b6cb1610,0x6cc103cb08bfc8b6,0x31dfcb676fab7b8b,0xb3ab3ab98c8c1af2,0xcfc9ac0e3ac9ab9a,0xc0b0bac66fcacfca,0xf668c668c66ababf,0xcac231df5d8d5d76,0xfccbfccb8c8c5b9,0xe1cb0ab0ab1ab1ab,0xfc0b0bcb66fc0cb0,0xd76f8c668c66abab,0x5bdb0ddc66cb1af0,0x50df103cb08b5b8b,0xfcb6c4fec2af8b6c,0x36b36b90b0bf7fe7,0x5b9ac0e3ac96b96b,0x8cac9c8c5bac5bac,0xb0b6bcac666b6b66,0x5b5b831dfc4f0e60,0xbcb5bcb0b0bace7f,0xcb06b06b16b16b05,0x8ccbdb8c5b0cb0e1,0xb0b6bccb666b6b66,0x6cbf7f931dfc4f60,0x1106636b6b35b5b6,0xb0e1b63ab7b7bab0,0x3b1e65b6b6b8b333,0x65b6fb5b3b1e69fb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w439,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w151,w114,w146],[w142,w213,w19,w6,w5,w27,w114,w146],[w142,w213,w6,w5,w9,w27,w114,w146],[w24,w142,w213,w6,w5,w27,w114,w146],[w10,w142,w213,w6,w5,w27,w114,w146],[w142,w213,w126,w6,w5,w27,w146],[w142,w213,w6,w127,w5,w27,w146],[w142,w213,w6,w5,w27,w152],[w142,w19,w6,w145,w5,w27,w114,w146],[w19,w6,w145,w5,w27,w114,w146],[w6,w145,w5,w27,w114,w146],[w150,w142,w19,w6,w5,w27,w114,w146],[w150,w142,w6,w5,w27,w114,w146],[w150,w19,w6,w5,w27,w114,w146],[w150,w6,w5,w27,w114,w146],[w142,w19,w6,w5,w27,w116,w114,w146],[w142,w19,w6,w5,w116,w114,w146],[w142,w6,w5,w27,w116,w114,w146],[w142,w6,w5,w116,w114,w146],[w440,w142,w6,w5,w27,w114,w146],[w43,w142,w19,w6,w5,w114,w146],[w142,w161,w19,w6,w5,w27,w146],[w142,w161,w6,w5,w27,w146],[w142,w370,w6,w5,w27,w114,w146],[w163,w142,w19,w6,w5,w27,w114,w146],[w163,w142,w6,w5,w27,w114,w146],[w142,w19,w9,w27,w114,w146],[w142,w19,w5,w27,w102,w114,w146],[w125,w142,w19,w5,w27,w114,w146],[w142,w19,w126,w6,w5,w27,w146],[w142,w19,w126,w5,w27,w146],[w142,w19,w303,w5,w27,w114,w146],[w156,w142,w19,w5,w27,w114,w146],[w142,w19,w6,w27,w112,w114,w146],[w113,w142,w19,w6,w27,w114,w146],[w142,w19,w6,w127,w5,w27,w146],[w142,w19,w6,w127,w27,w146],[w142,w19,w6,w297,w27,w114,w146],[w154,w142,w19,w6,w27,w114,w146],[w142,w19,w6,w5,w27,w152,w146],[w249,w142,w6,w5,w27,w114,w146],[w320,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w164,w27,w146],[w142,w6,w5,w321,w27,w114,w146],[w142,w6,w5,w9,w27,w152,w146],[w324,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w441,w114,w146],[w142,w6,w5,w121,w27,w146],[w142,w6,w5,w310,w27,w114,w146],[w24,w142,w126,w6,w5,w27,w146],[w113,w24,w142,w6,w27,w114,w146],[w24,w142,w6,w127,w27,w146],[w24,w142,w6,w297,w27,w114,w146],[w24,w142,w6,w5,w27,w152,w146],[w326,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w442,w114,w146],[w142,w6,w122,w5,w27,w146],[w142,w6,w312,w5,w27,w114,w146],[w125,w10,w142,w5,w27,w114,w146],[w10,w142,w126,w5,w27,w146],[w10,w142,w303,w5,w27,w114,w146],[w10,w142,w6,w127,w5,w27,w146],[w10,w142,w6,w5,w27,w152,w146],[w328,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w102,w112,w114,w146],[w142,w6,w330,w5,w27,w114,w146],[w142,w6,w127,w5,w27,w102,w146],[w142,w6,w5,w27,w224,w146],[w443,w142,w6,w5,w27,w114,w146],[w142,w6,w444,w5,w27,w114,w146],[w125,w142,w126,w6,w5,w27,w146],[w125,w142,w6,w127,w5,w27,w146],[w142,w161,w126,w6,w5,w27,w146],[w142,w126,w6,w5,w322,w27,w146],[w293,w142,w126,w6,w5,w27,w146],[w219,w142,w126,w6,w5,w27,w146],[w219,w142,w6,w5,w27,w146],[w142,w126,w6,w5,w27,w123,w146],[w445,w142,w126,w6,w5,w27,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 3505 [0xbab663b33016b6b1,0x8b1100e1b61ab7b7,0x6fbfb01e65b6b6b,0x8e6ec7e65b5b01e6,0xb7b9c9cdbdba31df,0xec5b1e6b31df69c7,0x1df6db7b7bdb9cec,0xec6dbecec5b1e6c3,0xf5b667bec7b3d1e6,0xf31df6d4f3e6d31d,0x1c1fa31df013b306,0xf241df63afec08f0,0xcdbfb11628f18f4a,0xf6641df241dfbb1c,0x6b48f661841df138,0x8fbb110fdbfb15af,0x1df663d41df3c3f5,0x1cc9cfb386f6be4,0xbc666b6b666afe4f,0xb66b7c6c36b0b1e6,0xc66fb620f6933636,0xac602f8c66b31df9,0xf4af5b5b96f3af66,0xb1e6bc666b6b66e4,0x6bbb6c16bfb6dd60,0x31dfdb66011616b6,0x4f3afcb6b1f8c66c,0xe6b5b5b6658f18ff,0x8e63e6b1e6ec6e60,0x1b6b6b1e6d31dffc,0xfc3f38f28f6b1b6b,0xb0b5becfcfcec6a,0xb0b5becfcfcec5b,0xb6d3f0bc0b0bec5b,0xffc7af8b36f047f3,0xf0113a6f68f3168a,0xf1e060fd3f03b078,0xaaf00fcfc009af88,0x7f3bbaf05b006606,0xf51df00e51df03b4,0x1df3b00061df093b,0xf1011261df36f016,0x5f0e0b6f0e0361d,0xb03bfb03e60661df,0xdf6761df6fc3bfc3,0x5b3b5b5b3b2e6861,0xe66c1e66c6c9e65b,0xdf6961df6fc0fc01,0x5b5b05b5b02e6a61,0x3312e65b61e5b1e6,0xfac0cbcb0d3f8b91,0xfd61dfc61dfb61d,0xb8bf61dfe61dfcb7,0xb8b7bab311313318,0xf6b6b8b80f80f8ba,0xcb8b3b8bac8b071d,0xb171df8ba7f8b08b,0xd4f8b271df8b60f8,0x3f70fcafcbcbacac,0xcb009ac0cbcb60d,0x71df00daf471df1e,0xf0e015f00771df6,0xf03beaf0971df007,0x1bf093b0bf00fa,0xf0e0f71dfe71df3b,0x8b0a8f181df0e098,0xf8b08bcb8b3b8bac,0x8f70f481df8b381d,0x1df8b681df8b80fb,0xac3bac3b0cbcb078,0xac3b3b70f00c6f3b,0xc8f0cb0cb0ac3b,0xf0070fcb0cb0070f,0x81dfb81dfa81df70,0xf0e81df70fd81dfc,0xb0471df88f70f070,0xbdb4df81dfabc1f7,0xf3109c091df133bd,0xf07af00291df191d,0xcf3b0daf0b61df9a,0xf0e03b009121df01,0x61f0e0d8f00abc1,0x91df03b491df03d0,0x691df093bdb005,0x2bf0e09c791df3b,0xf04bf0a91df3bf0e,0xb68b68bc1f7b7bc1,0xb1ab19c7b7b3b7b7,0x3ab3db7b7b04d9ca,0xb07b4d7b7b4ddbab,0x1df4d7b7b3d7b3d7,0x6b3d7b1b1b7b1bc9,0x3b9c9c3b4d3d7b6b,0xf7b7bd91df0dbdb0,0xf3d3d2af0e7be91d,0x9c7b7b3b03bdb008,0x3b3b61f00f91df3b,0xdf0db7b7b09c3b3d,0xddb03d0061f000a1,0x3d7b61f07b1a1df4,0xd02a1df61f7b3d7b,0x8b7b0e67b8b61f03,0x7b7b07b3b7b3a1df,0x6b6b7b01b1b7b61f,0xc1f03d0e097b7b3d,0x1f00c1f3bc1f61f0,0xf0c61dffc0fc00ec,0x221df02cf3b0771d,0x8c4a1df1e03b009,0x3b33fecec008c8c,0x6a1df09005a1df,0xf0e07a1df0033f3b,0x8af010101033f33,0xdf9015f0d61dfaaf,0xf901b00321df03f0,0xdf0e09a1df008a1d,0xd8ff81df1e090aa1,0xf0e1f04a1df51f00,0x1df00ca1df09ba1d,0xfa1dfea1df99da,0x6c80f6c80f00b1df,0xdddd96c015fd61df,0xf56f51f020f20f09,0xafe1fe1fc4f51f76,0x2b1df0b2f1b1df93,0xf04b1df3b1df0c2f,0xf0e1fe3f05b1df51,0xd909fb08b1df7b1d,0xf020f0dd9dd9dd9d,0xe1f51f20f020f020,0x8b6068b9b1df51f,0xab003b0096ab1df,0xabab07bbb1df7b,0x990f001b1b01be3f,0x16b0c0f33fc0f0e0,0xfeafbafcb1df0133,0xbdba1df33f491d,0xb1df3beb1dfdb1df,0x6b18b668b0c1df0f,0xb7b7bab36b6b316b,0xbd1c1df0e1bbdbda,0x1df90f90f002c1df,0xbd4c1df3b3bbd3c,0xfc0f5c1dfc0fbd0,0xfafcbe51df68f0c,0xccbdbcb1e16c1df1,0x1241dfcbdccb0e1c,0xc0591dfdb017c1df,0x2f00ca1df05a1dfc,0xdf1e1db1df0dc008,0xe19c1df82f0e18c1,0xcdb00cc1e1ac1df3,0xbc1df82fdbccdbc,0xac0bff51df82f0dc,0xdbab2e3cbc1fdbac,0xda1df310fababc1f,0x1dbdbcc1dfdbdb0d,0xcdbdb5bf0ddb1313,0x1df0d3dcdb33bdbd,0xbcbcb0ddc3dc33ec,0x333b0e13bab1ab1a,0xe3dbfb3b3bdc0e3b,0xb0edb99ab3b3bab1,0xdcdbfb3b3bfc1df3,0xc6f9ac761df9693b,0x80f90acac9339116,0xc98c0e3991b1b01b,0xb902f8c99f91df9,0x1df0990303c1df0b,0x90e390e30d1df99a,0x1dffb9c9c3939393,0x61df061df6a6f01d,0x3f1f9601bfe61df8,0xf0e9f20f20f16f03,0xe7f32f231dfb7f32,0x1b01b904af01f01f,0x691df091df00e39,0x1df001f06a1df32f,0xd1df092d1dffb0eb,0xd1df932f94d1df93,0x7d1df6d1df901f5,0xf9d1df08d1df20f,0xdf20f020fad1df02,0xb01f32f01f32fbd1,0xffbcbcb3b3b5b3b5,0x3bec3310e6b13346,0x3b6b6b3b99ecec3b,0xcd1dfdb3b3b0e13b,0x33b95d1df3b93b3b,0x3b3b6bf3bfbfb8d3,0x3bc0f33fc0fc0ffb,0x1e3db11313dc3cb3,0x1df5b3b3ed1df30f,0x3acac5be71df5b16,0xecec33f791dfec1e,0x9c9c6b6b30fea1df,0x30f0e1df30ffd1df,0x1df361df1ec0f30f,0x2e1acc1f9ccbcbf7,0xdf1ccababc1f9cab,0xdbcc1dfdb9c5dfa1,0xc8d1df5d9c31e19c,0x5d18d9c109c8d9c9,0xc05d8d18d111e1df,0x1100e30ab3ab3aba,0xab1e19cfb008d0e0,0x1df09cdbdb00ab00,0xdf06008d9cfb009d,0x11cbcb6c8f0cb961,0x1b01b80f00110110,0xa1dfdb08c1001b,0x4c1df0b0b0b1f8c0,0xbdb03e18a1df0900,0x2e1df010fd1dffbd,0xb6f678f010101010,0xb6098ff61dfa61df,0x2f03b3cfddddb5f3,0xf42f1af66f42f111,0xe118f11f11ff7,0x2bf191df001b01b,0x1df011f07a1df42f,0xe1df3b3e1dffb0fb,0xfc1df3b5bfdd3b04,0x1dfdd3bdd6bf3bdd,0x1df042f05e1df00e,0x8e1df7e1df011f6e,0xb05b11f42f11f42f,0xb31e1ac04cffb005,0xb0e0ecec00ec30e6,0xfbfbdc3030306b6,0xf9c0c0ffb00ad1df,0x11006e1df1e09e1d,0x8d1ac10c0f33fc0f,0x1df40f1e19c0e131,0x181df5b05f5b01ae,0x3f3bfec1e1cbcb5b,0xb6b40f0b1dfecec3,0x1df40f1d1dfdbdb6,0x34f1ec0f40f40fbd,0xdfa8fcaf5b661df6,0xf9f26ff5f74f6e81,0xfdfddcdc28fc0f11,0x3f3d2a1df3d4bf8c,0xbe3fbe1df0ec8c3,0xc0fc0fce1df0b0b0,0xc1dfc0f0c1df0e6b,0xdcfddcbc1dfdcfd5,0xdf95d1dfde1df9dc,0xdf08d8dc0fc0fee1,0xf0f1df06e1dffe1,0x1e11e3110033f0ec,0xb8b8b1f1df7b8bab,0xf1df6b6b8b0e1aba,0x1df1311cc8b11332,0xbfb3f1df1133116c,0xb11abab33ab8b668,0xb6b7b4d1b1b7b11a,0xe3118c1df1311cc6,0x6c3e11e34d3d1e11,0xdccbcccbdbcb6c11,0x19c1df131641dfcb,0x11b16e31b331b32e,0xfbbbdbbbcc6e11b1,0x5f1dfbbfbbb4f1df,0x1168b68bdbccdbcc,0xe36b36b11ac1df13,0xf7bfbab2e16b16b2,0xfbfbababfb7b6f1d,0x1fb1b1bfb1b4f1df,0xc63f1dffbdcdbdb1,0x1dfdcfd38fdc116d,0xdcfbfbdcfddcdcbc,0xfb8c3d3d8cfbfbdc,0xbfb0b4f1df7f1df,0xd0ddc6b6bdcdc0b,0xb1e13b338b11bbbb,0x6b6b8b0e1ab8b7ba,0xacac3e13b8b8f1df,0xf7b670df9f1df11,0x3b7b3b1e168b68b1,0xb1ab114d9cab7bab,0x7b1b1b4d3d7b2e1a,0xddcb4d3d7b6b6b3d,0xbcb6c116c3e13bcb,0x148fcbdccb10fcbd,0x3bb2fbbbb80f3b3e,0xd3bdc3b10f3bdb3b,0xbb10f6e11b111b1d,0xbbbf1dfaf1dfbbdb,0xfdb10fcf1dfbbdc,0x5afdc1168b68bdb1,0x2fdf1df6b3b6b011,0xbab2e16b16b3b3b6,0xbbf1df62fdcab7b7,0xcdbdb11dc1b1bdc1,0x990e1b99ac669dcd,0xc99c8c33f1f3980f,0xc9311df1df0b0b98,0xf9e8ffb0e93bbaca,0xffb9c9c0e39ff1d,0xfdb1133cbcb1cc2,0xc1e1abab0110fdb1,0x12f2e16110ddc9c9,0x3bcbddcb5e143f11,0xdccb10fcbdbcb1e1,0xb3bfbbbbb3b58fcb,0xfdd3bdc3b10f3bd,0xbb002dffbbbdbbb1,0xfdb10f102dfbbfb,0x11ec1fb10115bdb1,0xefb3311cbcb6b6b,0x2df0efbdb202dfdb,0xfbdcdbdb11fbfb00,0xdcc0fdc9f1df66dc,0xbdcdc8c3d3d8cdc,0xdcbf1df302dfdc0e,0xfdc11dc99fdc6b6b,0xdcdc99dcfddcdcc3,0xdcfb002df402dffb,0x3110e3bbbb0d0d0e,0xe3ab8b7bab0118b,0x8b33502df6b6b8b,0x70df602dfcbcb3e3,0xab3e368b68bcc7b9,0xab7bab07b0331ab1,0x1b1b4dcc7b334ddb,0xe34d3d7b6b6bcc7b,0xac0ac20f06c336c3,0x41dfac8dacccac9c,0x80f0ce31b331b3e,0x702df09c0ccc2f0e,0xc0902df08d0802df,0xc9ccc20f08d0cc09,0x86f8d3368b68b9cc,0xb06b6b03e316b16b,0x2df52f8dab7b7ba,0x2df338d1b1b8d1b8,0xc8d8d9c9c0052fa0,0xdbccdb3311cbcb3c,0xdbdb1e3abab3b3cc,0xf3343f2e36330ddc,0x9cac0ac20f09e3f1,0x7c0e4fac8dacccac,0x2dffb7c9c7ccc0fb,0x9c0c02df7cfb7cb0,0xcc9ccc20f08d0cc0,0x33ec33b3fb335b9c,0xdbfb1133cbcb6b6b,0xb02df0efbdbd02df,0x8d9c9cfbfb33fbfb,0xe1b0011cb660fb,0x8c0db8c12f1080f0,0xe1cbcba02df0b0b0,0xe10e02df0fb0e00,0xf02df010ddfbdbdb,0xffddcdc602df66fd,0xbfdfd8c3d3d8cc0,0xfd802df012dffd0e,0xf8d11fda3f8d6b6b,0xdffb0edcfddcfd6a,0xfd8dfdfbb02df112,0x3abab0e3005d5d00,0x8b7bf7b8bab0118b,0x2df6b6b8b0e3ab8b,0x8b8b7b8bcb8b3321,0xfcbcb0e3cbfc8b33,0xc7bfc312dffcc70d,0x1dfdb9cababfc7bf,0xe7b3bababdbdbcc,0xddbabab0e7b04d9c,0x7bec2e7b61f7b7b4,0xc068b68b4d3dec0e,0xb0ab3e3ab1ab133a,0x412df00ab07b61f7,0xdb6b6b001b1b01b,0xb0e0512df0e07b7b,0x1fdbfcdbabab0dcd,0xfdbdd0ddd6cb6cbb,0x2e8cdb8cfbdbdb5b,0xb0bb412dfdb00ddb,0xdbdb0ddc612dfdbb,0xdb1db101512dfdb0,0xc1e3db0b0bdcdc0e,0x7bc7f7b8cfcacdba,0xcac6c336c3302f8c,0x1b6e3ec1df3fcacb,0xd8c7b7b8c2e31b33,0xb712df7c7c412df0,0xb8c7b8cdbbcbcdcd,0xb02f8ce70df7b8c7,0xcbc7cf70dff70df7,0xab33ab8b8bf70df7,0xb7b8bab33ab0118b,0x3b8b080df6b6b8b7,0xfc8b7b8b8b7b8bcb,0x80dfcbcbacaccbcb,0x1ab7b7b68b68bfc0,0x3ab7b7b0cc3b01ab,0xdb6b6b001b1b0ab3,0xc6690dcdb0e07b7b,0xc9cc938c8c1b1b9a,0x93ababcc0b0b933c,0x38c395d0e9fb938c,0xbbb08c8ccb66cb0e,0xdc0b0b0edb01100b,0xdfdb3b99fcdbabab,0xe8cfbdb8cdb3bfc1,0x3c6f9ac39390dfb0,0x71f2e984f9dd80f9,0xc99812df9c98c7c9,0x912df0b0b902f8,0x12df92b1df099fb9,0xb12df9e1f951f9a,0x9bbbb6363fb7c110,0xb97cfbc2f0e7c9fb,0x31b7c1b7c92d1dff,0x8c9c7c8c9937c31b,0xf99ac3397c0b0bfb,0x8c99c8c7c99d9980,0x994f11c12df0b0b9,0x9d12df9fb0e9bbbb,0x31b1b07c7c3663fb,0xc8c7c9c8c991b330,0x7c7cfbe12df0b0b7,0xc2b1df0900fb7c2d,0x7cfb7cfb7cfbfb97,0xf0093d1df097cfb,0xc07c1b0f12df1010,0x5d080f2b1df01b7,0xdf0380df022df05d,0xfb7c7cfb222df122,0xd5d322df020f20f0,0x380df831df422df5,0x7c9a1df096f380df,0xfb7cfb7cfb0e8ffb,0xf020f05d07cfb7c,0x80df5d522df20f02,0x2f9cfc7c7b7b5d3,0x97ca12df8c8c6363,0x4d1df7c8d0e8c98c,0xb02f9c31b31b997c,0x8d8d9c9920f7c7cf,0x92e8cac3397c0b0b,0xb8d0b0b97c9fb9fb,0x98cfb98c8c99c7b7,0x9c95d98c9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w142,w209,w126,w6,w5,w27,w146],[w142,w209,w6,w5,w27,w146],[w147,w142,w126,w6,w5,w27,w146],[w147,w142,w6,w5,w27,w146],[w142,w126,w303,w6,w5,w27,w146],[w142,w126,w6,w5,w27,w112,w146],[w113,w142,w126,w6,w5,w27,w146],[w142,w126,w6,w297,w5,w27,w146],[w154,w142,w126,w6,w5,w27,w146],[w446,w142,w6,w5,w27,w114,w146],[w447,w142,w6,w5,w27,w114,w146],[w142,w303,w6,w5,w256,w114,w146],[w142,w6,w5,w256,w114,w146],[w142,w209,w303,w6,w5,w27,w146],[w142,w303,w6,w127,w5,w27,w146],[w448,w142,w6,w5,w27,w114,w146],[w142,w349,w6,w5,w27,w114,w146],[w142,w155,w6,w5,w27,w146],[w156,w142,w6,w127,w5,w27,w146],[w353,w142,w6,w5,w27,w114,w146],[w142,w339,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w225,w146],[w449,w142,w6,w5,w27,w114,w146],[w142,w450,w6,w5,w27,w114,w146],[w113,w142,w6,w127,w5,w27,w146],[w142,w161,w6,w127,w5,w27,w146],[w142,w6,w127,w5,w323,w27,w146],[w221,w142,w6,w127,w5,w27,w146],[w221,w142,w6,w5,w27,w146],[w302,w142,w6,w127,w5,w27,w146],[w142,w6,w127,w5,w27,w124,w146],[w451,w142,w6,w127,w5,w27,w146],[w142,w6,w195,w127,w5,w27,w146],[w142,w6,w195,w5,w27,w146],[w141,w142,w6,w127,w5,w27,w146],[w141,w142,w6,w5,w27,w146],[w142,w6,w127,w297,w5,w27,w146],[w452,w142,w6,w5,w27,w114,w146],[w453,w142,w6,w5,w27,w114,w146],[w142,w6,w297,w5,w255,w114,w146],[w142,w6,w5,w255,w114,w146],[w142,w6,w195,w297,w5,w27,w146],[w454,w142,w6,w5,w27,w114,w146],[w142,w342,w6,w5,w27,w114,w146],[w142,w6,w158,w5,w27,w146],[w142,w209,w6,w5,w27,w152,w146],[w455,w142,w6,w5,w27,w146],[w258,w142,w6,w5,w27,w152,w146],[w142,w6,w195,w5,w27,w152,w146],[w456,w142,w6,w5,w27,w146],[w257,w142,w6,w5,w27,w152,w146],[w19,w6,w42,w5,w27,w116,w114,w146],[w19,w6,w42,w5,w116,w114,w146],[w6,w42,w5,w27,w116,w114,w146],[w6,w42,w5,w116,w114,w146],[w440,w6,w42,w5,w27,w114,w146],[w43,w19,w6,w42,w5,w114,w146],[w43,w6,w42,w5,w114,w146],[w161,w6,w42,w5,w27,w114,w146],[w117,w6,w42,w5,w27,w114,w146],[w370,w6,w42,w5,w27,w114,w146],[w163,w19,w6,w42,w5,w27,w114,w146],[w163,w6,w42,w5,w27,w114,w146],[w19,w42,w9,w27,w114,w146],[w19,w42,w5,w27,w102,w114,w146],[w125,w19,w42,w5,w27,w114,w146],[w19,w126,w42,w5,w27,w114,w146],[w118,w19,w42,w5,w27,w114,w146],[w19,w303,w42,w5,w27,w114,w146],[w156,w19,w42,w5,w27,w114,w146],[w19,w6,w42,w5,w27,w373,w114,w146],[w19,w6,w266,w5,w27,w114,w146],[w150,w19,w6,w42,w5,w27,w114,w146],[w369,w19,w6,w42,w5,w27,w114,w146],[w19,w6,w42,w27,w112,w114,w146],[w113,w19,w6,w42,w27,w114,w146],[w19,w6,w42,w127,w27,w114,w146],[w119,w19,w6,w42,w27,w114,w146],[w19,w6,w42,w297,w27,w114,w146],[w154,w19,w6,w42,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 3390 [0xb95b9fd5b93ac39,0x2df9c98cfb9fb92e,0xb0b7c902f8c9962,0xb0b9bc98d9fb9fb9,0x5d5dfb9722df6d90,0xd5b5b96c98d6c5b9,0xbbc5b87f5bfb5b9f,0xe0b5b0b0b5bbc8d5,0x9822dffb9fbe3f90,0xdf70dfbc9922df8d,0xfb5d1df96d722df6,0xb9bc9fd9b02dffb9,0xbfbbcfb8dbc6d0b0,0xfbc0b6d0bbc6d0b0,0x331b0b0b3663f70d,0xc9c8cfb7c20f7c1b,0xb7c5b7c7c6d998c7,0x12df7cb12df0b0b5,0xdf6d97c5d7cbc7cd,0x97c6d1df0b90b722,0xb0b6d6b7c6b5b7c9,0x22df7c1b7c7c0b1,0x22dfb22df7ca22df,0x722df6dbc7c5d7cc,0xdf5b5b7c5b7c6d6d,0x5d5bbc5b0af5be01,0xf0d1df5b0b0b5bbc,0x2df7cff1df7c7d1d,0x22df6d7c5d7cbcc0,0xc5d5dbc7c6d0b0bd,0xc0b0bbc6d0b0b6db,0x6d0e936ac696b6bb,0xfb930b1b0b1b0b1b,0xfb930bd22df6d0e9,0xc99e22df9c98cfb9,0xc30b0e39393302f8,0x2f9cfc9cabab9c9,0xc5d20f8c8c6ac6ac,0x7c97cf22df9c95d9,0x20f9c5d8d032df9c,0x32df9c91e9c8d1df,0xe8c9c8cfb39c3931,0xc9c0b0b8d8d0e9c0,0xc933997c7c9ac66a,0xbab8d0b0b0e9c8c8,0xc5dfb008c8cfc9ca,0xfb9c8c09c9d1df09,0x6ac6ac5b5b6b6b8c,0x97ce3f090b0b5b5b,0x396dfb00022df07c,0xb0b0fbad1df0fb39,0xfb9c232df9cfb8c0,0xbfbbcbc6dfb02f8c,0x66acf70df6dfb0b0,0xf7c332df7c20f9ac,0xf0e320f9432df920,0x9c8c0b0b532df920,0x1e5b6b6bfbfb8c9c,0xdf6d6d20f20f0b0b,0xf20fbd1df20f1d1,0xb8b0bfb0bfbbcbc2,0x18b6b6b8b338b6b8,0x6d5b8bab8b7bab01,0x8bcb3b0e8b36b6b3,0xacaccbcb5b8b5b8b,0x6b8b668b5b5bcbcb,0xab7b7bab006b11,0x6b6b3632df000e1b,0x1e8d1e0fb3b002d3,0xeec3b8d3b8d8d3b0,0x9abececfb3bdb3b1,0xb25f3b93b732df3b,0xb99ec3bfb3b9c3b3,0xc3b8d3bfb3becec3,0xb3b9c9c3b3b8d9c9,0x7b7b832dffbdbdbf,0xecec50f0e7bc70df,0x9c3bdbcd1df3b50f,0xec7b7b50f3bd02df,0x25f3b3be22df3bec,0x7b7bdb9cecec3b3b,0x25f3b3b932df0ddb,0x32df4ddbececfbdb,0xec7b3d7b25f3b7ba,0x50f3becec50fbc7b,0xb0b95b98d5b96b6b,0xf6d0e9fb90e0b1b0,0x99fb9fb90b0bd22d,0xf70dfbc99732df8d,0xd90b0b9bc9fb96d9,0xb6b5b5b6cb6cb8d6,0xbbe3f090b0b5b5b6,0xb8c01100b32dfbb9,0x1f8cfbdb932dfdbf,0x3b6bffb3b99ddfbb,0xbfb0b0bfbbcbcfb,0x6b1e39bf7d7dfb0b,0x7b8bab0118b38b0e,0xe3abab8b8bc32df,0xb338b0e35b6b6b8b,0x5b5bcbcb0e3cb5b8,0x6b6b133ac068b68b,0x2df00ab7b7bab331,0xf6b6b001b1b01bd3,0xe32df0e09c1e390,0xc336c330c0fc0f0e,0xac5bac5bac5b2e36,0xb35b0b0bacbcac9c,0xd32dff32df1b0e31,0xbc142df7c042df7c,0x7c0b0b6d6d7c9c7c,0xc9cbc9e3ed1df36d,0xb0bbc6d0b0b6dbc9,0xdd00b0bcb66cbbc0,0x32df0ddbb242dfbb,0xce32df0dd0e1dd0d,0xb5b5bfbfb8cdbdb8,0xfd1df0edd5b5b6b6,0xbfbbcbcdddd0e1df,0x38b117d7d0e0bfb0,0xf7b8bab1abab13b3,0xb6b8b0e1ab8b8b8b,0x7b8b11ac8b342df6,0xcac1acfc8b118b8b,0xc442dffc880df11a,0xab2e1cbcb68b68bf,0x3b7b61f7b3bab1ab,0xb1b91bf22df3b9ab,0xb3b119c6b6b3b3b1,0x3b9132df3b93b7b7,0xcb9ccb3b8d119c3b,0x8c7bd7f7b8c1e1fc,0xbbccb6c116c11b1f,0x7b8c1e11e1df1fcc,0xfbbbbf22df5d8c7b,0xe19cbcbc8d9c542d,0x8c7b8c2e11b111b2,0x7bb1f8c9bf7b8c7b,0xb9bfbbbcbb9bf9bf,0x1abab11ab3b330e8,0xf6b6b8b7b7b8bab1,0xb8b7b08b8baca60d,0xbacaccbacfc8b7b8,0x68b68bfca60dfcbc,0xab11abab11ab1e7b,0x9c6b6b3b3b1b1b3b,0xb10f9c3b997b7b00,0xf010f0cb6603b8d3,0xb00e18c8c1b1b010,0xd001abab10f0b0,0x100e18c0d0e018c1,0x20f80f01c8f0cb10,0x8c81f1e0bb00c9f0,0xb1f8c00642dfdb0,0xdf090fb742df0b0b,0x842df0e03b001b1,0xb33942df0e1f051f,0xfb0bb0fb6161fbb,0x2f1ebb0e0bb3e1df,0xb11b11bbb1bbbfbb,0xb0bfb8cdbbb8c1b,0x1b1b0ebb001661bb,0xb8cbbdb8c1b11bb1,0xbbbbfba42df0b0bb,0xfbbb1b1df09fbbb9,0xbbbb0bb4e1df03b0,0xbbfbbbfbbb0dbb0d,0xf9b42df3bb3b0fbb,0xb0ebb1bbb80f1b1d,0xb32dfbb0dbb0dbb1,0x42dfc42dfbbc80df,0xffbbbbbfb9dddd9d,0x1dff42df0d0de42d,0x9f4fc80dfc80df93,0xe02dffbbbbb8a1df,0xbb0ddd9dd9dd90d9,0x52dfbbfbbbfbbb0d,0xcb1100dc80df0d0,0xdb8c9d0080f00bb,0x9f33152df0b0b08c,0x2df0e0fb00fb0e0d,0x1b1fdbfcbb7b7b25,0xb5e1dfbb842df616,0x8cddbbbbfbb1fdbb,0xbbdc0e8c08c08c,0xbdcdcdb0011b11b,0xcfb0fb0cb110bb0b,0xb7bdc0b0b0bb02e8,0xe8cdb00d00db7,0xdc5b01cb100d08c,0xfbfb00fbfb005b,0x352dfdb08c2e0bfb,0xc00b0bbb0b1f8c00,0x52df7d00b0b0bc0d,0xb05bb4f5bfb0d0d4,0xdc5b5b06c0dc6c5,0xb0b5bbcdc5bbc5b,0x552dffbfbe3f05b,0x2dffbfb6e1df0,0x7d0b0bfbbcfbdcbc,0xfbc0652dfdc00e0b,0xc0dc07d452df7d9b,0xb7d0bbcdc0b0b0b,0xbbbddbb16619bfbc,0xbdb8c1b111b0b0bf,0xbbb5bbbbb7d008cb,0xf252dfbbbb942df5,0xdbbbc0b0bbb7e1d,0xb00b452df7d0bb,0xfbb7d6bbb6b5bbb0,0x852dfbb752dfb32d,0xbbbbb0b1b0b952df,0x452df7dbcbb0dbb1,0xbb7d5b69f5bc5f7d,0xbc0d5bbc5b5bbb5b,0x1df2e1df5b0b0b5b,0xf02df102dfbbbb8e,0x7d0b0b7dbc0d0dbc,0xba52dfdcbb0dbbbc,0xbbc0b0bbcbb7d0b0,0xfb0fb0016cb606b6,0xb1b0b1b7d00100fb,0xa52dfdc0e010b1b0,0xc00b52dfdb08c10b,0xbdb10b0e1011b1f8,0xb118b6b3b330e8bd,0xb8bab8b7bab6b6b8,0x1e8bac16b6b17d5,0xacaccbac5b8b5b8b,0x8b668b5b5bcbcb,0x3bab7b7bab6b116b,0x1c52df3b3b0e1b3b,0xbdc3b99009916b6b,0xc0dcdc03b0edc3bf,0xbfb00fb9c0ecec0d,0xd52df00ab1eec0f,0xc0e0ec0db0035f0e,0xfb0dcdbdb0dc0ece,0x52df0dbdb0fb9c9c,0xf0e7b880df7b7be,0xdb9e1df050fecec5,0x9c7b7b9c0202dfdb,0xfb9c35f00232dffb,0xec7b7b50f09cecec,0xc0035f00b52df0ec,0xf07bf52df4ddbece,0xfbc7bec7b3d7b35,0x5b06b6b50f0ecec5,0xfbfb0fb005b0dc,0xc0e00e0b1b0b0bfb,0xdfdc000b0ba52dfd,0xbc0dc09bfbc00d52,0x338b11dcdc00b0b0,0xb8bab18b0e6b113b,0xe1abab8b8b062df7,0x118b0e15b6b6b8b0,0xb5b11acac1ac5b8b,0x6b2e1cbcb68b68b5,0xdf3b9ab7b7bab16b,0xb6b03b1b1b91b432,0x2df3b93bdb1190f6,0xbc0f11c0f3b3b953,0xc116c115bcb5bcb3,0xcbbccbdbcb5b2e16,0x432df162df5b0b0b,0xf1362df262dfbbbb,0xdbcdbdbbc1e1ae1d,0xc1b0e11b17d0b0b7,0xb0b0b7d7dbbdbbbb,0x5bbc0b0bbc5e17db,0xb90b0b0e5b6b5b6b,0xdcdcbe1df0b0b5b0,0xdfbc562df8c462df,0xf0bfdec8cbcbc662,0xdfde1df91f0b762d,0xf0b0bfbfd2e0b112,0xbc0bbc0b0bbc862d,0xb6d0e0b30b31e0b,0xe0b1b2e0b962df2e,0xebc1e5b91e5b91b0,0xc9bc9fb9fb91e0b1,0xbbc6e0b1ebc3e0bb,0xcdcfd0b0b5b6b6b5,0xfd8cbcbc8ca62dfd,0x35b5bd2f0bfd6d0b,0xbfdfdee1df5b0b3,0xb0bbc0b0bb62df1e,0xb0b0e5b6b5b6b5b0,0xdffdbe1df5b0b2d0,0xb402dffe1dffdc62,0x8c0b0bb62df0b0bf,0xbcbce62dfbcd62df,0xf0bf62df0bdcec8c,0xbc0b0bbcdc2e0bd1,0x3e0b10b11e0bbc0b,0xb2e0b7d0b0b072df,0x1e5b01e5b1b0e0b1,0xc0fbfb01e0b1ebc0,0xe0bbc0bc01e0b1eb,0xcfddc5b6b6b5bbc8,0xbcbc8c0b0b172dfd,0xbe2f0bdc7d0bdc8c,0xdc0f1df5b0b115b5,0xbbc2e0bdc0b862df,0x2dbdbcced227b0b0,0x2427b90e23149c13,0x72df2ad20202eded,0x22db22372df42292,0x449c0049472df20,0x31319c2db2572df4,0x72df8b18b1ed9db9,0x1313db4db4471df6,0xdbeddbeddb00ed22,0xbaddbaddb00772df,0x9c2db242eb29292d,0x492d49c29c23b202,0xdf00872df9ed9db9,0x4a72df9ad9daf972,0xfdb4db40404db4db,0xdbaddbaddb00b72d,0x2ab90e20ad0c72df,0xd2ad20202d0fdb24,0xd4ed2edd0f2ed00a,0x2020242ab90e2ede,0x2df4229e72df2a0f,0x49082df200e2f7,0x2ccedcc2182df404,0xcced10f49cced9ed,0xcededcced00cced4,0x242eb29292ededc,0xdfcc2cc282df23b2,0x482df9492d4382,0xf9a0f9771df582df,0xf782df40404682d,0x982df882df10f41,0xfdb2242690e20a0f,0x2ad202edcc22a82d,0x133115f0900b82df,0x113160f8b08b6c10,0xd0c82df220db0cc3,0xf4400d82df09220a,0xb22426b90e20e82d,0x202edcc22f82dfd,0x1ad092df1d0090f2,0xe72df272df90f133,0x8b1133142192df22,0xfccdbdbcc311318b,0xdf1e2292df00c82d,0xd492df4499eaf392,0x2dfdb21592df1e11,0xd20202f72dfcc237,0x9692df2e1192df2a,0xfcb00792df9cb9cb,0x892df1e1cb9cb9fa,0x1a92df2e1992df11,0xdbccdbccdb00cc1e,0xdbcc1e30ad0b92df,0xdfcb1e310fedcced,0xbd92dfdbdb0bfc92,0xddbe92df13131dbd,0xd3f92dfeddb32dba,0x3320e121120e123a,0x39cc0e21e3ad23b2,0x1dbeb3b3bebdb3b9,0x2112200e21e31212,0x90a2df2332db20e1,0x1e01a2df1bf09003,0xb113133cb032a2df,0x331e01e33b32333,0x121213a2df1e09c0,0xd2282dfa0f0e21e3,0x2dfdb220e121122a,0xdf3b939333b0e24a,0xf1d1deb3b3beb690,0xb113133cbad35a2d,0xfcc1e3236a2df33d,0x382dfcc082df472d,0xe71df7a2df33adad,0x1d9a2df8a2df9c9c,0x3113cbcceddb7b1d,0xdf1e06c910191090,0xfaa2df00872df672,0x2df0e070f0e0482d,0xe9392df0ba2df0d8,0x9c92df00792df00,0xca2df09097a2df90,0x331ea2dfda2df1e0,0x99582df972df60f1,0x1a0f2d090ac90ecb,0x682dfa72df90f133,0xcedcced9ccc1e1cb,0xcdbd92dfdb9c0e1c,0x90df9c1a2df31e19,0xf71dfca2dfac19c6,0x90df1fa2dfed9c14,0x113340e3440e3416,0xcc0e41e1690df404,0x1009ceb00ebdb12d,0x12d4400e4343431e,0x3b003be92df34343,0xc98f02d00338a2df,0xe131010b2df41149,0x11e01e1014110100,0x9a2df3b003bdb1,0xdfa0f0e4343431e1,0x3434312d44ad4782,0xc400331deb00ebad,0xdf1d1100e41b2df9,0xac0e131690df12b2,0xf1e1413b2df119c1,0xf10f182df572df10,0xdfdbdb11adad882d,0xa2df1d1d3a2df2a2,0x181dfd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w134,w19,w6,w42,w5,w27,w114,w146],[w238,w19,w6,w42,w5,w27,w114,w146],[w19,w6,w42,w5,w27,w152,w114,w146],[w125,w6,w42,w5,w27,w114,w146],[w126,w6,w42,w5,w27,w114,w146],[w303,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w27,w373,w114,w146],[w376,w6,w42,w5,w27,w114,w146],[w6,w266,w42,w5,w27,w114,w146],[w6,w266,w5,w27,w114,w146],[w150,w6,w42,w5,w27,w114,w146],[w6,w381,w42,w5,w27,w114,w146],[w369,w6,w42,w5,w27,w114,w146],[w113,w6,w42,w5,w27,w114,w146],[w6,w42,w127,w5,w27,w114,w146],[w6,w42,w297,w5,w27,w114,w146],[w134,w6,w42,w5,w27,w114,w146],[w238,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w27,w152,w114,w146],[w4,w161,w6,w5,w27,w116,w114,w146],[w117,w4,w6,w5,w27,w116,w114,w146],[w4,w19,w126,w5,w27,w116,w114,w146],[w4,w19,w6,w127,w27,w116,w114,w146],[w4,w19,w6,w5,w27,w222,w114,w146],[w4,w6,w42,w5,w116,w114,w146],[w100,w19,w6,w5,w116,w114,w146],[w4,w161,w6,w5,w116,w114,w146],[w117,w4,w6,w5,w116,w114,w146],[w4,w370,w6,w5,w116,w114,w146],[w163,w4,w19,w6,w5,w116,w114,w146],[w163,w4,w6,w5,w116,w114,w146],[w4,w19,w9,w116,w114,w146],[w4,w19,w126,w5,w116,w114,w146],[w118,w4,w19,w5,w116,w114,w146],[w4,w19,w303,w5,w116,w114,w146],[w156,w4,w19,w5,w116,w114,w146],[w4,w19,w6,w127,w116,w114,w146],[w119,w4,w19,w6,w116,w114,w146],[w4,w19,w6,w297,w116,w114,w146],[w154,w4,w19,w6,w116,w114,w146],[w4,w19,w6,w5,w222,w116,w114,w146],[w4,w19,w6,w5,w116,w152,w114,w146],[w4,w6,w5,w27,w222,w114,w146],[w4,w126,w6,w5,w116,w114,w146],[w4,w6,w127,w5,w116,w114,w146],[w4,w6,w5,w222,w116,w114,w146],[w4,w6,w5,w116,w152,w114,w146],[w457,w19,w6,w5,w27,w114,w146],[w457,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w458,w114,w146],[w43,w4,w161,w6,w5,w114,w146],[w43,w117,w4,w6,w5,w114,w146],[w43,w4,w19,w9,w114,w146],[w43,w4,w19,w126,w5,w114,w146],[w118,w43,w4,w19,w5,w114,w146],[w43,w4,w19,w6,w127,w114,w146],[w119,w43,w4,w19,w6,w114,w146],[w19,w6,w276,w5,w27,w114,w146],[w221,w4,w19,w5,w27,w114,w146],[w219,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w5,w244,w114,w146],[w160,w4,w19,w6,w5,w27,w114,w146],[w117,w4,w161,w6,w5,w27,w146],[w163,w4,w161,w6,w5,w27,w114,w146],[w4,w161,w19,w9,w27,w114,w146],[w4,w161,w19,w5,w27,w102,w114,w146],[w156,w4,w161,w19,w5,w27,w114,w146],[w4,w161,w19,w6,w27,w112,w114,w146],[w154,w4,w161,w19,w6,w27,w114,w146],[w161,w6,w276,w5,w27,w114,w146],[w6,w276,w5,w27,w114,w146],[w221,w4,w161,w5,w27,w114,w146],[w219,w4,w161,w6,w27,w114,w146],[w4,w161,w6,w5,w27,w244,w114,w146],[w4,w161,w6,w5,w244,w114,w146],[w4,w6,w5,w244,w114,w146],[w245,w4,w161,w6,w5,w114,w146],[w4,w246,w6,w5,w27,w114,w146],[w160,w4,w161,w6,w5,w27,w114,w146],[w160,w4,w6,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 2360 [0xbab14322db4b2df2,0x14322dba0f2dbedd,0xfdbad092dfeddb6b,0xc72df6b2b2df5a2d,0x82df25b2df2982df,0x492df1de82df70fc,0x123214a8f32b92df,0xcc23b20233411291,0x323b90e323232cc2,0x33cc2db241129112,0x20e32326b2df2ad2,0x2911232c6f3b0e93,0xcc227b2dfdb22411,0xe323232333b202ed,0x8b31319c9c3b9320,0x3138b8b2df1e8bcc,0x8b9b2dfeddb8b91,0x9921128bad8bad8b,0xab2df0098b8b4114,0xdf9cc8b8b9ad9ad9,0x4114001e91212bb2,0xdf9ad98b8bcc9db9,0xf98b2df9092d0cb2,0xb8f70f8b008bdb2d,0x1e9fb2df9eb2df9,0xb009b0f9b0f909fb,0xf9092d0b0f9b0f93,0xb8f70f1c2df90c2d,0x3c2df92c2df960f,0xf000f2e000f000f,0xdf4c2df70f0070f0,0x70f7c2df6c2df5c2,0x1138b8b1331070f0,0xad8b98bcc8bdb8b3,0x9ac8b8b3b8c2df8b,0xf8b9c2df8bcb8b09,0x8bb8f70f8b8bbb2d,0x2df8bac2df70f08b,0x70fcc2dfcbcb8bbc,0xdfdb994114991212,0xc2df009edcc99dc2,0xbac2df9a0f98b8be,0x331fc2df1d8b9ad8,0xc8bdb8b31138b8b1,0xf98b0d2df8b08bc,0x32ad1e8bfb2df8ba,0xf404040e14933423,0xe1400141410f410,0xcb00143934143232,0xd411cc4db414c8f0,0x4323214111d2df4a,0xfdb4414001439341,0x110404edcc442d2d,0xb92332dbdb140e14,0xdbcccc00411498b8,0xc0cc70f70faddbad,0x98b8b92332eddb0c,0xccca0f000edb4114,0xfd81df7c2df9c9cc,0xccdbccdbdbadfc2d,0x8b93232ad3d2dfed,0xfcc2df70f70f8b9,0xccdbcc1414e81df7,0xd3d2df1d70fa0fdb,0xf0ad70f0e0c50dfa,0x4b882f81df7b4d2d,0xc4b884b471df7b8c,0x91df05d2df4b81b2,0xe9b74b2a4bf3f4b0,0xea0c04f0c191df50,0xdf7b772df50c4a70,0x4d2c1b4b222f8291,0xe299224725a5d2df,0xf009db9db9492d40,0x40c20c2d0f9ad9d0,0xd0f0094b88944b4b,0x929d0f29d0f4c4c9,0xbcc240e2d0f09004,0xdb42d0f23d20202a,0x4044db9c2022db22,0x27b27bcd2df292db,0xd2df240e2d8f0900,0xb0ed2df24c2028cd,0x27bdaf8d2df007b7,0x884b44b4b420c0c,0x220e04c4cfd2df22,0x9201e2df00e2df44,0xe20027b27b2e2df2,0xe2b202023c2b240,0xd2df272dfa49b24c,0x3e2df7b422b22cdb,0x4b420c0c27b9d2df,0xfd2df2b884b44b,0x91df5e2df224e2df,0x2b6e2df2b2b44224,0xba4ba2db9372df92,0xdfdb00db91eadba4,0xa7e2dfa2b92b9591,0xba2b22b202020e4b,0xba4b8e2dfa4b0ea4,0x2b6ea4ba4b2baa4,0x1df090e09292202b,0x2f3f29b0e2a2269,0xdf29b22a22a4b0e2,0xbae2df0e09b9b9e2,0xea4b0c4b0c09b9b3,0xc0e09c003b9b220,0x9225c0e00c9b001e,0x29b0e24c223b0e92,0xe2a4b0e24c23c2b,0x3b3b0e9b23b0e2aa,0x2b9b9b9c9b9b2beb,0x2df9b0ea4b0c4b0c,0xc9c2b9c472df22be,0x4c4c3c1e0c791df9,0xd440e2bce2df0c9b,0xa42bf02d0042d3b2,0xc440404f0e49b44,0xce2df3b00aa449b4,0x4b0aa0de2df4a44a,0xb0e0a440ea0c4b0c,0x4ba001e4b003bd,0x40042deb2d442b3b,0x44c43c2b0e44c44a,0x2beb00aa449b40c4,0xaadb0ea400e49ba4,0x2df1ea0c4b0c4b5c,0xbdb5cdb572df44ee,0xba4c4c3c1e4b3bfd,0x72df2b2b5cae2df4,0x2f4b24d2a91df7bb,0xdf4a29ba0e2df4d2,0xfe2df23c4bf3dc72,0x4c1e2df61ffd2df2,0x8b6ca49b22b6e2df,0x2c91df4d0e7b8b6c,0xe81b2c42c42c22c,0xc4c884c8800e801b,0xb0e927b920e4c1c1,0x882424b0e2f91df3,0xb29b25c24c20c29b,0x2d0047b2d4229b29,0xe4a4420c20a1df0,0xa4a42b44c44b4a88,0xc21a1df4d4e7b44,0xe4c0e804b44b44b2,0x7b3d7b0e4c880881,0x20c22a1df61f1e3d,0x4c84c84c4b44b40c,0x17b118b201e4c03e,0x2240e2004a29b26c,0xb24c20202eda20e8,0x4a9b29b22a22a422,0x84a8b429b8b2a4a4,0xa1df8b7b8b7b7b1e,0x1e842a28b4c8b4c3,0x41e84c24c29b29b2,0x1e4c5e84c44c4a4a,0x1df08b6c8b6c7b6c,0x1b4221b21b207b3a,0xc4c2e81b81b441b4,0x2f61f222f0e4c1c1,0x29ab22f22f422f22,0xf09002ab2ab0f2df,0xf3c3c20240e24a1d,0x3f2df42f2df21f2d,0x14f3b14fa2c02c,0xf2df00abab00e14f,0xb420c0c2ab771df4,0x3c3c5f2df2244b4,0xdf0446f2df3b220e,0x4ba3e4b08f2df7f2,0xe4b2cc9f72df92de,0x95a1dfcc00cc9cc2,0x24b9f2df4bcc9cc,0xdf4bcdcd22bcd202,0xcd1e4bcd2e4baf2,0xf0f3f2f3f2f3f02b,0xf090e092922f3ff3,0x8c20c0e24b226a1d,0xc0e24b4b231f0e2,0x3b0c0c31f0e031f2,0x24b4b0c4b0c00c0c,0xc001e0c9b0c3b0c2,0xabf08c8c0c0c0e0c,0xf3b04f404fabf0e0,0xd3b2d4404f04f404,0x44b47a1df02d0042,0xc41f0e48c0e40c4,0x44b441f3b00440c4,0xc4b04b4b04b4b41f,0xe4ba4b04b440e4b0,0x8c4b4b003b10f001,0xb10e2cd3b00cd08c,0x4d2df22426c91218,0xf2dfbf2df22cd2df,0xf2df2cf2df202020,0x2df22ef2df422cbd,0xf0049003df2022ff,0x2cb203df4044103d,0x2772a20e52256c52,0xdf09004bb22303df,0xb4044bb02e2428a1,0x4a20e54256c5449b,0x9002922403df455,0xc20227c04e29a1df,0xb27b27ba82df2927,0x20e82240e2004a29,0xa422b24c202022ca,0xa4a44a9b29b22a22,0xb82df745222b1c1b,0xfed2dfaa1df503df,0x3df22603dfbd1f2d,0x26c2015f90e04270,0x2df0b603df0e242e,0x22cd2bba1df90fdf,0x90e2121ef2df2cb1,0xfeb0e2ca1df09009,0x24b4b22aa22803d,0xe2eb2703df22b2,0xdf00feb00eb00f22,0xdf4ba7cda1df3ff2,0xdf00fa03df22f903,0xa1df3003df00fb03,0x3df2f2df0c9b7ce,0x3df4babbfa1df11,0x3df00fa03df22fc,0xb0b1df1203df00fd,0x26c90e23f2df4bab,0xf22f03dfe03df224,0x13df202113df013d,0xb215f0900313df22,0x2ac2ac242cb2928,0x94cb8b4ac2ac23b2,0xf8b08b80f98b98b,0x404cb4cb48b98b96,0xf70f0070fcb4cb40,0xdf613df513df413d,0x26c22070f070f713,0xe2421b1df09002,0x22b1df0900226c24,0x23b1df7be03df02e,0x7bf03df2922c22f8,0xe24b1df090027b2,0x3df24c2022c22f24,0xb1e84aa429b9b281,0xe842a21e4c61f2e7,0x1e84c24c29b29b21,0xe4c5e84c44c4a4a4,0x29ab22f22f8222f1,0xf09002ab2ab113df,0xf3c3c20240e25b1d,0x6ca13df28b6c913d,0xc40e2e3f090026c2,0xfbd2022c2c20e822,0xdf313df1cb13df53,0x3df813df7b1dfc13,0xc8b8b6c22603df91,0x82c41c1c421c1c26,0xdbd22bd1b1bbd2c8,0x4228b1dfbdd13dfb,0xbdbd4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w238,w4,w161,w6,w5,w27,w114,w146],[w279,w4,w19,w6,w5,w27,w114,w146],[w117,w163,w4,w6,w5,w27,w114,w146],[w117,w4,w19,w9,w27,w114,w146],[w117,w4,w19,w5,w27,w102,w114,w146],[w117,w4,w19,w126,w5,w27,w146],[w156,w117,w4,w19,w5,w27,w114,w146],[w117,w4,w19,w6,w27,w112,w114,w146],[w117,w4,w19,w6,w127,w27,w146],[w154,w117,w4,w19,w6,w27,w114,w146],[w117,w4,w19,w6,w5,w27,w152,w146],[w150,w117,w6,w5,w27,w114,w146],[w394,w117,w4,w6,w5,w27,w114,w146],[w279,w117,w4,w6,w5,w27,w114,w146],[w279,w4,w6,w5,w27,w114,w146],[w4,w398,w6,w5,w27,w114,w146],[w117,w4,w126,w6,w5,w27,w146],[w117,w4,w6,w127,w5,w27,w146],[w238,w117,w4,w6,w5,w27,w114,w146],[w117,w4,w6,w5,w27,w152,w146],[w19,w6,w386,w5,w27,w114,w146],[w4,w19,w6,w5,w319,w114,w146],[w163,w4,w370,w6,w5,w27,w114],[w4,w370,w19,w9,w27,w114,w146],[w370,w6,w386,w5,w27,w114,w146],[w6,w386,w5,w27,w114,w146],[w4,w370,w6,w5,w319,w114,w146],[w4,w6,w5,w319,w114,w146],[w402,w4,w6,w5,w27,w114,w146],[w4,w162,w19,w6,w5,w27,w114,w146],[w163,w4,w19,w9,w27,w114,w146],[w163,w4,w19,w126,w5,w27,w114,w146],[w118,w163,w4,w19,w5,w27,w114,w146],[w163,w4,w19,w303,w5,w27,w114],[w163,w4,w19,w6,w127,w27,w114,w146],[w119,w163,w4,w19,w6,w27,w114,w146],[w163,w4,w19,w6,w297,w27,w114],[w163,w4,w19,w6,w5,w27,w152,w114],[w279,w163,w4,w6,w5,w27,w114,w146],[w163,w4,w162,w6,w5,w27,w114,w146],[w4,w162,w6,w5,w27,w114,w146],[w163,w4,w126,w6,w5,w27,w114,w146],[w163,w4,w303,w6,w5,w27,w114],[w163,w4,w6,w127,w5,w27,w114,w146],[w163,w4,w6,w297,w5,w27,w114],[w163,w4,w6,w5,w27,w152,w114],[w252,w4,w19,w27,w114,w146],[w320,w4,w19,w27,w114,w146],[w4,w19,w164,w27,w114,w146],[w4,w19,w321,w27,w114,w146],[w4,w19,w9,w27,w152,w114,w146],[w4,w19,w102,w112,w114,w146],[w4,w19,w127,w27,w102,w114,w146],[w4,w19,w5,w27,w224,w114,w146],[w4,w19,w5,w27,w459,w114,w146],[w125,w4,w19,w127,w27,w114,w146],[w147,w4,w19,w6,w5,w27,w114,w146],[w154,w4,w19,w126,w6,w27,w114,w146],[w4,w19,w126,w322,w27,w114,w146],[w219,w4,w19,w126,w27,w114,w146],[w4,w19,w126,w5,w27,w123,w114,w146],[w4,w19,w209,w5,w27,w114,w146],[w147,w4,w19,w126,w5,w27,w114,w146],[w147,w4,w19,w5,w27,w114,w146],[w4,w19,w126,w27,w112,w114,w146],[w113,w4,w19,w126,w27,w114,w146],[w4,w19,w126,w297,w27,w114,w146],[w154,w4,w19,w126,w27,w114,w146],[w4,w19,w5,w460,w27,w114,w146],[w4,w19,w461,w5,w27,w114,w146],[w118,w4,w19,w297,w27,w114,w146],[w154,w118,w4,w19,w27,w114,w146],[w4,w19,w6,w5,w256,w114,w146],[w4,w19,w303,w5,w256,w114,w146],[w4,w19,w5,w256,w114,w146],[w462,w4,w19,w5,w27,w114,w146],[w4,w19,w303,w127,w27,w114,w146],[w119,w4,w19,w303,w27,w114,w146],[w4,w19,w155,w5,w27,w114,w146],[w156,w4,w19,w127,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 2177 [0x1df6b713df3c83c8,0x570b1cb13df2c89b,0xd2dfe13dfc82df75,0x1c0bdf13df5f2dff,0x23df0e0eaf90f1b,0x1fafcb00110123df,0xb05505223dfeb0e0,0x2b0f13df224baa4,0x200fb0e0fb92f0e,0x323df0ebfb92f02,0xbf30423df92ffb0,0x2f523df14f54b4b5,0xf90e0723df623df9,0xe209220055201b,0xf00923df823df2e2,0x3b23df92f2b5a23d,0x3df6f2df2b5e71df,0x4f70c0c7f71df1c2,0xdf923df92f523df1,0x7004098f2d0e0d23,0x3df3e43b43b2d447,0x23df4c23df3b3b62,0x1df1f23df92f5c7e,0xfa23df7f2df5c718,0x2df27fe82df21ba8,0x23dfd6f228f2df1e,0xdf6c060f42423df1,0xe03b0cbd82df0033,0xf0e0233df0133df2,0x3b0433df0333df15,0x5d2df2c0533df0e0,0x23df1c08233df7b,0x8b6c00333df633df,0x882c577575576c8b,0xcbdbd00bd733df2c,0x8b6c06c833df08b6,0x2c41b1b421b1b200,0x1b1b22c2c00e80,0x3b9900933dfd6fbd,0xb1b021b6c1b0c6f9,0xb1e02a33df243e21,0xb1b021b6c1b0c8fc,0x33df0e43b4424241,0x1cd81df6b3c83c8b,0x27f27fc33df933df,0xc3ce81df27f533df,0x42201c1c020e1c03,0xb10e200c33dfd6f4,0x2dfad22426c91218,0x202d33dfa0f222e,0xe33df422cb1d2ad2,0xdf00491d2022ad22,0x82df2921d4044690,0xe2004a29b27b27bf,0x202022ca20e82240,0x29b22a22a422b24c,0xb2b6c22ba4a44a9b,0xcb100e240e200222,0x990e2121e33df2,0x22aa22f33dfeb0e2,0xe2eb22b202024b4b,0xeb2b222b2cd2b0,0x22426c90e20e2beb,0x43dfa0f22043dfad,0x43df1d001d202021,0xc2ac242cb2928b22,0xb8b4ac2ac23b202a,0x8b343df98b98b94c,0xb48b98b9ab1df8b0,0xfcb4cb40404cb4c,0x2920ad01d2ead00a,0xe20027b27b043df,0x20e2b202022c2b24,0x2e7b1e84aa429b9b,0x1e842a21e4cbb1df,0x41e84c24c29b29b2,0x1e4c5e84c44c4a4a,0xcab1df8b08b6c6c0,0x82c41b1b421b1b26,0x220e01b1bbd222c8,0xdf0d6f443dfd6f44,0x2b2cb1df543df292,0x3df4e2df47251b1c,0xb1743df023dfbd64,0xfeb843df2b2b1cbc,0xbaa4beb552b5943d,0xf22743df00f13df4,0x5a0df2b5a0df192d,0xba43dfdb1df5a0df,0xe2b22b2cd2bcd0e2,0x43df2beb2bb43df0,0x52b72bd43df2bebc,0x22b31f2beb1df40f,0xb0abf5c53b2bbb50,0xe9229b9b1deb5522,0x21fcd0e2eb0e23b0,0xf73b3beb5c3b2e2,0x5c41f5cfb1df5c53,0xb3bcd2b702b0743b,0xeb2d44aa771deb42,0xb4421fcd2e4eb400,0x92df21c00e400eb2,0x21f6e2df0c1df1d4,0x42d43df123dfbd22,0x33df1b733dfbd01b,0xe43df2b21c1dfbd7,0x43dfbdbd8b6c8b6c,0xc421c1c22c1dfbdf,0xd733df2c882c41c1,0xb7bd53fbd1b1b2b,0xc1c2b223c1df220b,0x94c4c21c1c2b21c6,0xc2eb23b0e242e23b,0xb444c1df440b0b55,0xc41c1c2b21c6c1c2,0x2e4eb44242004c4,0xbd20e1bbd4c4c2b4,0xd1dbdbde43df1b1b,0x2bcdcd44225c1dfb,0xb4b1ea4b0e53e12b,0xb053dffb00223dfe,0xf153dfeb2b943dfe,0xdf9e1592df11253d,0x4b27e2dfa21e17c1,0x3df22b202029f2df,0xdfa4ba4ba4ba4ba4,0xba1e4b3e102b0353,0x1e4ba2e4ba4b0e54,0x18c1df9e1892df11,0xb0deb0e4ba4b4b1e,0xb5e4b2beb2bebfbe,0xf02fe1992df111e2,0x82fbb01e19c1df82,0x8e2dfa4b223dfeb0,0xf0082f00af2df4ba,0xa4bb43df02b0323d,0xbb453dfeb0e54b1e,0x4ba4b4b553dfbbeb,0x2b082fa4ba4ba4b,0xc1df00fe1a92df11,0xdfebeb2bebeb1e1a,0xbebcd4ba2ba4b943,0xf2beb2b2bebfbebf,0xa653dfa2ba4bc43d,0xeb2b453dfeb2b4ba,0xa4ba4ba4b0e52b2b,0xdfb92df1e2baa4ba,0xcb1cb15a0df2b5a0,0xdf82f5a0df82f82f,0xf2cd2b2b353dfbc1,0x3df82ff13df2753d,0xfeb2b2bd43df2b42,0x52b5eb5453df853d,0xe2ba4ba4b0e2b82f,0x2dfdbcc02b2b0e03,0xbaa0c0cadbdbccd9,0xdfdbccdbdbcca4b4,0xc0e4b2bcc2bcccc1,0x23df0d0da03df0e0,0xa0ca0c4b4ba1e2b5,0xba4ba4ba0ca0ca0c,0xcdbe92df1e2b4ba4,0xa555bf0d1edbaaca,0xea623df0d4b4b04f,0xb2b4b4bbb0e5a0d1,0xaa953df0da2b0ea2,0x1df0d5e3f92dfa2b,0xdf0d4b4bf3fa55ec,0xdf0da77c7a7aa723,0x52b0ea2aa2baa953,0xccbcca3b3b1e2b5,0xe0cbb0ca0c0c3b3b,0xc55a2ba3b70c771,0x7adb3b2b3b0c220c,0xa3b0ea0ca0cbb0c7,0xdb3b3bebdb3b3b2b,0xaa0e3ba55fc1df3b,0x520b2b1b2beb4b4b,0xc0d1df5b6b2df742,0xc27c7ca33df0bbc5,0x1225cbc1d1df5577,0x722d1df3b2e921cb,0xb24b2a202e27c272,0xceb559b9b7c27c23,0xf0559b9b72055097,0xd1df09002922a53d,0xd1df7c20227c3e23,0x2cb220e9b27ca8c4,0x2727275d1df3b2e9,0xb0e2aa220e74e2eb,0xfeb3b3beb5c30f23,0x7c0b6d1df7c00e31,0x7c77c2b2bcbcb27c,0xdf0a2df2255aa77,0xf9a0df30f30f0e9a,0x9e2df7c7c7d1df30,0xf5c5c823df30f31f,0xf30f31f31f30f30,0x9c9bcbcb9c1a2df3,0xf3f9b778d1df5d1e,0xea9b923df5d0c0c,0xc5c0c0c7c0e79b5d,0xb53df5d9b5c0e9b5,0x4b559b9c9b5c9b9b,0xc9b00e9b4b9b4b7c,0xd1df09c00eb9c005,0xeb0c0caa0e09b779,0xf0e0f0febf0f005c,0xc3e05577ad1df0f0,0x31feb0ebaa002b07,0x40f1e09bc53df9b0,0x5c5c00f00f31f31f,0xf40f9b9b77c77c7,0xfcbcb00f2a2df004,0xbd1df40f00f40f40,0x3df40f31fae2df77,0x3031f31f5c5caaa2,0x9b9b2e51e01e503e,0xbbd53df77aabb0e0,0xe3b55bb3b3b3e33b,0x3b23b0ea3b3b0e72,0x9b5c5c3b3b9b9b55,0x50505c5cfb3b3b9b,0xac005c5c0ebaa50,0x5c1e00e9b2e0550e,0xb5c5cacac575570e,0xbcbcb0040f40f9b9,0xdf5c5c40f5caabbb,0x5c40f40faa0df3a2,0x7b27b7b2df292abf,0xc0e23b99a29b9b22,0xb23b24ba20e3c220,0x9ba22aa22b3c3c23,0x9b29b29b29b2a2a2,0xe92990e2aeba3baa,0x9b223c23c3c223b0,0xa0e23c3c2cd2b0e2,0x3b23b22b25ceb22a,0xb9b2beb3b3b0e9b2,0xb2ea2db94a2df929,0xd1dfdb93bdb91ead,0x20ea2a9ba2b92b9c,0x2b22b23b23b2a4ba,0x9ea2b2eae53df4ea,0x3bbbcbcb3b2b3b2b,0xb3b5522aa773b73b,0x3b5c0e3bfbba0df3,0x3b2e5c3b3b5c5c1e,0x3b3bebf0f3bf0f0e,0x4e3b55776bf3bf0f,0xe53dfa3b3bbb5cbb,0x3beb9b9b30f1e3ba,0x73b2b2bfb0e41feb,0x2b3beb9b9b73b73b,0x773b3bcbcb3b3b2b,0xf0e2b1e3b0ea2e3b,0xbed1df30f5e36a2d,0x30f31fbe2df552b2,0x55aa7c0e77cb23df,0x1f30f30f9b9b30f2,0xfd1df775bb30f0e3,0x2bbc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w156,w4,w19,w127,w27,w114,w146],[w119,w156,w4,w19,w27,w114,w146],[w4,w19,w6,w27,w225,w114,w146],[w4,w19,w6,w27,w463,w114,w146],[w141,w4,w19,w6,w5,w27,w114,w146],[w4,w19,w127,w323,w27,w114,w146],[w221,w4,w19,w127,w27,w114,w146],[w4,w19,w6,w127,w27,w124,w114,w146],[w4,w19,w6,w195,w27,w114,w146],[w141,w4,w19,w6,w127,w27,w114,w146],[w141,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w464,w27,w114,w146],[w4,w19,w6,w465,w27,w114,w146],[w4,w19,w6,w5,w255,w114,w146],[w4,w19,w6,w297,w255,w114,w146],[w4,w19,w6,w255,w114,w146],[w466,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w158,w27,w114,w146],[w4,w19,w372,w6,w5,w27,w114,w146],[w4,w246,w6,w5,w27,w152,w114,w146],[w4,w19,w6,w5,w27,w114,w268,w146],[w279,w4,w6,w5,w27,w152,w114,w146],[w4,w19,w209,w5,w27,w152,w114,w146],[w258,w4,w19,w5,w27,w152,w114,w146],[w4,w19,w6,w195,w27,w152,w114,w146],[w257,w4,w19,w6,w27,w152,w114,w146],[w4,w6,w5,w253,w27,w114,w146],[w166,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w254,w114,w146],[w4,w6,w5,w253,w27,w152,w114,w146],[w4,w126,w6,w5,w121,w27,w146],[w4,w6,w5,w216,w121,w27,w114,w146],[w4,w6,w5,w216,w27,w114,w146],[w325,w4,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w310,w27,w114,w146],[w4,w303,w6,w5,w310,w27,w114],[w24,w219,w4,w6,w27,w114,w146],[w24,w147,w4,w6,w5,w27,w114,w146],[w24,w4,w6,w195,w27,w114,w146],[w24,w141,w4,w6,w27,w114,w146],[w24,w4,w6,w255,w114,w146],[w4,w6,w5,w216,w27,w152,w114,w146],[w24,w4,w6,w195,w27,w152,w114,w146],[w4,w6,w217,w122,w5,w27,w114,w146],[w4,w6,w217,w5,w27,w114,w146],[w327,w4,w6,w5,w27,w114,w146],[w4,w6,w122,w127,w5,w27,w146],[w4,w6,w312,w127,w5,w27,w114,w146],[w4,w6,w312,w297,w5,w27,w114],[w10,w4,w209,w5,w27,w114,w146],[w10,w147,w4,w5,w27,w114,w146],[w10,w4,w5,w256,w114,w146],[w221,w10,w4,w5,w27,w114,w146],[w141,w10,w4,w6,w5,w27,w114,w146],[w4,w6,w217,w5,w27,w152,w114,w146],[w10,w4,w209,w5,w27,w152,w114,w146],[w4,w6,w329,w5,w27,w114,w146],[w4,w6,w330,w127,w27,w114,w146],[w262,w4,w6,w5,w27,w114,w146],[w4,w6,w127,w5,w27,w224,w146],[w331,w4,w6,w5,w27,w114,w146],[w467,w4,w6,w5,w27,w114,w146],[w126,w6,w276,w5,w27,w114,w146],[w4,w126,w6,w5,w244,w114,w146],[w160,w4,w126,w6,w5,w27,w114,w146],[w4,w161,w6,w322,w27,w114,w146],[w4,w161,w6,w5,w27,w123,w114,w146],[w147,w4,w161,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w332,w27,w114,w146],[w293,w219,w4,w6,w27,w114,w146],[w293,w147,w4,w6,w5,w27,w114,w146],[w4,w126,w6,w218,w5,w27,w114,w146],[w333,w4,w6,w5,w27,w114,w146],[w219,w4,w6,w218,w5,w27,w114,w146],[w4,w6,w218,w5,w27,w114,w146],[w4,w126,w6,w5,w335,w114,w146],[w147,w4,w209,w6,w5,w27,w114],[w210,w4,w6,w5,w27,w114,w146],[w4,w209,w6,w5,w335,w114,w146],[w4,w6,w5,w335,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 1784 [0xbb5bb52b2bb0fb0f,0x2df3b3b30f30faa5,0xf30f30facacb0f8a,0xe2df550e1df30fb0,0x9b9bc23df30f41fc,0xc5755741f41f2b2b,0x30f2b9b9b7c7caca,0xfaa2b2bcbcb2b2b,0xdf9a2df3b3b30f3,0xa2dfcd2b30f30fca,0xf9b771e1df5d5e1f,0x5aad23df5d0c0c04,0xbb53df5d9b5bb59b,0x75c9baa4a9b5c9b9,0x4b09c9b001e5c7,0xb551e4b04b9b4b4b,0x44b4b779b5c9b054,0x5220b5c1b05c04b4,0x2b2e1df5b1d2df47,0xe4bbbbb33df0bbc,0xdf02d00ebbb43bb3,0x4bb2e4bb454543e1,0x7aabb4bb4040c49b,0xa54bb77bb2dbbeb7,0x4bb44f53dfbb77a,0x44bb3e44e1df02d0,0xabb9b8c5e1dfbb40,0x2d004aceb2d0e40e,0xe454545eb46e1df0,0x1feb00eb2b545453,0x41f40f400e49ba44,0xbb0b7e1dfbbbb41f,0xbb5bb5c5cacac4bb,0xdf0b2df4477aa55,0xfea0df40f40f0eea,0xde2dfbbbb8e1df40,0xf2b2be23df40f41f,0xf40f41f41f40f40,0x75571e01e703e104,0x3df55aa7c3b00aa5,0x5053e07703e10006,0xa9ba02b2b00aa50,0xd2df42d400aa7704,0x4aa4eb9b47b47b2,0x40ca40e3c1e44b40,0xa4aa4a2b3c3c4040,0xa4a4a49beb9b0aa4,0xd2d4eb2d44a4a4a4,0x43c43c3c44a40042,0x9b443c3c4abf2b1e,0xbeb00aa42b4eb9b4,0xf2d40ea404042b42,0xb9c2e9b49c2d1b2d,0x1df9c009c2d9baa9,0x9b40ea5c2d2b2d9e,0xb404049b0c9b49ba,0x3df9b9b1ea9b5c42,0xa9ba2e9b5c2e9bc5,0xac002b05ca9ba9b,0xdf007744aa55050e,0xb2b1e02b0e0fbfa0,0x5e13b2df02e2b002,0xdf5c5c77ae1df40f,0xb5f23df40f41fee2,0x41f40f40faa5bb5b,0xf41f40f477aa41f,0x75578ca8db4b2df4,0x4cbe1df6b163dfa2,0x5b5b2dfbdd6fbd3c,0x57753dfbdbcfe2df,0xe1dfce1df053f275,0x30f5c52b2b20b0bd,0xf3b31f22b263dfeb,0x3df363df0b0bee1d,0xeb5c40b0bfe1df46,0x42b40f2b75c363df,0x3df0b0b0f1df041f,0xb8b6c8b6c463df26,0xbeb4f1dffbf0ffbf,0x745252ebeb453dfe,0xb2c2ceb0e8eb2c74,0xb8b6c1e2bbbbb2be,0xc1b771b1b551b6c8,0xbebbb51b1b52c882,0xc5f1dfbb830dfbbb,0xbb2bbbbb553dfbb7,0xa4b4ba9b0c0c9b0e,0x1e4c6f1df2e7b3e8,0xca4b4b653dfa9ba,0xc4c0c9b0c9b3e8a,0xb4c4ba4ba3e80c4c,0xf1df1e4c7e84b4c4,0xbbb2b53c4c853df7,0x76c71b2770e2992c,0xf1df1b2bb1beb21b,0xb6c8b6cbbbb2b1ca,0xf62f1b0df62f62f8,0x545452522b2bbf1d,0x2bbbbb2b2b2c882c,0x21b1b26c8b8b6c2b,0xcbb0e8bb2c1b771b,0xbbb2bbb71b1b72c2,0xebbcf1dfbb050dfb,0x23b90b20b2df1df1,0xaa21c76c71c2770e,0xc2b21c22b1ceb0e2,0x5cbcb3b0e27c24c4,0xb0e9563df7c55aa5,0xc30f0b753f1be8f3,0xbcbebeb44ff1df77,0x5002dffbf0ffbfbc,0xbbbb2bebeb0eaeb5,0xbbbbb40f0ebb2b2b,0xbbbebbb77aa55cbc,0xbbb102dfbb050dfb,0xa3c4b9b0ea4ba4bb,0x4ba4ba4ba4b3ca4b,0x2df2edb1ea1e9ba,0xb3ea5e9b3ea1e2b2,0xb2b7302df1e2b4b4,0xb2b72b402df0b0bb,0x8b6c005c1c702dfb,0xf2b0df52f52f8b6c,0x25c5c5252802df52,0xc005c5c2c882c477,0xb551b6c8b8b6c5c5,0x2c00e802c41b1b41,0xdf005c051b1b52c,0xcb0e07c0902df083,0xb6c1b5eb454454ac,0x2a02df0e41b1b051,0xc5eb454450040b0b,0xc4c41c1c2b51c6c1,0xbeb2b0e49b9b0e44,0xfbf0ffbfbcbcb22e,0xebeb0eaeb77b02df,0x7cbb7c5c5c7c7c5c,0x5aa77cbcb7c7c30f,0x7c830df7c7ceb7c5,0xb0c9b0c7c7cc02df,0xc3ca0ca3c0ca9ba9,0xa9b0c9b0c9b0c9b0,0x2dfdbccdbdbcc5e,0xc02fea2bcc2bccd,0xa55cbcb4bb1e2b0c,0xe0422663dfbb77a,0x50b53f1be02df02d,0x12dff02df40f5bb,0x52b112df0b0b05c5,0x2d0046c8b6c7c5c,0x42c442c22c2412df,0xc2b1c1c4a42c40e8,0xe577512df02d004a,0x8441b1b0e450e1b0,0x6c8b8b6c2b44b448,0x882c1b551b22c2c2,0x2b1c1cbb71b1b72c,0xea612dfbbdbbbbb,0xab0f55cbcbacac2b,0xd88a8c8caa953df,0xba77ca72b2b70e57,0x441b551b6c48b6c2,0xc1c451b1b51b881b,0x4a4712df02d002b1,0xc6c44763df8b46ca,0x81b881b4421b1b26,0xa4002b1c1c481b1b,0x3df242cb2928b0e2,0x63df23b2963df286,0xe9220202b63df2a,0xf3b0e927b92c6f3b,0x29b88242a0e2812d,0x229b29b25c24c29b,0xb91e2912df20b1c7,0x3b0e2c63df7c0e23,0xa12df7b863df2002,0xdf5bb63df2b4b0c8,0x12dfa33dfbc5cb12,0x63df7c0e20b21c2c,0xf30f53f3b93b0e2c,0xc71c7c2e12dfd12d,0xc48b6ca53df257c7,0x40e842c441b551b6,0x52f451b1b52c2c,0xf441c7c4022df02d,0xf52f8b6c8b6c122d,0x2222df52fd63df52,0xc7c563df403df525,0xb5c2c882c41c1c27,0x7b925d5d1e45c1b1,0x2a0e2622df3b0e92,0x5c24c29b29b882eb,0xc5c6c20b229b29b2,0x3b2e2722df3b0e97,0xe25526c48b6c7c2,0xc1c401b1b42c882c,0x22df02d0042d52f1,0x5b0df5b0df404228,0xf3b0e927b92e63df,0x2cbc2eb2a0e2922d,0x9b25c5ceb25c23b2,0x25f2e7b1e81ea29b,0x9b21e8aa2aa21e4c,0xc1ea1e84c24c29b2,0x1e4c5e81e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w147,w4,w6,w5,w336,w27,w114,w146],[w147,w4,w337,w6,w5,w27,w114,w146],[w4,w337,w6,w5,w27,w114,w146],[w147,w4,w303,w6,w5,w27,w114],[w4,w126,w6,w5,w256,w114,w146],[w4,w338,w6,w5,w27,w114,w146],[w264,w4,w6,w5,w27,w114,w146],[w4,w339,w126,w5,w27,w114,w146],[w4,w126,w6,w5,w27,w225,w146],[w4,w126,w6,w5,w255,w114,w146],[w4,w6,w340,w5,w27,w114,w146],[w4,w341,w6,w5,w27,w114,w146],[w4,w342,w126,w5,w27,w114,w146],[w412,w6,w411,w5,w27,w114,w146],[w6,w411,w5,w27,w114,w146],[w4,w468,w6,w5,w27,w114,w146],[w410,w4,w412,w6,w5,w27,w114,w146],[w410,w4,w6,w5,w27,w114,w146],[w4,w412,w6,w297,w27,w114,w146],[w154,w4,w412,w6,w27,w114,w146],[w4,w6,w5,w469,w114,w146],[w470,w4,w6,w5,w27,w114,w146],[w118,w4,w342,w5,w27,w114,w146],[w303,w6,w386,w5,w27,w114,w146],[w4,w370,w6,w5,w256,w114,w146],[w4,w6,w343,w5,w27,w114,w146],[w4,w209,w6,w5,w256,w114,w146],[w4,w6,w127,w5,w256,w114,w146],[w4,w6,w5,w345,w256,w114,w146],[w4,w471,w6,w5,w27,w114,w146],[w346,w4,w6,w5,w27,w114,w146],[w4,w472,w6,w5,w27,w114,w146],[w4,w417,w303,w5,w27,w114,w146],[w4,w348,w6,w5,w27,w114,w146],[w473,w4,w6,w5,w27,w114,w146],[w4,w349,w6,w127,w27,w114,w146],[w119,w4,w349,w6,w27,w114,w146],[w4,w348,w155,w6,w5,w27,w114,w146],[w350,w4,w155,w6,w5,w27,w114,w146],[w351,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w352,w27,w114,w146],[w474,w4,w6,w5,w27,w114,w146],[w156,w4,w417,w5,w27,w114,w146],[w354,w4,w6,w5,w27,w114,w146],[w475,w4,w6,w5,w27,w114,w146],[w6,w276,w127,w5,w27,w114,w146],[w4,w6,w127,w5,w244,w114,w146],[w160,w4,w6,w127,w5,w27,w114,w146],[w4,w161,w5,w323,w27,w114,w146],[w4,w161,w6,w5,w27,w124,w114,w146],[w141,w4,w161,w6,w5,w27,w114,w146],[w4,w6,w127,w5,w220,w27,w114,w146],[w221,w302,w4,w5,w27,w114,w146],[w221,w4,w6,w5,w220,w27,w114,w146],[w4,w6,w5,w220,w27,w114,w146],[w4,w6,w355,w127,w5,w27,w114,w146],[w141,w302,w4,w6,w5,w27,w114,w146],[w4,w6,w127,w5,w356,w114,w146],[w141,w4,w6,w195,w5,w27,w114],[w196,w4,w6,w5,w27,w114,w146],[w4,w6,w195,w5,w356,w114,w146],[w4,w6,w5,w356,w114,w146],[w141,w4,w6,w357,w5,w27,w114,w146],[w141,w4,w358,w6,w5,w27,w114,w146],[w4,w358,w6,w5,w27,w114,w146],[w141,w4,w6,w297,w5,w27,w114],[w4,w6,w127,w5,w255,w114,w146],[w417,w6,w418,w5,w27,w114,w146],[w6,w418,w5,w27,w114,w146],[w423,w4,w417,w6,w5,w27,w114,w146],[w423,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w476,w114,w146],[w6,w386,w297,w5,w27,w114,w146],[w4,w370,w6,w5,w255,w114,w146],[w4,w6,w5,w359,w27,w114,w146],[w4,w6,w195,w5,w255,w114,w146],[w4,w6,w5,w361,w255,w114,w146],[w4,w477,w6,w5,w27,w114,w146],[w478,w4,w6,w5,w27,w114,w146],[w4,w341,w6,w158,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 1923 [0x470b30fa22df477c,0x46c8b6cb22df7c,0x4421c1c2c22df02d,0xc1c201b1b42c882c,0x21c6c1c0b53f4bd1,0x3b0e94c4c21c1c0b,0x7c27c23b4e2d22df,0x2e22df3b0e927b92,0xc29b3c3c2eb2a0e,0x9b29b29b25c3c3c2,0xdf3b0e926c8b6c22,0xe822c42c2c0e2f22,0x6c5c1c1c29b22c20,0xc2c41b551b6c8b8b,0x7c51b1b52c882c22,0xdf7c9c7c7c5c1c1c,0xb0e92cb5c0e9b032,0xe25570e1b7132df3,0x20c228827721b1b0,0x778c8cacaccbcb5c,0xb5c5c575755d889b,0x9b59b9bb53df00f9,0xceb7b9c7b5c9b5bb,0x4b49b0232dffb0e9,0xc3ceb0e9b889b44b,0x3e9bc53df09b5c3,0x7c7c8b6c8b6c2e9b,0x51b51b332df7c00f,0x2c882c41c1c27c7c,0x6c41c1c52f51b1b5,0x2432df3b0e926c8b,0x3b22c882c41c1c0e,0xf3b0e92cbbd1c1c2,0xb1b25570e1b7532d,0x3e331f23b22a7721,0xf40404cc49c4336c,0xc001e3f63df4690d,0xd06fe3073df40449,0xb08b80f2d8b2d8b2,0x4cb48b2d8b2d60f8,0xcccb4cb40404cb,0xf070f9ccc9ccc9c,0xc46c173df48b6c07,0x842c4421b1b20046,0x5c401b1b22c2c40e,0xb0dff63df5c51c0e,0x75576c8b8b6c0e47,0x1bbd2c882c51c1c5,0x4ac1e4bdbd44bd1b,0xc43c3c50e1c57700,0x400e49b9b45541c1,0x9b555c5cacac0e5c,0xf073df4440f40f9b,0x3c3c7740f40f7b0d,0x81ea9b0c0c9b1c1c,0xcaa1e4c25f2e7b1e,0xc9b0c9b3e8a0ca0,0x4c1ea1e80c4c0c4c,0x6c1e4c25f4c7e81e,0xc1c571b1b76c8b8b,0xc21b1b3b2c882c51,0xbbcbcb3b3b41c1c5,0x550e3b5c22aa77bb,0x42cb2928b0e21b1b,0xdfa0f22273dfad22,0xf2eb2ac23b202373,0x90df1d3b922ad2a0,0x927b27b273df2926,0x23b24b2b2eb0e23b,0x222b22b2eb22b23b,0xdf008b6c8b6c2b2b,0x3b05252632df0473,0x42c882c41b1b25c0,0x925c5c4401c1c5c4,0xe2732df3b0e927b,0x25c23b28cbc2eb2a,0xbdb7b5c5c22bc2eb,0xc2932df0d0edbeb7,0xb1eae53dfa3b0c20,0x2b3c3ceb0ea88aa3,0xdf4d4e7b0ea3b1ea,0xb9b883c23c2aaa32,0xc3c3c4c0e83b3ea9,0x48b6c0e4c883b884,0x1b20046c46c573df,0x1b1b22c882c4421b,0x6c5c5c045c1b1b40,0x22c1b771b226c28b,0xf271b1b72c2c20e8,0xb2b32dfbb9bbbb62,0x6c26c673df28b6cb,0xe822c41b1b0e2002,0xe2b201b1b22c2c20,0x570e1c73b92cb220,0xaa27721c1c23c3c5,0x6c8b6c0e2b23b0e2,0x1c1c2d32df02d004,0x1c1c2042c882c442,0xb575576c8b8b6cbd,0x1cbd442c882c51b1,0xf02d004ac440e01c,0xb1b450e1b577e32d,0xac041f40449b5541,0x70e02b449b9b5500,0x7c92f7f32df1b1b7,0xc7042dfb0f30f544,0x441b551b6c48b6c7,0xb1b451b1b52c882c,0xc4142df02d0052f1,0xfbbbb8b6c8b6c047,0x1c2bbbb242dfbbb0,0x72c882c51b51b1c2,0xb6c21c1c62f71b1b,0x1b1b571c1c76c8b8,0xc2b41b1b02c882c5,0x772b2bcbcb0021c1,0xf773df2230f30faa,0x3c3c5530f30fbb0d,0x71b226c28b6c1c1c,0x271b1b71b881b1b7,0x2dfbb9bbbb5c1c1c,0x3df8b26c9b29b254,0x41b1b0e26c6c2287,0xc1c281b1b81b881b,0x3b442ac29b2005c1,0xe4c8f0cb00498b4,0xdf404a73df4973df,0x2d0e404c73df4b73,0x9b2642df02d0047b,0x44c4a4a880e4a442,0x42df40b1c544a42b,0xd73dfbb0e4001e47,0x7b973df40bb400e4,0x73df5c0c4b8842df,0x33dfbc2b942df5bc,0x1cbb4f53dfa42dfb,0x4d73df4bb47bbbb5,0x6cc42df221c0e00e,0x73df62f62f8b6c8b,0xdf303dfd42df62fe,0xb5454221c21c2663,0xb1b1b2b2c882cbbb,0xb1c2152df0d0d222,0x4252df40f53f0e40,0x4352df02d0047b2d,0x4a4a880e4a44eb9b,0x2b6c40b44a42b44c,0x4bb4452df02d00bb,0x4550e26c28b6c02e,0x1c23b1b1b22c882c,0x52df3b0e92962f1c,0xb0dfcb0df23b2425,0x2d0047b2d4f73dfc,0x4eb44eb9b4652df0,0xe9b0e2b4042cbc0e,0xc35f2e7b1e84aa41,0xe9b1e840ea9b41e4,0x44c4a4a41e81e4c1,0x2df25bb1e4c5e84c,0x852dfbb250b40f75,0x52df3b0e926c8b6c,0x22c882c41c1c0e29,0x3f2bd1c1c23b1b1b,0x1c1c0b41c6c1c0b5,0x4a52df02d004c4c4,0x47b2d4bb404e4bb,0x44eb9b4b52df02d0,0xc3c44b4a3c3c0e4a,0xe16c1e144a4a42b3,0x2ad2020210f2db21,0xdf2022db1e1083df,0x2ac2ac25e100773,0x98b91e1ac2ac23b2,0xb960f8b08b80f98b,0xfdb0010f9e18b98,0x70f070fdb10fdb1,0x2eb0df083df2b71c,0x71c1c76c8b8b6c0e,0x1b1bbd2c882c5775,0xba1e9b22bdbd22bd,0x4c35f2e7b1e8a4b4,0x9b1e8aa4b4b9ba1e,0xc4ba4ba3e81e4c1e,0xc35f4c7e84b4c4b4,0x498b4eb442ac21e4,0xad44183dfad1e400,0x4ad4cb40404283df,0x83df42d4adad44ad,0xb0e4eb40047b47b1,0x2b4eb42b404040c2,0xb6c8b6c2b2b442b4,0x52df3b383df3b3b8,0xb5454221b21b200c,0xc1c2b222c882c2b3,0xd0047b2d42b2bbb1,0xeb44eb9b4d52df02,0x4bc42b4048cbc0e4,0xf52df4d4e7b2b2b4,0xa883c43c43e9ba9b,0x884c3c3c4c0e80a,0x483df28b6c0e4c88,0x41b1b0e20026c26c,0xb1b201b1b22c882c,0xc8b8b6c2b2b022b1,0xc882c577571b1b76,0x223b3b01c1cbd222,0x2bbbbf5162df]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w363,w4,w6,w5,w27,w114,w146],[w364,w4,w6,w158,w5,w27,w114,w146],[w210,w4,w6,w5,w27,w152,w114,w146],[w4,w209,w6,w5,w335,w152,w114,w146],[w4,w6,w5,w335,w152,w114,w146],[w147,w4,w209,w6,w5,w27,w152,w114],[w257,w4,w209,w6,w5,w27,w114,w146],[w4,w6,w365,w5,w27,w114,w146],[w4,w366,w6,w5,w27,w152,w114,w146],[w258,w4,w6,w195,w5,w27,w114,w146],[w257,w258,w4,w6,w5,w27,w114,w146],[w196,w4,w6,w5,w27,w152,w114,w146],[w4,w6,w195,w5,w356,w152,w114,w146],[w4,w6,w5,w356,w152,w114,w146],[w141,w4,w6,w195,w5,w27,w152,w114],[w4,w367,w6,w5,w27,w114,w146],[w4,w368,w6,w5,w27,w152,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 712) (nx := stop_x_6) (decHints stop_P 257 [0xc1b771b226c28b6c,0x1b1b271b1b72c882,0x2262dfbb9bbbb62f,0x2df00f40f72bb2bb,0x4462df5c475bb536,0x5c9b3c562df583df,0xcbc3d7bbc7b2bc5d,0xb22b2b662dfbc3db,0x84c84caebaeb9b29,0xf21b3b1e4c3b3e4c,0x720b5cbc5d0b762d,0x3df7862df25c255c,0x6ceb2d263df4ba58,0x2df0b2d0b0b46c8b,0x2c221e0b22525296,0x1c1c40b1b1b42c88,0xbd472a62dfbc0b0b,0xdf42b252b5683df4,0x9b363df783df5b62,0xdf7883df557bd50c,0x2df2b257463df683,0xa3cd62df783df2c6,0xc3d7bbc7b4bc0d2b,0x2b5ce62dfbc3dbcb,0xc84ca4a49beb9beb,0xf41b01e4c03e4c84,0xc40b2bbc0d0bf62d,0xf0b90b0b9926c8b6,0x2c882c4550e2072d,0x420b1c1c20b1b1b2,0xbd252172dfbc2e0b,0x883df2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 577 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w186,w142,w6,w5,w27,w114,w146],[w142,w6,w292,w5,w27,w114,w146],[w144,w142,w6,w5,w27,w114,w146],[w142,w430,w6,w5,w27,w114,w146],[w202,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w296,w27,w114,w146],[w149,w142,w6,w5,w27,w114,w146],[w142,w435,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w305,w114,w146],[w307,w142,w6,w5,w27,w114,w146],[w308,w142,w6,w5,w27,w114,w146],[w142,w213,w6,w5,w27,w114,w146],[w142,w19,w6,w5,w27,w114,w146],[w142,w6,w5,w9,w27,w114,w146],[w24,w142,w6,w5,w27,w114,w146],[w10,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w102,w114,w146],[w125,w142,w6,w5,w27,w114,w146],[w142,w126,w6,w5,w27,w146],[w142,w303,w6,w5,w27,w114,w146],[w156,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w112,w114,w146],[w113,w142,w6,w5,w27,w114,w146],[w142,w6,w127,w5,w27,w146],[w142,w6,w297,w5,w27,w114,w146],[w154,w142,w6,w5,w27,w114,w146],[w142,w6,w5,w27,w152,w146],[w19,w6,w42,w5,w27,w114,w146],[w6,w42,w5,w27,w114,w146],[w4,w19,w6,w5,w27,w116,w114,w146],[w4,w19,w6,w5,w116,w114,w146],[w4,w6,w5,w27,w116,w114,w146],[w4,w6,w5,w116,w114,w146],[w440,w4,w19,w6,w5,w27,w114,w146],[w440,w4,w6,w5,w27,w114,w146],[w43,w4,w19,w6,w5,w114,w146],[w4,w161,w19,w6,w5,w27,w114,w146],[w4,w161,w6,w5,w27,w114,w146],[w117,w4,w19,w6,w5,w27,w114,w146],[w117,w4,w6,w5,w27,w114,w146],[w4,w370,w19,w6,w5,w27,w114,w146],[w4,w370,w6,w5,w27,w114,w146],[w163,w4,w19,w6,w5,w27,w114,w146],[w163,w4,w6,w5,w27,w114,w146],[w4,w19,w9,w27,w114,w146],[w4,w19,w5,w27,w102,w114,w146],[w125,w4,w19,w6,w5,w27,w114,w146],[w125,w4,w19,w5,w27,w114,w146],[w4,w19,w126,w6,w5,w27,w114,w146],[w4,w19,w126,w5,w27,w114,w146],[w118,w4,w19,w5,w27,w114,w146],[w4,w19,w303,w6,w5,w27,w114,w146],[w4,w19,w303,w5,w27,w114,w146],[w156,w4,w19,w5,w27,w114,w146],[w4,w19,w6,w27,w112,w114,w146],[w113,w4,w19,w6,w5,w27,w114,w146],[w113,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w127,w5,w27,w114,w146],[w4,w19,w6,w127,w27,w114,w146],[w119,w4,w19,w6,w27,w114,w146],[w4,w19,w6,w297,w5,w27,w114,w146],[w4,w19,w6,w297,w27,w114,w146],[w154,w4,w19,w6,w27,w114,w146],[w134,w4,w19,w6,w5,w27,w114,w146],[w4,w19,w6,w5,w27,w152,w114,w146],[w320,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w164,w27,w114,w146],[w4,w6,w5,w321,w27,w114,w146],[w4,w6,w5,w9,w27,w152,w114,w146],[w4,w6,w5,w27,w441,w114,w146],[w4,w6,w5,w121,w27,w114,w146],[w4,w6,w5,w310,w27,w114,w146],[w24,w4,w126,w6,w5,w27,w114,w146],[w24,w4,w303,w6,w5,w27,w114,w146],[w113,w24,w4,w6,w27,w114,w146],[w24,w4,w6,w127,w27,w114,w146],[w24,w4,w6,w297,w27,w114,w146],[w24,w4,w6,w5,w27,w152,w114,w146],[w4,w6,w5,w27,w442,w114,w146],[w4,w6,w122,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 577) (nx := stop_x_7) (decHints stop_P 6929 [0x8b1cb45f8b0e60e3,0x63f34fab8b55fcb1,0x44ffc73f8be6f65f,0x6b5b83f8b1e3abab,0x60e36385f75f6b8b,0xe368b68b68b68b6,0xf3cb3f6f3b68b68b,0xf6372f3b33b33b95,0xbcbfc33b33b3b30d,0xbb30df66a5ffbcbf,0xcfc66fccb5bcbfbc,0x5b623f5b07f5b5bf,0x1e6363e363b30df6,0x6ae31e60e32e693f,0x7f64f3e35b3e354f,0xe3ab0e3b5f133131,0x31b36c6c33ab3fc0,0xb36b35b36c31b1b3,0x674f6cc9c9ccc336,0xccc9ccc1e61e5b1e,0x13e372f331e65b69,0xe3c5f3ab3a3f313,0x36b0e372f72f33ab,0x5f68b362e309f36b,0xe368b68b6b3f8bd,0xc00fe384f368b68b,0x694f140dfcb9ccbc,0xb5bcbe5fcb140df6,0xb9ccc9ccc9c66ccc,0xe3140df65b6a4f5,0x3e60e35e6360e366,0xab619f61610e672f,0xb36c6c33ab0e6fc6,0x66b0e66c61b1b661,0x3b33b33b33b5b66b,0x636632e0df629f63,0xf61efc5b33b35b3b,0x5b1e61e5b1e63e0d,0x45f8b0e11e65b61e,0xe64e0dfac38b3ac,0xe0df39f5e0dfab8b,0x59ffc49f8b8e0df7,0x6b5b37f8b1e1abab,0x8bde0dfce0df6b8b,0x8b68b660e16168b6,0x110cf068b68b0e16,0xfbacfbacfc0fe0df,0xacfbac450df6647f,0xdf61f2f01010ac5b,0xfcfc66fc10101450,0x65b62cf5b1cf5b5b,0xe1616d5f1e6450df,0xf2e11e60e11e6163,0x4cf132e13cf13f0d,0xb1e6f5f6fcdbdbfc,0x15b3e1b4f66e11e5,0x6c11ab1fc0e1ab2e,0xb16c11b1b111b16c,0xdb5b1e6116b16b15,0x50df111e65b6db5b,0xab1e169f0e130e14,0x2ff2f11ab0e15cf1,0x68b6cf16b16b0e1f,0x8b162e16b3f8b93f,0x6f168b68b0e168b6,0x50dfacdbacfc1e10,0x7cfac850df6679f8,0xcdb66fcbe1ac5bac,0xb6ef0df5bdb5bdbf,0xe13e60e1850df65,0xf63634e60e11e616,0xc6ab6450df66ff0d,0x61b16c6c11ab0e6f,0x6b66b0e66c61b1b6,0x657f61efc01105b6,0xf68cf610101e5b1e,0x65b1015b0616619c,0x1eab9e65b61e5b1e,0xcdbdbacf1e65eab6,0xf60eab401dfabab9,0x601df630e636501d,0xfabab9cecec5b1e6,0x16801df60eab701d,0xcec5b1e689f610e6,0xeab62eab6ababdbe,0xb1bab1bab6cab5b2,0xb0e66b66b65b66ca,0x3ac73f8b0eab1e65,0xb1cb49f8bfcac38b,0xf8b2eab6abfccb18,0x8bfc3d6b8b6bec50,0xb60eab68b68b68b6,0xcbcb67f68b68b3ea,0xcfc6616ffc1eabac,0xffc1eabacecec8da,0xcbececdccbfc6626,0x650fbc0eab5b3eab,0xac83f8b0e6bfc6ec,0x1cb37f8b5bac38b3,0xb5b5bab8b5bcb18b,0xb6b62e6babec50f8,0x6ec8b68b68b68b68,0xbcb99f66e6bec68b,0xdf5bec50facecacc,0xbec1e6bac5b66e01,0xb66f01df5bec50fc,0xe6bbc66ec1e6bcb5,0x6b61e6b1e6ec6e6a,0xe6011df63630e62e,0xffc66ab6a9f61610,0xc6c6b6babab1e677,0xc6b1b1b6b6b1b6b6,0xfb9fccfbcf6b66b6,0xc9f6ecfcfcec611d,0x6ecfcfcec1e6b1e6,0xe6b1e61e6b1e6d9f,0x5f02e6b911df6b62,0xfc11dfb11df6dcf4,0xb6036ffcfe11dfec,0x10cf03b84f33f6f3,0x1f67facfc1f006f1,0xbcfc0fc0f99f0e1c,0xdf121dfab00e30e1,0xf46f0e9f321df221,0xf9d87f0ababf9fc1,0x9d01b1b9d01b00a,0xdfa7f6b06bc0f97f,0x33b331156f131b21,0x9dc7f3b366f3bb7f,0x376f3b9d39d03d7f,0xaf01af10231df33b,0x19d01e7f9dc4f012,0x1f831df101f7f09d,0x3fc1fc0fc1f9d00c,0x39d0c0f0931df9d3,0xcb62e1a31df2e11e,0xfcbdccb0e1cccbdb,0xbe3132e156f131cc,0x1b31df0e1ab00fe1,0x11b1c31df43f11ab,0x6b1d31df0e11b1b1,0xbccdbbbbbcc116b1,0xbdcbbd4f43fdbccd,0xf31df0e160e143fb,0xe108f1ab1e19d11,0x1f111b11b1b1e1ab,0x1df16b16b0e13af7,0xe1fe0df13b33cb24,0xccb0e110fcbdbcb1,0x3b33b132e1b9fcbd,0x33b371fbb34af3b3,0xf71f0e118f1e133b,0x10f1e1641df3e128,0xdb10fdb10fdbbbbb,0x371fbbdcbb38f71f,0x330e1841df0e360e,0xe3ab0e348f3ab39d,0x5af81f331b31b1b1,0x95f358f36b36b0e3,0x1ccac9cac01101e3,0x133611dfac8dac0e,0x81f0e3c3f1e3130e,0x1e3e41df3e3d41df,0x10181f0186f01010,0x9ccc9ccc9c00cc10,0x1e381f08d0e4f81f,0x1dfababfcacdbac,0xeab62e36af30eab4,0x1e3b7f3fcececac0,0xabab7e32eab31eab,0xe313f4f30eab96f,0xbd70df8c8cd3f0d1,0xab3ababdbececdcd,0xd70df330eab50f3e,0xf0e31b1b331b37af,0xc50fbc336b36b350,0x6cc73f7b50f8cec8,0x6f7b0eab8afcc67b,0xb3ab68fcc17b1cc4,0x3b1b8c1b8ccbf7ba,0x6b7b6bec50f7bcbf,0xbdbfb3b333b50fcc,0xfcecec50f4eabfcd,0xeabc3f33b366f3b,0xcbf8c3a6f3b0eab3,0x78f0d1eab3ec33b3,0xbececfbdbcbf8c8c,0x8cec8c50fbc5eabd,0xf6c336c72f72f50f,0xf2e0df29f354f372,0xdf02f57f79ff5f47,0x6de01df02f16f601,0xf0af88f0e1bc9f6d,0x2fe51dfbafaaf9a,0x1df02f061dff51df,0x361df6d6d261df16,0xdf34af3d7fc7fb6f,0xd305f3a6f302fd41,0xf761df661df02f36,0x961df6d6d861df02,0x3f3bf70df6d6d02f,0x3b63ba61df8d65b8,0xb7cf5bfb5b3b35b3,0xf3b7e6bec8d5bec5,0xcb61dffb13b1fb97,0x1df50fc61df8dabe,0xabab50fec50f3bd6,0xb261dfd2fe61df3b,0x2f3b1b1bd2f0b1b0,0xf33b376f3b6b36bd,0x3bec33b3ecece41d,0xc33e6b3d2f0b305f,0xbf61dffbecfb8de,0xb0bec1e6bfbd2f0b,0xe33e6b50f2e6bbc0,0xe30e6b071df0e360,0xf3ab3171df31310,0x1b31b1b1e3ab0e35,0x36b36b271df91f33,0x9cec5bac5bac5b2e,0xe3231df34e6becac,0xcec2e6b36b7e3ec2,0xf0b0bcaf91fec9c9,0xc0b0bec1e6b91f91,0x1e1fccb9ccb7e6bb,0xdf10eab701dfabab,0xceccb0eab62e1471,0x6fabab1e11af1fce,0xf5d32e1daf10eab9,0xd9c980df8c8c661d,0x2eab11eab9cecec8,0xb50f3eab1abab7e1,0x1671df980df110ea,0xb150f0e11b1b111b,0xcec8c50fbc116b16,0xf67b6fc49f7b50f8,0xb39c46f7b771df10,0x7bab11eab15f9c37,0xbdbf01b8c1b8cdbf,0xf3d6b7b6bec50f7,0xeab0110fc9c9cfb5,0x112af0fcecec50f4,0xc761dffb1eab018f,0x9cececfb9cdbf8c8,0x1971df00eab10eab,0xc5eab1ec101dbf8c,0xa5f50f8cec8c50fb,0x2ff2f3e0df94f74f,0xf1b4f1f2f6c116cf,0x1f26f89fb1f9cf8c,0xeafd9f7d7df01dfb,0x71df1bf0bffaf0af,0xf86f28f11e7fc4fe,0xf61dfb1f78fd3fb1,0xdfb1f0e1bcaf7d7d,0x8f181dfb1f98ff71,0xf481df381df7d7da,0x17d1b8f1971df1b1,0xf5bfb9bfb1f7db1f,0x1dfdc65b37f05be5,0x5bec5b015b106068,0xb3fb97f04e6becdc,0xdf11f7f030781dff,0xdffbecfbdcec0641,0x4e6bfbe2f0b0b861,0xc8f50fc6fdcabec,0x1df0abab50fec50f,0x2f0b1b0ba8fe2fa8,0xec6b16be2f01b1be,0x2f0b1b8f0ec101ec,0xbbc0b0bec13e6b1e,0xe160e13e6b50f2e6,0x1df0e130e1b81df0,0xe150f1ab10e6bc8,0x1f111b11b1b1e1ab,0xb5bcb6b16bd81dfd,0xeccbdbec5b2e15bc,0xbec1e1831df14e6b,0xb0b961dfd1fecdbd,0xe1ec11e6bd1fd1f0,0xbc0b0bec2e6b16b7,0xcf5ba4f5b23f7e6b,0xf5bec5bef0df5b2,0xb6c6b6b6c6b6bec5,0xd4f931df911df2e6,0xec50f50fece4f38f,0xdf0b0b261dfe81df,0xfec1e6b091dff81,0xba8f191dfec50f5,0xec1e6bd8f291df0b,0xe1b50f2e6bbc0b0b,0x91dfed20e36c3e10,0x791df691df591df4,0xa91dfed3bfed2bf2,0x1df070f270f04bf2,0xf1d21d1dd91df2c9,0xe1a1f32f91dfe91d,0xdf3233110a1df131,0x3a1df232a1df21a1,0x235a1df24a1df323,0xf9331a1f146a1df3,0xf008a1df9ed97a1d,0xaa1df91d9fcf9a1d,0xf41ca1df4ba1df14,0x1df4ea1df141da1d,0xdf00ed0b1df141fa,0xdf2b1dfed1ded1b1,0xa1f113a1f01d03b1,0xb1df34b1df3ed311,0xa1f31d3e3f370f35,0xd8b1df7b1dfed311,0xf70fab1df9b1dfe,0x1dcb1df36fbb1df7,0x1eb1df1eddb1df1d,0x10c1df170f1fb1df,0x1c1df70f70fed11d,0x3c1df2c1dfed1ded,0x91dfdb7b70f1d70f,0x9bdb7bdb7b691df4,0xbdb1a1dbaa9dbadb,0xb20c0c4b4b121dfd,0xbe0f4be0f882e0f4,0xdf4d4d4c1df2c4b4,0xa4b0c2b4c4c2b5c1,0xa579baa20ea20c4b,0xb2b9b6c1df574b75,0x57a75a9ba49baa49,0xf22a2ba7c1df750c,0x8c1dfa2ba2ba0ae0,0xd0f97b2a2ba2ba0a,0xd0f7b9791df591df,0x29bd0f9b2d0f2d0f,0xaa9d0f4ad0fa4d0f,0x221dfd0f00d0f9db,0xf9b9b4aa2d0f92b9,0x61f0bc1df22c0ee0,0x2b5bf2cc1df061f2,0xafc1dfec1df4c24c,0xaa29b4a20d1dfa9b,0xf9b29b1d1df29ba2,0xf9b29b3d1df22d1d,0x1df4a9b49ba44d1d,0x7d1df46d1dfa4a5d,0xa0a9d1df8d1dfa4a,0xb02b0ad1dfa2ba2b,0x7b8a4b4ba9b0c0c9,0x7b86c0e86c87b2e8,0x4b4ba1e4c321df3e,0x82c8789b2e89b80c,0xc4c0c9b0c9b2c87,0x82c858a2e8a80c4c,0x4c4b4c4ba4ba2c85,0xe861f0e8e0f1e84b,0xbd1df0e84c0e84c0,0xc81c84c0e81b81b8,0xb9c9b9b7b1e4c881,0xd0f7b7b887bdbaa7,0xc4c7be9fd0f7b61f,0x9b889b9baad0f3d4,0x4c5c9b61f9bcd1df,0xa61fa6bfa88a9b4c,0x61f8ed1dfa4c4c2b,0x4c4cfd1df84c84c8,0x211220e1df92161f,0xd0fa20c424b222c2,0x2bf2922b22b20202,0xe2004a29b27b27b,0x20202e0f4b288224,0x29b22a22a422b24c,0xf7b886c8a4a44a9b,0x84b886c6c1e81e1d,0xb81b0e8d0f0e80c8,0x81c81c0e82e1df81,0xe844b4b420c0c24c,0x24b21e4c46f2e7b1,0xc20c20c20c21e84,0x84b44b44b44b41e8,0xe0f94bcc4b1e4c5e,0xbe0f0c2d0fd0fe0f,0xf44be0f4b4e0f24,0xe0fcd4be0f4b04be,0xbfebf9ab2e0fcd4b,0xf2abebfab9a91df3,0xb4ebf20cebf0c2eb,0xebf9ebf44bebf4,0x4b2a0f9cd9f9febf,0x8c03e1df20c0c44b,0xccd21f24e1df08c2,0x4b0c4b21f21f3c23,0xe1df20c44b25e1df,0xc21f27e1df0c20c6,0x44b8e1df421f0c20,0x4b44b21f49e1df4b,0x1df2910cd021f21f,0xf294bf2922121ae,0xb2287f0900492928,0x2ce1df42be1df221,0x2e0f4b22de1dfa2,0xf2240e2ee1df22b2,0xdf22f22bc1df4c1d,0x2fe1df0229d023e1,0x1f1df420f1df253f,0x3f1df20222f1df22,0xc25f1df40444f1df,0x97f1df6f1df80f96,0x4299280f26c80f6c,0x80f980f980f9492d,0xaf9d80f80f080f0,0x2f8f1df280f980f9,0x1df2c2c2f9f1df4b,0xf82cf1df8bf1dfaf,0xe1df02c2cdf1df22,0x1c21c53fe8f260ff,0x242eb2002dfff1df,0xb0f23b202b0f2b0f,0x40400f400f4b0f2,0x2f9d009d00f400f4,0xd09d102df22f53f2,0x1fcf60f0011009,0x707550755057701b,0x202df224baa4b57,0x60fc91df060f002b,0x1e060f3b60f060f0,0xcc1df5c1df1e03b,0xfe1df024e1df14f0,0xb302df0d6f09d020,0x3b502df00402df03,0x702df3b02602df02,0x4902df040802df,0xf60f0b02dfa02df,0x2df60f60f06c6c6,0x1b073b6c036f60fc,0x501b01b050701b3b,0x2c08d02df802c14f,0xdfe02df80ffe1df0,0x12df01cd6f1c0f02,0xf60f03b60f60f3b0,0xf9d60f003e60f060,0xb92f3b03bfb01e60,0xb9d00112df3b14f3,0xbbf092f3bd6f3b3,0xf009d00212df014f,0xf14f9d009dbbf0d6,0x12df9d312df14fd6,0x1512df2919d09d04,0x21d29d91df292212,0x422b221c22004929,0xf4b22612dfa225c,0xb2240e290f20202e,0x2020221fcd225bf2,0xf42712df1d221d2b,0x5c1d20222b22812d,0xd96c221f1d1d4044,0x1d6c9a12df912df1,0xb9492d429921d26c,0xb997f1d001d9cd92,0x25c5c42b2b2a0f92,0x2c12df8b12df2b2c,0xb0e8f22c2c21fcd8,0x12df1dd12df01b21,0x25c22b242eb290f7,0x2b42b45c22b23b20,0x2b00cd2b42b40404,0x2b01d21f2b2b1d0e,0xb1c2b2b190f90f10,0x1d7555c7551d5772,0x202df4baa4b577,0x1df90f90f22e12df,0xba7f6e90ff91dfe9,0x2bec1dfcd5c5c2b2,0xf21fcd21f2bfc1df,0x1d2302dfbdbd0f1d,0x2b5c1d2b22b712df,0x2df2b2b5c2bf12df,0x2222df1d2122df02,0x422df322df5c5c1d,0x622df1d4522df1d4,0x2b6c2e90f6c90f1d,0xb55c71d1c5c1c2b7,0x2b2ccd51d1c2b1c2,0x2df722df2ccd82b8,0xf822df1bbd1bbdf0,0x90f1d712df1d922d,0xf2b2b90f90f5c5c,0xdf2e90fcd2b2bcd9,0x90f90f2b2b90fb21,0xdf5c2b2b5c5c2b2b,0xb22df5c5cbd5ca22,0x22df1e2b5c1d2b2b,0x2bd22df2b2bbd2bc,0x2e2bcd2bcd2b1d2b,0x1bd1d2b2be22df1d,0xf7e12e50e10a1df1,0xfa4b5f22df51e156,0xf1df5e1df4ba0d1d,0x12df402df82f82f1,0x2df1e5f12df2b2b8,0x32df2e5132df5503,0xa4ba4ba4ba4b1e52,0xdf3382f2b2b332df,0x3b7f3e32e5ae31a1,0xf4b0ea2c4b0e51e,0xd2f1df54b52c2ce,0xa4b4b1e2b502df0d,0x75e5a4ba4b432dfa,0xb2baa4ba4b532dfa,0x4ba4ba4b5a5a4ba4,0x2e5632df5a2b4baa,0x82813311e2b1e52b,0x2522c22c7782c72c,0xc20c2550c420e72,0xb4b1df23ab0c20c2,0xe523b1e35533ab3a,0x28c22c2c20e822c0,0xe520e52b3c3c23b,0xc0c525252522e52,0x223a2db0c3aeba3b,0x70c4b22c2722c72c,0xc20ca20e50c0c727,0x32b0c20ca2732df0,0xa3a4b32db32a1df9,0xfdb33bdb34b3a3db,0xaa2c20e52b32b366,0xb23b23b22ce0f4b2,0xfa4ba4ba4b4b2b22,0xa4b2baa4ba4b832d,0xba4ba4ba4ba4ba4b,0x35b1df2333b2b3b2,0x7f3b3e355331311e,0x1b1b21b1b780f22c,0xcd1df9b220e52727,0x3b20e1b2203f0c22,0x52a22df20b2112df,0xb2a2ce1df420e722,0x20e5932df22b2554,0x2520e520e52520e5,0xa32dfeb3b3b9b9b5,0x1f932f1f33a1df93,0xf03f1ff0f3f1f23f,0xf0f1f3f1f3f1f3f1,0xf3d7f9df1ff1f3f1,0x1b21b1b722f1f3f1,0x1d1df6c1df20e572,0x21b9d026e1dff3f2,0x2df231f2602df01b,0xf07277b32dfeb202,0xf3fa2ad32df2c32d,0x2df231fe32df20e5,0x142df00f0042dff3,0xd0e09d000f242df0,0xdf00f000f342df09,0xf31ff3f9d009d442,0xe535509d09d31ff3,0xe5a4e570e5542df2,0xdf33642df2e5f1f2,0xe51e39d00fe34a1,0x1df0c9b2d1df9b0c,0xdf05c001b01b007e,0xe09d00c1e9b0c122,0xfbbf05c742df09d0,0x9b0c9b0c9b0c842d,0x3f236b05c09d9b0c,0xe3553313136b36be,0xc1c21c1c71d223b1,0x25c4c23c0e527271,0xe1c223b20b23c3c2,0xe72252b22df5c20,0x4b22942dfa225c42,0x20e522e53b202e0f,0xb9b0e520e5252525,0xf939b9b5ceb3b3b9,0x1d231d9321d35a1d,0xcd32b31deb31d2b3,0xf32b376f1d33b1d3,0xe5721c21c1c722a0,0x1fcd23d1df2b3c20,0x1d2b23b23b23c3c2,0xceb2222df1d1c21c,0x42df2b25ceb72775,0xf221f5ca2b42dfaa,0xe5c42df3b23be32d,0xfeb2b5ceb5c2beb0,0xbe42df2b3b3bd42d,0xb3bcd1d2beb2b1de,0x1d21f2b2b1d0e2b3,0xe52b2e53553b2b3b,0x55f42df5e5a4e570,0xdf00fe36a1df331d,0xf9b3c0c0e51e3231,0xf3c3c21f0c9b4d1d,0xd702df30f30f3f1d,0xe9b0c1d1c2b1c2b1,0xf2b152df052df0c1,0xe2b1d2b252df2b30,0xc9b0c9b0c9b0c1d0,0xdf1130f2b2b1d9b0,0x11af3e12e7ae1ba1,0xf4ba9ba2c4b0e71e,0xd4f1df70c72c2ce0,0x5c2b2b5c802df5d5,0xba0c432dfa9b0c4b,0xdf9b50e7575779b4,0xc5c9b9b0c9b0c142,0x4ba4b79b79b0c9b0,0x52df7a5c4b9ba4ba,0xc2b2b5c1e75c2e73,0xc5582c52c8281e15,0xe744b240e5422c22,0x1ab4b44b44b44b40,0x771e1ab1abeb1df4,0x2c40e842c7477011,0xe72b3c3c4048c42c,0xe749beb9b04b4b43,0xb49c4b1747474742,0xb42c4542c52c4419,0xb40e74b4b54554b4,0x4b9b4452df4b44b9,0x9c1ca1df2d15c4b4,0x4b1a19c9b19b0c14,0x5c12b12af9c109c1,0xce0f4b49ba2c40e7,0xa0c4b5c42b404042,0x9b0c242df9b4ba0c,0x9b0c9b0c5c9b9b0c,0xb05ca4ba4ba4ba4b,0x1778e1fb1df41102,0x1b580f4277c4f01e,0xfa44745451b1b21b,0x40e1b4413f4b446b,0x2c22df40b4212df0,0xa43e75be1df42545,0xb4a474052dfeb00a,0x7474552df42b4774,0x1df2d174740e740e,0xb112ff0f1412f1da,0x112f4112f2d112f3,0x112f012f112f112f,0x112f1e7f9d12f12f,0x1b41b1b5440e712f,0x4f45d1df7c1df454,0x1b41b9d048e1df0,0x4322df441f4902df,0x752df3b5652df5eb,0xdf3b532dfb0f3b54,0x9d3b009d3bb0f832,0xfb0f3bb0fd42df3b,0xf9b49b852df4152d,0xf441f952df40e704,0xf9d009db52dfa52d,0x9d09d41f04f41f04,0x50e7c52df2e71770,0x712f2e79b0e75577,0xe1ea1df11d52df2e,0xdfa4b0e71e19d00f,0x1b009e1df4ba6d1,0xea4b422df02b001b,0xf3b9d3b009d3b4b1,0x252df92f3b2be42d,0xb09da4ba4ba4ba4b,0x6b16b0c1df416b02,0xc51d4277011775e1,0x43c745451c1c21c1,0x4040b43c3c442b4c,0x452d22df2b40e1c4,0xeb00aa43e752b425,0x4b44e52dfa44742b,0x4747474770404e0f,0xa1df2d1aa0e740e7,0x11deb11d5c141d1f,0xd1cd12b11d411d2d,0x7a0f12b1f7f1d101,0xc4541c41c1c5440e,0x3c21fcd47d1df2b3,0x1c41c1d2b404043c,0xeb52b5eb4522df1d,0x5c2beb2b2beb542b,0x742df5c00342dfeb,0xf2b41d5ceb2b1deb,0x2b9b4062df9bf52d,0x62df040952df421f,0x2b1d0e2b00cd0e71,0xe717702b01d21f2b,0x9b0e7557750e75c2,0xdf111d77262df5e7,0x1e1831df00fe10b1,0x4ba8d1dfa3c4b0e7,0xf40f5f1df3c3c21f,0xc2b1c2b1da02df40,0xfa32df4b1ea4b1d1,0x842df5c40f5c442d,0xba4b1d5c2b2b1d5c,0xf2b2b1da4ba4ba4,0x362df8c8281adb14,0x5a5a2a8c28c8a88c,0xb4baa477a79b4a25,0x1b1dfdbab2ba2ba4,0xb9bdbabdbab1c1df,0xc0c4b4b9ddbdbad,0xb9d2c2ce0f0e8a2c,0xb0c2b3c3c2b9d1b1,0x9b2b9b9daa0c4ba4,0xba04ba4ba2ba9daa,0xb3c1df3b1df1d6b2,0xd1d11d12e1d6b1d6,0x2b2b931df9d1d9d9,0x1df4cad1df3c5c5c,0x62df23c3c21f4cfd,0xb20b0b562dfe8f4,0x2df662df202df0b,0x9db02df0e1b9d9df,0x2df0e1c1d1d412df,0x2df2b5ce22df1d62,0x762df22b2b5c2b33,0x9d5862df525e32df,0x962df45c5c1d1d9d,0x9d7a62df747952df,0xcdcda4ba4b1d1d9d,0x2b2b0e02b2b21f1d,0xe52c56c0e8186c80,0xe80e52c2e72c72c2,0xc81c0e84b81b81b0,0x2e11e81e71e54b81,0x32df7551e1b31df,0x51e4c5e8be701fe5,0xae16c0e16c11e71e,0xdf7551e1c31df43f,0xde51b0e51b3e5132,0xa2c4bde71b0e71b7,0x62dfeb0e52c4b8a8,0xc62dfbb1ceb1cbbb,0xa4ba4ba4b4ba4b4b,0x11e71e5bb2bbb43f,0x1d31df8e16c0e16c,0x51c3e5232df7551e,0x71c0e71c7de51c0e,0xad62df82ba2c4bde,0xb62dfeb2c2c2b4b8,0xb0e52b2b1beb1b2b,0xe2baa4baa4ba4ba4,0x1cb10b0df6b2b6b1,0x43f0b0df43f43fcb,0x2b2b332df2b5cd4f,0xeb2b2b5eb5eb2b5c,0xdfeb3c4c4c3c7eb7,0xbeb50b5b62dfe62,0xb2b1b1b43f52b50b,0xe2ba4ba4b2b1c1c2,0xe71e1bb2b2b0ebb3,0xf3e186c0e86c2e81,0x4b2e84b83e71e108,0xc9b0c9b2c0e82c8,0x7572c4e70c4c0c4c,0x4b884b5e88e7572c,0xc81c84b0e81b81b8,0x6c11e71e11e4c881,0xe13af71fae16c0e1,0xfbb1bbb80f3b3e71,0xdf3b4baa4b1b3bb2,0x2b3b3b71fbbbbf62,0x7571b7571b7b0f3b,0xe72c4b8a8a2c4bbe,0xb1cbb172df072df0,0xa4ba4b272dfbb1c2,0x1bb2bbb71fa4ba4b,0x8e16c0e16c11e71e,0xb1d2b3e71e1241df,0xf4baa4b1c0e2b1c2,0x2df2b5c62f5c372d,0x571c7571c71e2b47,0xb2c4b8a8a2c4bbe7,0x2b1b2b1b2b172df2,0xbaa4ba4ba4b0e72b,0x1b27271e31e2baa4,0x1f5280f221b1b71b,0x20e1b220c29b255f,0x372df20b2f62df3b,0x722524af3b3e3131,0x54b2a2572dfeb20e,0x522e52672df22b25,0x36b00feb3b3b9b9b,0x1c1c71c1c27276b3,0xc24c3c551d521d22,0x2b20e1c223b20b23,0x2523b1e3131472df,0xb22aa225ceb20e72,0x20e52553b2bb24b4,0xbeb3b3b9b9b520e5,0x4b4b3e174b79b9b2,0x2e4ba4b0e74b54b5,0xe72c79b3e71e4ba,0x4b1e118fae15e72c,0x9b0c9b0c9b0c9b1e,0x12f3e71e2b5e4b0c,0x2e71b71b3e743f77,0x3b1e128f71f03fe1,0x3b4baa4b5ebbb5bb,0xbb0f3b2b3b3bbbbb,0x772dfeb0e74b1ea4,0x4ba4b872dfbbebbb,0xbb2bbb71fa4ba4ba,0xe73c2e72b771d3e7,0x41df01fe171c71c3,0x4b5ebeb5ebeb1e16,0x2beb5ceb5ceb4baa,0xa972dfa2ba4b2beb,0xeb2b772dfeb2b4ba,0xa4ba4ba4b0e72b2b,0x1b0df6b1e2baa4ba,0x4c3c2b2b9d2b6b2b,0xb70b0b2b72b73c4c,0x2b172dfa72df2b70,0xb2b1c1c2b71f1b1b,0xf71fcb1cb11b0df2,0xb2b38f71f1b0df71,0xfeb2b2b52522b5c2,0x72b7eb7772dfb72d,0xe2ba4ba4b0e2b71f,0xe31e5bb2b2b0ebb3,0xf3e386c0e86c2e81,0x52c0e52cae51e348,0xe82c80c2e80c87e,0x4b4c4b4c4ba4ba2c,0x81b80c880c5e80e5,0xc881c81c80c0e81b,0xe36c0e36c31e51e4,0xe51b51e35af81fe,0xb01b080f004fe51b,0xc89b89b2c0cc2f01,0xd72dfc72df0e52c0,0xb0ce72df01c5c1c0,0x81f00f72df00c9b9,0x9b0c9b0c00f05c00,0x5c081f9b0c9b0c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w6,w312,w5,w27,w114,w146],[w125,w10,w4,w5,w27,w114,w146],[w10,w4,w126,w5,w27,w114,w146],[w10,w4,w303,w5,w27,w114,w146],[w10,w4,w6,w127,w5,w27,w114,w146],[w10,w4,w6,w297,w5,w27,w114,w146],[w10,w4,w6,w5,w27,w152,w114,w146],[w4,w6,w5,w102,w112,w114,w146],[w4,w6,w330,w5,w27,w114,w146],[w4,w6,w127,w5,w27,w102,w114,w146],[w4,w6,w5,w27,w224,w114,w146],[w4,w6,w444,w5,w27,w114,w146],[w445,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w459,w114,w146],[w125,w4,w126,w6,w5,w27,w114,w146],[w125,w4,w6,w127,w5,w27,w114,w146],[w4,w161,w126,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w322,w27,w114,w146],[w293,w4,w126,w6,w5,w27,w114,w146],[w219,w4,w126,w6,w5,w27,w114,w146],[w219,w4,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w27,w123,w114,w146],[w4,w6,w5,w27,w123,w114,w146],[w445,w4,w126,w6,w5,w27,w114,w146],[w4,w209,w126,w6,w5,w27,w114,w146],[w4,w209,w6,w5,w27,w114,w146],[w147,w4,w126,w6,w5,w27,w114,w146],[w147,w4,w6,w5,w27,w114,w146],[w4,w126,w303,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w27,w112,w114,w146],[w113,w4,w126,w6,w5,w27,w114,w146],[w4,w126,w6,w297,w5,w27,w114,w146],[w154,w4,w126,w6,w5,w27,w114,w146],[w4,w412,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w479,w114,w146],[w4,w6,w461,w5,w27,w114,w146],[w118,w4,w6,w297,w5,w27,w114,w146],[w154,w118,w4,w6,w5,w27,w114,w146],[w4,w370,w303,w6,w5,w27,w114,w146],[w480,w4,w303,w6,w5,w27,w114,w146],[w447,w4,w6,w5,w27,w114,w146],[w4,w303,w6,w5,w256,w114,w146],[w4,w6,w5,w256,w114,w146],[w4,w209,w303,w6,w5,w27,w114,w146],[w462,w4,w6,w5,w27,w114,w146],[w4,w303,w6,w127,w5,w27,w114,w146],[w119,w4,w303,w6,w5,w27,w114,w146],[w4,w349,w6,w5,w27,w114,w146],[w4,w155,w6,w5,w27,w114,w146],[w156,w4,w6,w127,w5,w27,w114,w146],[w119,w156,w4,w6,w5,w27,w114,w146],[w4,w339,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w225,w114,w146],[w4,w450,w6,w5,w27,w114,w146],[w451,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w463,w114,w146],[w113,w4,w6,w127,w5,w27,w114,w146],[w4,w161,w6,w127,w5,w27,w114,w146],[w4,w6,w127,w5,w323,w27,w114,w146],[w221,w4,w6,w127,w5,w27,w114,w146],[w221,w4,w6,w5,w27,w114,w146],[w302,w4,w6,w127,w5,w27,w114,w146],[w4,w6,w127,w5,w27,w124,w114,w146],[w4,w6,w5,w27,w124,w114,w146],[w451,w4,w6,w127,w5,w27,w114,w146],[w4,w6,w195,w127,w5,w27,w114,w146],[w4,w6,w195,w5,w27,w114,w146],[w141,w4,w6,w127,w5,w27,w114,w146],[w141,w4,w6,w5,w27,w114,w146],[w4,w6,w127,w297,w5,w27,w114,w146],[w4,w417,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w481,w114,w146],[w4,w6,w5,w465,w27,w114,w146],[w4,w370,w6,w297,w5,w27,w114,w146],[w453,w4,w6,w5,w27,w114,w146],[w482,w4,w6,w297,w5,w27,w114,w146],[w4,w6,w297,w5,w255,w114,w146],[w4,w6,w5,w255,w114,w146],[w4,w6,w195,w297,w5,w27,w114,w146],[w466,w4,w6,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 577) (nx := stop_x_7) (decHints stop_P 6125 [0x8fce36c0e36c31e5,0x4fe51c0e51c51e35,0xc5c1c2b1c2b1d5c0,0xc2c0c89b89b2c0c5,0x5c1b5c1b5cd72df5,0x2df0c9b9b0c0e55c,0x182df2b2b52f2b08,0x9b0c9b0c2b5c2b2b,0x2b5c9b9b0c9b9b0c,0x74b0c3e354b55c2b,0xa2e0ca0c0e50c74b,0x2c0e52c5a3e51e0c,0x1e4b1e3c3fae35e5,0xc4b4ba4ba4ba4ba,0x1e2b0c4b0c4b0c4b,0x1b3e5f1f5543f3e5,0xdf81f03fe32e51b5,0xc07eb77c01e3d41,0x2dfeb0e50ca9ba9b,0xb0c382df7ceb7c28,0xc00f05c2e00c9b9,0x1f9b0c9b0c9b0c9b,0xe51d552b3e505c08,0x1fe351c51c3e53c2,0xeb7ebeb1e3e41df0,0xb482dfa5c9b0ceb7,0xb5c282dfeb5c0ca9,0xc9b9b0c0e55c5ce,0x2beb2beb2beb2beb,0xc9b9b0c9b0c9b0c,0x71e15c2b2b5c9b9b,0x441b1b51b1b45457,0xb444b4a412f7480f,0xdf40b4f72df040e1,0xeb545486f06e1082,0xb00aa0e745582df4,0x2b4774b4a474b0fe,0x6b116b7477682df4,0x41c1c51c1c454577,0xb43c44c3c1d741d4,0x82df2b40e1c44040,0x452b4eb545404e11,0xa44742beb00aa0e7,0x747704040c4b449b,0xb5c2b0df6baa740e,0xc4c4c3c9d5c2b2b6,0xc50b50b0b5c55c53,0xb1b5cd72df782df5,0xdf5c5c1c1c5c81f1,0xf81f81fac1ac12b0,0x5c2b5ce4f81f2b0d,0x282df882dfeb0e2b,0x740e5c81f55c5eb5,0x2b2b1e5ca4ba4b74,0x6f03feab02b2b0e0,0x4b432dfa9ba1eab9,0x3e89b80e2ca0ca4b,0xe8a81e3c0c9b0c9b,0x81e3c4ba4ba0e2c3,0xc1e83e3c6e8d0f0e,0xe36c0e36c31e57e3,0xc0e51e3f4f3e3886,0xa82c403fe52c0e52,0x82df42ca4b88d0f8,0x1c4c2b4aa1b41ba9,0xf4a4b0e8a84aa1c4,0x44b2b4a4b44ba82d,0xb84b84b84b84ba4b,0xa1acabacab04c4c2,0xd5b0fd3f0d1edb1,0x4bebaa532dfab0f5,0xd0e8a2c8c8c0e4ba,0x455a982dfa42c2c0,0x2b4b4bb82dfabb55,0x7a82dfa4aa2b3c3c,0xb0ea4b8c8c4b7a74,0x1b1ba1bc82df0da2,0x882e31e5a0b0b2ba,0x70df6e36c0e36c33,0x6e5632df51e37afd,0xc7e52c51b52c51b,0xf7c7a982df0d0c88,0xc8cc82df0d7ad82d,0xca4c4c2bad70df8,0xc880c881b0c881b,0x803f0c3b0df80c88,0xc4c1c4cfbffbf0e5,0xc4c4cfbfbcfbf7c1,0xa0c6c41e0cd70df8,0x84b44b4b40c46c0c,0xb68fcc7b0cc7b4b8,0xc0c54b2c4cc4c4c7,0x84b40c4b4b0c4542,0x8582c40e85e0c4b8,0xc1b41b0c0c42c4b5,0x4a0c1c41c0c0c4a0,0x4b2b44b44b44b1e8,0x84b84b84b84ba4b4,0xe87b86c804c4c2b,0xe8a87870e88c886c,0xc24c81c81c0e80c2,0x8c7b7b1e81ea20c0,0x20ca21e4ccbf7b8c,0x20c20c20c21e8a0c,0x81e4ca8c8ca1e80c,0xccaa7b1e0c1e4c5e,0xccc0c6c0c0c880c,0xcc8c8ccc7b0c0c6c,0x2df0ccc4c4c7bcbf,0xc2c0c0c882e0c73,0x888e0c1b0c2c0c1b,0xd70ce82df0c71e0c,0xb0ca4c4c2ba8c8c0,0x80c880c581b0c581,0xc1c0e0c1e80c80c8,0xc4cabfbcabf0c1c0,0x1b2c8281e3abf8c4,0xc2522c22c1b1b81b,0xc0c20e1b22550c20,0xb1e3ab3ab0c20b20,0x822ceb24b252a6f3,0x5c3c3c2552c2c20e,0xb4b1adb1522e5252,0x40c8a80cbb0c8484,0xa0d1b1b0ea47740c,0xdbebabdbab2b0b0b,0xdfa3b525278f0d0e,0x8c8c4beba4baa832,0x3c3ceb4b4b2c882c,0x2df2934b8c8c4b2b,0xf3b0e929922323f8,0xb227c271f2272288,0x3b203f0c22092df9,0xe2192df20b2112df,0x9f1df422292dfeb0,0x3f23b222f2392df2,0xcb1220202492df25,0xf0f7c7ceb37c3cb1,0x92dfeb2bbbb9af7c,0xbaa4bc2f0e7c7722,0xeb27ceb7ceb7c7c4,0xb51b7c1b7c2b32df,0xc227cbbbb7c57c51,0x1b1b50c9b9b0c7c7,0xf2232937c0b0beb5,0x20c29b27c29d2280,0x592df20b2f62df3b,0x1e2aaf3b0e921cb1,0x24b2a2692dfeb277,0xb2eb2792df22b23b,0x77c7c37cf0f322b,0x9b0c221b55051b1b,0xb0b7c51b1b50c9b,0xc7ceb7c7ceb892df,0x1df4200baf7cf0f7,0x7ceb692dfeb27c9f,0x27ceb7ceb0e7ceb,0x40e7c007c02c32df,0x46c2dc2f4c2f2d6c,0xf1df41b7c5457c1b,0x2c5d8485d2c480f9,0x992df4501b41b054,0xfa92df1c41c5b0df,0xd2d4eb7c7cebb92d,0xc2f2dc2f2d5d2d42,0xdf81fc2fc2f0c2f0,0xdf4c2f2dc2f2de51,0xceb4572dfeb7cce1,0xb7ceb7c007c7ceb7,0x4081f400f45d47ce,0x5d00f400f481f0,0x5d5b0df5d6b0df5d,0x9c7b7c7b081f081f,0xc9c7c7c9c39b39b9,0xa392df8c8cf51df7,0xe0c88203f0c27ca,0xdf7c4c4c5c0c0c2c,0xc0c51b51b229bd32,0x9b9beb03f9b0c8c8,0x1b55c9b9b7c2200f,0xc0c9b9b0b0b5c51b,0xe86c2e87b81ea9b0,0xdf7b8c8c0e7b86c0,0x8a0ca0caa1e4cd70,0x2c81b82c81b2e89b,0xc4c0c4c0c8c0c9b,0xc8ca70e878a8a2e8,0xe8d70df1e81e4ca8,0xc8581b81b85884c5,0x2931e4c881c81c84,0x2eb2eb28c222c223,0xb925c20b20c0c29b,0xa0e2061df3b0e927,0xc203f0c28822eb2,0x93228c29b25c24c2,0x161df3b0e9299223,0x22eb2eb20b221c22,0xb203f0c22c92df9b,0xc2eb2eb0e27c25c3,0x6d226d0b23b2bc25,0xd5d220b2eb2d92df,0x9926d26c96d96c25,0xd9bc95c9eb9f0f92,0xdfd2f6d5b0b6d0b6,0x20b0b25b0b0b9261,0x2e92dfeb727ebe8f,0x20a2df8f92df5c2c,0x5c5c3b2c2cfbfbc8,0xbe32df26dd92df6d,0x2bc25c2282dfeb2e,0xb5ceb5c20b23b20b,0xb0bebfb0b0bebbce,0xd0bbcbc0b0bbc6d0,0xc6d31e0bfbfbc0b6,0x7c1b551b1c0b0b37,0x50c9b9b0ceb7c00f,0xc6d7c7c5b2251b1b,0xb0b361df7c6d7c7,0xbc7c792df7c492df,0xd92df6d20e7c5c7c,0x7c7cf32df6d0b20b,0x6d6c0e7c227c0b0b,0xb1b0b6c5b6d7c6d,0x92df7c1b7c1c7c1c,0xf2a2df77c71a2df9,0xbc87c85c2c7c3a2d,0x57c1b0b1b0b57c2c,0xf7c7c5b6dd92df6d,0x5cbc6d5b6d5b830d,0x5b0b6d0b6d5bbc5c,0x5b0b0b5bb6f91f6d,0x72df7c042df932df,0x7c5c7cbc382df7c6,0xb4a2df5c7c0b0b7c,0xfbc5c5cbc7c6d0b0,0xd0b0b6d91f0b0b91,0xc0b0bbcbc0b0bbc6,0x6b0b6d0b0b91f0bb,0xb6d2205f3b5e36b3,0x21b21b1c1c21b1c1,0x553c24c3ceb2eb25,0x524a2df5c20e1c22,0x25a2df9b22eb2eb2,0xc3b20e1b2203f0c2,0xb520e520e5252555,0xc39b3cbabcbab9b9,0xf8c8c661df5d1e9,0x2c5d0e89b2c5d770,0x72779b6a2df9b22c,0x5c0c0c7a2df9b7c7,0x142df00f9b5c3c3c,0xb5258a2df9b21e9b,0x9b0ceb0c8c8c0c59,0xdf5d9b5c0e9b0e0c,0xb5c9b1b1b9b1b9a2,0x4b82839b9c39b0b0,0x5524b24b89b84b7c,0xbfb1b1b0e9b0c0c2,0xcebab9cab5c0b0b9,0x748c8c761dffb0e9,0x3ceb0c0c2c882c47,0x9b9b242df09b5c3c,0xceb9b0c0c8c8c0c,0xeb3f0f3eb6bf0f6b,0xb861dffbf0ffbfb,0xeb22beb7ce8f420b,0x3c4774992df47c2b,0x1c1ceb5ceb3c4c4c,0xeb342df0eb52526d,0xb0c0b0beb0b0beb0,0x3f0ceb9baa2df9be,0xceb6debfb1b1beb0,0xd3fbf6deb0b0bebb,0xa2df7c00f72736d6,0xf2ca2df200f77c7b,0xbda2df200f0e500,0xb1b00f0c9b9b0c0b,0xcb6bcb6bebebd1f1,0xb0b961dfd1f0e6d,0x3c4c4c3c00f7700f,0x32df6d1c1c6d5c5c,0xc00f00f442df00fa,0xb0bebbcbc5c0b0b5,0x2dfea2df336c30be,0xce31e5336c36c3fa,0x2e51b51b0e51e39d,0x80f42c0c8489b2c4,0xb2df460f01b41b0,0xb2df1b2df1c41c5c,0xc9b49b9b400fe52,0x5c3b2df49d0409d4,0xb0c9b0c4b2dfbbf4,0x505c09d9b0c9b0c9,0x86c0e86c2e81e31e,0x2c8e5a51e3cbf3e3,0xc2e85e51b52c51b5,0xe4ca8c8ca70e8780,0x81b80c6e80c80e51,0xc881c81c80c0e81b,0xe36c0e36c31e51e4,0x1c51b51c51e3d2fc,0x3b00fe5642df51b5,0xc5c5c73b75c0b2df,0x89b5b2df85c9b2c0,0x1b0b6d3b2c2c5c0c,0xb9b0c0e55c3b1b0b,0xb0b5cfb0b0bfb0c9,0xb0b0c9b0b0b0c5c0,0xb0bd2f0b9b9b0b9,0xb0b6b5cfb6b0b5c,0x43b52b52b2b3b545,0xdf45c0e75c40b2df,0xcebeb3c4c4c3c3b2,0xbfbac3ac35c1c1c5,0xc742df05c53b53bf,0x5c0c0e0beb0beb05,0xb1bfb0c0cabf0e9b,0xb0b5cbcbc5cfbfb1,0xf3bbbf5575c5cfb0,0xcac3555c73b76b2d,0xdf3bbbf0e55c3b3a,0xf0c9b9b0c0b0b7b2,0xb6b5cfbd1f1b1bd1,0xe75c5c0b0b6bcbc,0x4c4c3c4b2dfbbf5c,0x1f5c1c1c5c6d5c3c,0x5c842dfbbf5cd1fd,0xbfbbcbc0b5c0b0e,0x26b8b2df296b0b5c,0xb227223b9299226b,0xc3c225c4c23ceb22,0x2b22df5c23b20b23,0xf2b225c4225ceb0e,0x3b20221f5c229b2d,0x5c222b25c2eb25c2,0x1d221d226b296b5c,0x3c3c225c4c23ceb2,0xb1472df2b23b20b2,0x5ceb2771e23b921c,0x3b2bb24b4b22aa22,0x2b222b22b2eb22b2,0xd5c48b0df2d6c42b,0x41ceb545eb1c46c2,0x2c5c8482b2c41d5c,0x4ab2df01b41b05c4,0xd5ceb55c1c41c2b5,0xc2d2b2d42d2d4eb2,0xf8b0df008b0df2d5,0xb5c45c2d2b2db61d,0xeb5ceb2beb45cebe,0x42b45ceb2beb5c00,0x5c2b42b5c404042b,0x5c2b2b5c0e2b005c,0x7bec5c97b202b05c,0x2bec29b9b29b0df2,0xdfec5c4c4cecebec,0x61df9b0dfec3b9b0,0xa2aeb9b2df24e3cc,0xbb2df22c0e3c5ceb,0x9b3c5c3b25f25c3b,0xc5c9b29ba42df23c,0xb9b3e3c9b29b23e3,0xc2b3b3beb2b4c4ce,0xb2e3c4c3b4c5c1e3,0xa7b9c9b9b7b1e3c9,0x9b0df7b7b887bdba,0xcd61df9b0df7b25f,0xbaab42df942df1e3,0xb5a2df3e3c482df9,0xdfa88a1e3c9b25f9,0xb2df1e3ca25facb2,0x26b96b5e3c825f8d,0x22e61df3b0e92992,0xc23ceb2eb20b221b,0xf5c23b23c3c225c4,0x5c22eb2eb0e24a2d,0xc0b2fbfbc22bb2df,0xbc2eb25c25c3b225,0xdf3b6c0e5c220b2,0xb1c0b6c3b5c5c73,0x3b5c5c1c3b1b3b1b,0xb2cbceb2df3b75c7,0xc6d5c3b2c3b85c83,0xc3b53b1b0b1b0b55,0xfb5b730df5b3b5c5,0xb730df5bbc5c5cbc,0x5c0b0b5cd2f5b0b0,0xb5c5c3b5cc42df3b,0xc0b0b5c3bbc3b5c3,0xc5cbc5c0b0b3b3b5,0xb0b5cfb0b0bfbbc5,0xc0bbcbc0b0bbc5c0,0xc0e0b5c0b5cbc0b5,0xb6bf0f6beb1f0f15,0xbf61dffbf0ffbfbe,0xb25cbbebe8f420b0,0xb47745c4ebfb2dfb,0x3f4bebacb2dfaeb4,0x2527debfb1b1beb1,0xebeb3bd42dfeb3b5,0x3c0b0beb0b0bebbc,0x1c1ceb2beb3c4c4c,0xbf8f7deb0b0beb7d,0x75c5c07276b2bfb6,0xe52b20c2df2072b,0x4c3c0b0b1c2df22b,0x2b1c1c2bebeb3c4c,0x700b0bfbfbcb1cb1,0xb4b4bcd0ea2b4b07,0xf2b3b2bfbfb1b1bf,0xb2bbcbc2b3be42d,0x2b2b0beb0bebfb0b,0xce31e5336c0e36c3,0x1c51c0e51e3171df,0x42c0c8489b2c42e5,0xc2df01b41b02c2df,0x90f1d1c41c2b1d43,0x40c9b49b9b400fe5,0x1d45c2df0404c2df,0xc9b0c9b0c1d2b42b,0x6c302b01d9b0c9b0,0x91fce31e5336c0e3,0xc51c51b51e3271df,0x7c2c2df6c2df1b51,0xc8c2df7c77c2df7,0xd0e52c0c89b89b2c,0x56d7c1b0b1b0b6d6,0x9b9b0c00fe5f42df,0xb6d91f0b0b91f0c,0xb0c9b0b0b0c6d0b,0xd16d0e0b6d0b9b0b,0xbbb0f5450b0b17d7,0x2df4b0f5bb59c2df,0x2df4b0f0e7b0f42c,0xf1b1b91f4baa4b4c,0x7dac6bac6bebeb91,0x5b0f5b0fcaf91f0e,0xb0f152df052dfb0f,0xe0beb0bebbcbcb0f,0xc7d2b2b3c4c4c3c0,0x5572b0b0b2b7d1c1,0x55072b7ac2df92f0,0xb0e52b2b6bacac6b,0xc3c0b0bbc2df92f2,0xb1c1c2b7d2b3c4c4,0xe72b00b0b1cbcb12,0x4baa4b5c2df092f0,0x1f2bfb91f1b1b91f,0x2b252df2b92f91f9,0x2b0b2b0bfbbcbc2b,0xe16c0e16c10b2b0b,0x1e1daf3e18811e75,0x82c2572c72c751e7,0xf22c9b4b88d0f89b,0x29b9b1b21b9b6a2d,0x3e79b9b1c21c4c5c,0xa2df29b4b0e89b82,0xc20c5c29b0c20c8,0x4b84b84b84b9e79b,0x11e71e13b4c4c5c8,0xdf6e16c0e16c1188,0x52df71e1671df980,0xa2df5d4b884b1e73,0x5d59bcc2dfbb59b6,0x9b980df8c8c9a2df,0x2c71b2e79b4c4c5c,0xb881b4b7e72c71b7,0x84b884b884b881b4,0xff8f0e7813f4bf8f,0xcf8fbb1c4c1c4cf8,0x2980df8c4c4cf8fb,0xc24b26c4b9b4b6c,0xb9c7b4b882e4b20c,0x5c4c4c7b15f9c7b3,0x22c4b5254b2c20e8,0xb4b4b22c4b78782c,0x21c4b4b29b4b1b21,0x4b4b24b4b29b4b1c,0xc5c20c20c24b1e82,0xb87e4b884b9b0c20,0x3b4c4c5c84b84b84,0x850e86c0e87b86c8,0xe84b2e88c889b85,0xb4b41e9b4c81c81c,0xf7b8c8c7b7b1e844,0x84a4b4b9b41e4cdb,0xe81e4c9b8c8c9b1e,0x5e84b44b44b44b41,0x2e4b9c9b9b7b1e4c,0xc4b10f4b6c4b4b88,0xfc8c8c10f7b4b4b6,0x2df4b3d4c4c7bdbf,0xf4b51e4b882e4b45,0xc9b8c8cfb54bdc2d,0xc4b4b884b9b4c4c5,0xe4b1b4b2c4b1b4b2,0xb884b781b4b781b8,0xc0e4b1e84b84b884,0xc4ccdbccd4b1c4b1,0x484b44b41e1cd8c4,0xc42c1b1b81b1b2c8,0x4b4b40e1b440e742,0xf01e1ab1ab4b40b4,0x2c74744eb0c4971d,0x3c3c4772c2c40e84,0xc2df42d1742e742b,0xf02d00492d44141e,0xa4481f44544bb4ea,0xdf0413f4b44fc2df,0xf4eb0d2df40b4212,0x43b448f1df421d2d,0x3f40422f42d2df0e,0xc3bb344043d2df45,0xbbf0fbbbbeb1bb1a,0x545bb1d2df4ebfaf,0xebb0e4bb652df4eb,0xbbbb0c9b9b0cb2f3,0xb71bbb1bbbebbbeb,0x74baa4b1ebb7bb71,0xf1bb0b0beb71b1b,0xb1bbb5bbbb441bbf,0xb74baa4b1b77bb71,0x94d2df0b0bbb71b1,0xfbbf0fbbbbebbbbb,0xdf4ebbb8f1df420b,0xbb4bb752df43b5d2,0xbbeb0ebbebbbeb1e,0x2f2b2f96c22ebbeb,0x1b280f8f1df26c9b,0x280d2c21bbb525bb,0xbb1b21bbb722c0d8,0xc21ccb0dffb2df27,0x929927d2df6d2df1,0x2f9b2f90d9ebbbbb,0x1fb2fb2fbbb2fbbb,0x1df2b2f9b2f91bf7,0x20d2582dfeb2bbbe,0x271f3b2bb71f2b0f,0xebbebbbebb0f2b0f,0xdbbbb0dbbebbbeb2,0xf0dcb0df0ddb0df0,0xb4142d1bb71fbb71,0x44b4a49d4480f44b,0x38d2df40b4f72df0,0x54e71df02d0043ac,0xe4eb45d2df4eb54,0x9d2df45c4040c49b,0x1a2ddb7bbb7b4404,0x71dfbbdbbbbbdb1a,0x52df9bbb9b2d2dff,0xc8cb0faaeb13faa8,0x2c0e4b88413f4b48,0x1b44bb4c4c2b4b4b,0xbb444b8c8c4b71b7,0xb0b2b71b1b72baa,0xe87b8a4b4ba1e9ba,0xc8c0e7b86c0e86c2,0xb9ba1e4c980df7b8,0x8589b89b2e8aa4b4,0x81e4c9b8c8c9b50e,0xa2c81b82c81b2e8a,0xe84b4c4b4c4b8c4b,0xb87884c5e8980df1,0x81c81c84c8781b81,0xeb4eb4142d11e4c8,0x44b4b4a48c442c44,0x2d0047b2d42b40b,0x881e4a44eb9b498f,0x42b44c44b413f4b4,0x42d2d4412d1448c,0x44ebeb4181df02d0,0xb441c44eb44ebeb,0x413f4b44ad2dfa44,0x4bc42b0e4bb42b0,0xb4bd2df7d447d0b4,0xeb2df0feb0d0d440,0xd47d46c2d7d2d6c4,0x7d2dbc2d2b2d42d2,0xa8fe2f7d5b0b7d0b,0xb5ebe8f45b0b0b2d,0xeb952df454cd2dfe,0xbceb2beb4772dfeb,0x7d0b0bebfb0b0beb,0x8dd2df2b2c40b0b4,0x2c2cf8fbc84ed2df,0xb47dbd2df7d2b2b0,0xc2b40b4040b4bc42,0xc0b7d0bbcbc0b0bb,0xbb1bb7d11e0bf8fb,0x71b1c0b0bebbbb0f,0x471b1b74baa4b1b7,0xb7dbbbb7dbbbb5b4,0xfbbbb3d2df381dfb,0xc0b0bbba52df9d2d,0xd2df7d40ebb2bbbb,0xbb0b0bbb7d0b40bb,0x7dbb7d7d6c0ebb44,0xfd2dffb2dfbb6c5b,0xb1e2df0e2df5bb5,0xbb1bbb1cbb1c0b1b,0xb7bb2cbc8bb82b2c,0xd2df7d7bb1b0b1b0,0xbbb5b7d5b7d5b7db,0x5bbc2b2bbc050dfb,0xfd1f7d5b0b7d0b7d,0x52df5b0b0b5b481d,0xf872dfbbbbb52df5,0xbd1fbc2b2bbc682d,0xbc7d0b0b7dd1f0b0,0x2bbb0b0bbbbb2bbb,0xbbcbb7d0b0b2e2df,0xf0bbc0b0bbcbc0b0,0x16b16b0b7d0b0bd1,0xbeb44ebeb4b8f05e,0xc41b1c1b7d44744e,0xc44c3c741b41b1c1,0xe2df2b40e1c44773,0xf4b443e2dfa44742,0x74772b040e1b4413,0xf116c1aa740e740e,0x16c16c15e2df4e2d,0x1e71e19d6e11e75e,0x828a2c2571b71b75,0xf01b21b080f22c4b,0xf1c21c2b0c2df260,0x2aa23e77e2df6e2d,0x2df29d3b209d24ba,0x9e7bc2df92f22b1c,0xb09da4ba4ba4ba4b,0xe86c2e81e71e102,0x79b71e1dbf3e186c,0xc9b50e8584b2e81e,0xb72c4e71e4c9b8c8,0x6e84b88e71b72c71,0x1c84b0e81b81b84b,0x11e71e11e4c881c8,0x1e1e2f8e16c0e16c,0xb0c2df01e7d52df7,0xfb4baa4b502b2b52,0xc72b0b0b2bfb0b0b,0xc4bbe71b71c71b71,0x2b4b8a8e2df82ba2,0x1b0b1b0b7d02c2c,0xb4ba0b0b4b0e72b,0x2b0b0be2f0baa0ba,0xb46b9e2df42d6b0b,0x4544eb400492d446,0x3c3c442b4c43c5c4,0x4ebd22df2b4040b4,0xf2b1e4eb442b422b,0x4040421f2b44ae2d,0xc22b2b442b42b42b,0x2b26c92b2fb0df96,0xc21ceb525eb1c21d,0xb3b2b22c2b8282b2,0xc2b72be2df3b1b21,0xb92b9299272b1c21,0x93bfb0df92b92b9e,0x2b92b9781dffb0df,0x2b22b22beb2eb2b2,0x2b2b22b2b23b23b2,0x2b3b3beb2beb2beb,0x2b3b3b2b2beb2beb,0x46b42d6b3b2b3b5e,0xb4c43c1d441d44eb,0xf2b4040b43c3c442,0xb54540043ac3182d,0x449b9b1e4eb42b4e,0xb42b42b404040c0c,0x4ebec5cec2b2b442,0xc0df47bec2b2d7b,0xdfec2b4c4cec4aa4,0x3cc6f0c0dfec00c0,0x2beb9bebae2df41e,0xeb42baaf52df49b4,0x7e3c5c00eb2b4c4c,0x35f42b0ce2df42c,0xe3ca4a44e3ca3c2b,0x3ca2e3c4c04c2ba3,0xdbaa7b9c9b9b7b1e,0x35f0c0df7b7b887b,0xdf1e3cc8f0c0df7b,0xb972dfaa062dfe52,0x5f9baa2df9b889b9,0x35fa3e2df7e3c9b3,0xc835f8de2df1e3ca,0x42d2d446b2d6b5e3,0x4ebeb4a81df02d00,0xb441b44eb44ebeb4,0x43c3c442b4c43c0,0x2df2b1e42e2df2b4,0x442b0b4f8fbc44ce,0x2b440b4bc42b42b0,0xc02b2bf40df06c0e,0xee2df052b502b2b6,0xbc1c01b01b0b1c0b,0xb7d2b02c082b802c,0xdf5b701b0b1b0b72,0xbbc02b2b0fb5bf40,0xb0bf40df5bbc2b2,0xdf02b0b0b2be2f5b,0xbc2b2bbc00e2b162,0x2b0b0b2bfb0b0bfb,0x2b0b0b2b0bc02b0,0xcbc0b0bbc2b0b0b0,0xb2b0b2bbc0b2b0bb,0x2b0e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w4,w342,w6,w5,w27,w114,w146],[w4,w6,w158,w5,w27,w114,w146],[w4,w483,w6,w5,w27,w114,w146],[w4,w6,w484,w5,w27,w114,w146],[w4,w209,w6,w5,w27,w152,w114,w146],[w455,w4,w6,w5,w27,w114,w146],[w258,w4,w6,w5,w27,w152,w114,w146],[w4,w6,w195,w5,w27,w152,w114,w146],[w456,w4,w6,w5,w27,w114,w146],[w257,w4,w6,w5,w27,w152,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 577) (nx := stop_x_7) (decHints stop_P 780 [0xe11e75e16c0e16c1,0x1c751e71e1c81df6,0x2c4b828a2c2571c7,0xf3b1b21b3bca2df2,0x1d1c21c2b1d2fe2d,0xdf24ba2aa23e790f,0x1d27b2df3b23bda2,0xa4ba4b9e71d5c22b,0xe13b2b3b1da4ba4b,0x8e11e7116c0e16c2,0xf2df1e1d81dfd1f,0xf1f2dfbb5bbca2df,0x4b1e7262df752f2d,0x7dd1f0b0bd1f4baa,0x71c71c71b77d0b0b,0xe72c4b8a8a2c4b1b,0xdbb1b0b1b0b7d7d0,0xb0b4ba0b0b4bbe77,0xc6c27d0e0b7d0ba0,0xc9b0c28c26c8c9b8,0xc880cebaa7b9c20,0x20e8bc4c4c7b3e8c,0xb82c29b8c7278c8c,0x21b0c2c22c0c1b81,0x1c21c4c8c22c8c1b,0xc1e820c20c29b8c,0x20cbc28c0c20c8c2,0xeb1e8c0c880c9b0c,0xc80c80c80ca4c4c,0xb9b9b7b8c4c4c8c8,0xb48c46c8ca8c6c4e,0xe8c4b884bdb44ba4,0xc58c8c4bc4c4c7b3,0x4b884b44b4b454a8,0x40e89b4c4ceb1e8c,0xb2c42c4b1b81b82c,0xc4c8c42c8c1b41b4,0x8c44b1e84a8c1c41,0xa4b44bbc48c4b44b,0x4c8c84b84b84b84b,0xb0b95b6b5b6b8c4c,0xe81df0b5b0b0b5b0,0x2df2b2b462df0b0b,0x5f2df4c4f2df3c3f,0xb5c50b5c3c3cbc4c,0x2df91f0b6f2df5c0,0xb0b20e0b882df76,0xbbc7f2df0b0beb5c,0xe0bbc0b0bbcbc0b0,0x26c0b0b25b0b6c25,0xdf0b7270b0b26d0b,0x22c0b8280b2c28f2,0x1b21c0b1b21b0b1c,0x95b921b0b1c21c0b,0xbbc9bc9eb95b95b2,0x1e0bf81df0b5b3e0,0xb0b2bc2bc2eb2eb2,0xb0b20b0b20b0b20,0xbbcee0bbcebbceb,0x5c0b0b6b5c5b6b1e,0xc4c4c3c9f2df2b2b,0xb5c6d0b5c6d0b5c3,0x5b0b0bac30b3d2f0,0x5c5c862df091df0b,0xb0baf2df0e0b50b5,0xbc9b0b0b0cbf2df0,0x6b5b6b5e0bbc0b0b,0x5b0b0b5b0b0b2d5b,0xdf5c462df191df0b,0xbb72df962df5ccf2,0x3c0b0baf2df0b0be,0xbc4cef2df4cdf2df,0xf2b0b2b70b2b3c3c,0xb40e0bd1f0bff2d,0xbbcbc0b0bbc2b0b,0x45b0b6c45e0bbc0b,0xb5450b0b46c0b0b,0x80b2c47d0b4003df,0x1b41b0b1c42c0b84,0xb1c41c0b1b41c0b,0xd5b2d4eb2d5beb1b,0x3e0bbc2dbc2d5b42,0xeb41e0b291df0b5b,0x45e0bbcebbceb4eb,0x40b0b40b0b4bc4bc,0xb1e0bbc8e0b40b0b,0x3df2b5c2b6b2b5b6,0x2b3c4c4c3c0b0b10,0x2f0b2b7d0b2b7d0b,0xf0b5b0b0bcb10b1e,0xb7f2df2ba62dfd8,0xe0b70b72bbf2df0b,0xbc0b0bbca0b0b4b0,0x5e0b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 170 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w142,w6,w5,w27,w114,w146],[w4,w19,w6,w5,w27,w114,w146],[w4,w6,w5,w9,w27,w114,w146],[w24,w4,w6,w5,w27,w114,w146],[w10,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w102,w114,w146],[w125,w4,w6,w5,w27,w114,w146],[w4,w126,w6,w5,w27,w114,w146],[w118,w4,w6,w5,w27,w114,w146],[w4,w303,w6,w5,w27,w114,w146],[w156,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w112,w114,w146],[w113,w4,w6,w5,w27,w114,w146],[w4,w6,w127,w5,w27,w114,w146],[w119,w4,w6,w5,w27,w114,w146],[w4,w6,w297,w5,w27,w114,w146],[w154,w4,w6,w5,w27,w114,w146],[w134,w4,w6,w5,w27,w114,w146],[w4,w6,w5,w27,w152,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 170) (nx := stop_x_8) (decHints stop_P 1451 [0xf65f63f34f55f45f,0x75f83fab44f73fe6,0xf6f6b6b85f0e6cab,0x3fab23f07fa5f95f,0xf1e1b64f1bab54f9,0x3f74fabb5f6b6b17,0xb09f1e1bc5f1baba,0x6b6bab1e1bd5f6b6,0xf6c11e1bb3f1b50f,0x1f6c194f84fa1fa1,0x35a1f51a1fa1f6ca,0x1f1a1f17a1f71a1f,0xfa1f19da1f1a1f1a,0xe50e7a1f1a1f195,0x9f19fa4fe5f2ce0f,0xdfe0f3e0df2e0df2,0xd39f5e0df2c2c4e0,0xe0df7e0df1b9d1b9,0xf1c1d1c1d59f49f8,0x7de0df755ce0df37,0xffe0df0cf5e0f557,0xdf59d52cf1cf547,0xff5f51d54cf3cf3f,0x6cf75cf69fb4f7e0,0xdf7cf79f79d706f,0x9de0fff0df71d7ef,0xf21f1d1de0f57f9d,0xc51e71e59d1d9d8c,0x1e1a5f7e156c0e56,0x75702fe5de0df755,0xf52c59cf0e52c59e,0x401df0e51b51b5ac,0x4ba4ba4b551c51c5,0x43f2b2b501dfa4ba,0x5a1f776c0e7176c7,0x2c0e7601df72c70e,0xe7701df71b71b0e7,0x1551801df71c71c0,0xe5771e107f7e12e7,0xf571f589f5a54b71,0x6f7716f1e752b567,0xa4ba4b1e799f2e72,0xf2b2be01dfa4ba4b,0xf2e56c0e5356c571,0x2c0e5f01df52c5a1,0xe5011df51b51b0e5,0x7132e5a9f51c51c0,0x3123f31331313117,0xcf5577f1e573e531,0x79b70c1e5ccf2e5b,0x5c7611df781f7b9f,0xb0c9b0c9b0c9b0c7,0xab1e581f5c5cc9f9,0xb56c0e56c51e2c1e,0xe50cf51eab93f3ea,0xc2c5e52e2c51e2c1,0xe5911df50e2cd9f2,0x1e3cad70dfadcf72,0x50e2c3c3e2c52c2c,0x3c0e51b51b5b11df,0x6cab1e3c551c51c5,0x3e0df80e2c6c2eab,0xc52cc11df0c7870c,0xdf0c1b81b0cecf82,0xc3c1c3c1c0e3ce11,0xeab1e2c2eab55ab3,0x47ffe0df1eab54f2,0xf0e2c50e2c77f5a5,0xe2c53c53c5cbf5fc,0xe2c1e3cacbfa36f1,0xc372f72f6c31e3c5,0x372f3355372f72f6,0xf3e1b72f372f372f,0xe1b6d36d364f1b72,0xf7221df39f121df0,0x2c03f46fe9f7321d,0xc03fecf0af87ff9f,0x1c6da7f97f1b51b2,0xf1cf56fb21df1c6d,0xcf503fbcf589f52c,0x3f56d5b7f53e1b5f,0x7f1e1b03fc7f66f0,0xd03f1e1b76f6d6dd,0x5356c51e1bfbf6d6,0xf0e570e50e1b6c0e,0x2c0e51af52c5231d,0xaf51c51c0e51b51b,0xf51e33e1b5e31e52,0xe52e1b51b5e53f0d,0xc4f1e1b0c9b9b0c1,0xc9b0c1e1be7f5c5c,0xc0e6b6c6b1e1b9b0,0x1c17fbe6b550e6b6,0x831df75c59ff7f4e,0xdf3c2c3c931df5c7,0x2c1e3cb31df3ca31,0x2f1b5ca7fc31df2c,0xf1c51cd31df5c1bd,0xc3cccf567f54cf3c,0xc5d2f5b7f3c53c53,0x2fd2fd4f1e3c53e1,0x1c1e3c1e1cf31dfd,0xe56b56c51e1c3c2e,0x8f0e570e50e1c6c0,0xb0e52c0e53c52c50,0x1e51c51c3af51b51,0x5f5f51e1cb5fae6b,0x3c2e1c51c5e53c2e,0x4af91f91f241df1e,0x1eab5e1c1e3c1e1c,0x76c0e76c71e2c1e7,0x7b4f71eab74f3eab,0x8f70e2cd9f2c2c1e,0x80df9b66f50e7571,0x2e2c71e2c1e3c9b9,0x2c3c3e2c72c2c5e7,0xc0e71b71b728f70e,0xcab1e3c771c71c73,0x54b3e0df86c2eab6,0x2c71e2c641df4b58,0x1df4b1b81b4b38f8,0x3c3c1c3c1c0e3c84,0x2eab1e2cab772eab,0xf775cf69f1eaba3f,0xdbf9bc7f1e2c9b16,0xf0e2c70e2c1e3c9b,0xe2c73c73c7dbf748,0x6c1f2f1f2f11e3c5,0x1f2ff2f6c1f2ff2f,0xf3e1bf2f1f2f1177,0x5af7d17d1c5f1bf2,0xfd41dfc3f558f39f,0x26f7706f6cf5e41d,0xb13f36fdcf13fb9f,0xb241df7d7dd4f1e1,0xafe4f86f2c13f0e1,0x6f1b71b2c13f38f6,0xfd3f1c7d1c7df4f9,0xf73e1b748f713f7a,0xd7d13f1e1b77d78a,0xe7176c71e1bf8f7,0xe1b68f75750e76c,0xb71b2c0e7a6f72c7,0x1e178f71c71c0e71,0x9f71e13e1b1e11e7,0xdf1e1b4baa4b1e77,0x71b1e74af2b2bf31,0x4ba4b1e1b1e72e1b,0xc0e6b6c2e6b1e1ba,0x1c09f7e6b770e6b6,0x9af2b52b59f88f1e,0x9f77ef0df7cf5aaf,0xe2fd7f1e3c611df9,0x3c2c3c4e1cc4fe2f,0x2c1e3ce51df3cbaf,0x2f1b2bf4ff51df2c,0xc1c71c061df2b1be,0xe2f78af3c73c73c3,0x3c2e1c1e3c73e1c7,0x76c0e76b76c71e1c,0x70e1c161df75750e,0x71b0e72c0e73c72c,0xe6b1c71c261df71b,0x71e1cd5f6e6b1e71,0xf76f1e3c1e7ff0df,0x73c71e1ce7fd1fd1,0xe1c1e3c2e1c71c5e,0xcecf86c2eab6cab5,0xc38f8361df8c5858,0xb2c1e1bb6f8c7878,0xb3c3c1c3c1c0e3c1,0xf1eab3e1b1e2c5ea,0x3c1e1b1e2c9baa57,0x1b1e3c1e1b1e2c1e,0xe2c3c2c2c2e1b2c,0x6c0e6b6cae6b1e1b,0xcb3f1b6b3e1b6b6b,0xe01df501df8cf1e1,0x50ba7f05f1e3cc9f,0xe1b5761df661df0b,0x4f861df1e3c1e1c1,0xa61df961df0b70bf,0xe3c2c3c1e1c1e1b7,0xc1e1b3c1b3c3c2c0,0xb1c5e1b1c1b3c2e1,0x1b1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w27,w114,w146]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 45 [0x4f55f1e6c45fee6c,0xc73fe6f2c65f63f3,0x1c75f83f1b1b44f2,0xf2c95ff6f2c85f1c,0x1c1c23f07f1b1ba5,0x1c2c54f1b1b2c93f,0x1b1c1b64f3c2c]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xeaeb3f3f2a003f00
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [0]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 25) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129905__k13

theorem PEqualNP.Outside.V_meta_129905__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927693164922289920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927693164922289920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129905__k13.upper, PEqualNP.Outside.V_meta_129905__k13.lower⟩
