import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127227__k13_aux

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
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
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

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def tbP (w r : Nat) : Bool := tbMask w (Nat.pow 2 r)
theorem tbP_eq (w r : Nat) : tbP w r = w.testBit r := tbMask_pow2 w r
def pairK (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
theorem pairK_ok {T k m p q : Nat} {l : List Nat} (h : pairK T m p q l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [pairK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans tp
  have ts : bit s (W T) = false := (bit_W s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [bit_W, bit_W]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [bit_W] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chainK (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
theorem chainK_ok {T k m c : Nat} {l : List Nat} (h : chainK T m c l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [chainK, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
def twoKids (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || mem1 z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def notKids (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif mem1 z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def kidsOf (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then twoKids s k m a b (delN b (delN a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => notKids s k m a (delN a s)) else [])
abbrev EntM := List Nat × Nat × Nat
def hintOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => cutState k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then pairK T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => chainK T m c kid
  | none => false
def autoK (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool := CP.any (fun c => pairK T m (c / 64) (c % 64) kid)
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || autoK T CP kid m then checkKids T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH CP ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH CP (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH CP e hs with
    | none => false
    | some hs' => loopM T cuts D CH CP es hs'
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || autoK T CP x.1 x.2.2) = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : (Nat.blt (k + 1) kid.length || autoK T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : hintOKM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact checkKids_ok ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact checkKids_ok ks hs r hc x hx
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || autoK T CP kid m) = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      exact pairK_ok hc n run
  unfold hintOKM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact chainK_ok h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact pairK_ok h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (nth_mem hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [mem1, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact stateCut (hcuts c (nth_mem hn)) hraw nd h n m run

theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem lt64_nb (o : Nat) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (ho : o < 2) : nb o a b < 2 ^ 64 := by
  have : o = 0 ∨ o = 1 := by omega
  rcases this with rfl | rfl
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.or_lt_two_pow ha hb
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH CP e hs = some r) : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKM at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have allk := checkKids_ok _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ kidsOf s k m, (x.1.map W).Nodup → ∀ n, ¬LiveM (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => kid_dead hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, bin_comm2 hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN y (delN x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := delN_map (s64 x hx) s s64'
        have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ kidsOf s k m := by
        unfold kidsOf
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold twoKids
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, map_kept, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]
        congr 1
        exact kept_insert_erase (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases mem_kept hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := delN a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
    have kmem : kid ∈ kidsOf s k m := by
      unfold kidsOf
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold notKids
      dsimp only; rw [not_mem1 hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, map_kept, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact kept_ins (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases mem_kept hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH CP D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state_dead hT hraw hcuts hD hst
      · exact loopM_ok hT hraw hcuts hD es hs' h x hx

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply LiveM.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xff00ff00ff00ff00
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xffffffff00000000
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xffaaffaaffaaffaa
def w8 : Nat := 0xffff0000ffff
def w9 : Nat := 0xffffffffffff0000
def w10 : Nat := 0xffffffffff00ff00
def w11 : Nat := 0xc0c0c0c0c0c0c0c0
def w12 : Nat := 0xffffffffaaaaaaaa
def w13 : Nat := 0xff000000ff00
def w14 : Nat := 0xfc00fc00fc00fc00
def w15 : Nat := 0xffffff00ffffff00
def w16 : Nat := 0xffffffffffaaffaa
def w17 : Nat := 0xcc00cc00cc00cc00
def w18 : Nat := 0xffffffffffffaaaa
def w19 : Nat := 0xf000f000f000f000
def w20 : Nat := 0xffffaaaaffffaaaa
def w21 : Nat := 0xfcfcfcfc00000000
def w22 : Nat := 0xffaa0000ffaa
def w23 : Nat := 0xcccccccc00000000
def w24 : Nat := 0xf0f0f0f000000000
def w25 : Nat := 0xfcfcfcfcfc00fc00
def w26 : Nat := 0xcccccccccccc0000
def w27 : Nat := 0xf0f0f0f0f0f00000
def w28 : Nat := 0xffffccccffff0000
def w29 : Nat := 0xfffff0f0ffff0000
def w30 : Nat := 0xffffffaaffffffaa
def w31 : Nat := 0xfcfcfcfcfcfc0000
def w32 : Nat := 0xcccccccccc00cc00
def w33 : Nat := 0xf0f0f0f0f000f000
def w34 : Nat := 0x3030303ffffffff
def w35 : Nat := 0xf0f0f0fffffffff
def w36 : Nat := 0x33333333ffffffff
def w37 : Nat := 0xcccc0000cccc
def w38 : Nat := 0xf0f00000f0f0
def w39 : Nat := 0x30303030303ffff
def w40 : Nat := 0xfffffcfcffff0000
def w41 : Nat := 0xfcfc0000fcfc
def w42 : Nat := 0xf0f0000ffff
def w43 : Nat := 0x33330000ffff
def w44 : Nat := 0xf0f00000f0f0000
def w45 : Nat := 0x3333000033330000
def w46 : Nat := 0xff00ff0000000000
def w47 : Nat := 0xffccffccffccffcc
def w48 : Nat := 0xf0f00000f0f00000
def w49 : Nat := 0xcccc0000cccc0000
def w50 : Nat := 0xff00cc00ff00cc00
def w51 : Nat := 0xff00f000ff00f000
def w52 : Nat := 0xffffffffffffff00
def w53 : Nat := 0xf0f0f0f0f0fffff
def w54 : Nat := 0x333333333333ffff
def w55 : Nat := 0xfff0fff0fff0fff0
def w56 : Nat := 0xffffffffcccccccc
def w57 : Nat := 0xfffffffff0f0f0f0
def w58 : Nat := 0xffff00000000
def w59 : Nat := 0xffffcc00ffffcc00
def w60 : Nat := 0xfffff000fffff000
def w61 : Nat := 0xffff0000ff00
def w62 : Nat := 0xffffeeeeffffaaaa
def w63 : Nat := 0xfffffafaffffaaaa
def w64 : Nat := 0xfc000000fc00
def w65 : Nat := 0xffff0000ffaa
def w66 : Nat := 0xfcfc0000fcfc0000
def w67 : Nat := 0xffffccccffffcccc
def w68 : Nat := 0xfffff0f0fffff0f0
def w69 : Nat := 0xcc88cc88cc88cc88
def w70 : Nat := 0xf0a0f0a0f0a0f0a0
def w71 : Nat := 0x3030000ffff
def w72 : Nat := 0xc0c0c0c0c0c0c0c
def w73 : Nat := 0x3030303030303030
def w74 : Nat := 0xff00ff00ff000000
def w75 : Nat := 0xffffc0c0ffffc0c0
def w76 : Nat := 0xeeaaeeaaeeaaeeaa
def w77 : Nat := 0xfaaafaaafaaafaaa
def w78 : Nat := 0xaaaaffaaaaaaffaa
def w79 : Nat := 0xff00c000ff00c000
def w80 : Nat := 0xfefefefefefeaaaa
def w81 : Nat := 0x3f3f00003f3f0000
def w82 : Nat := 0x8888aaaa8888aaaa
def w83 : Nat := 0xa0a0aaaaa0a0aaaa
def w84 : Nat := 0xffaaffaaaaaaaaaa
def w85 : Nat := 0xffff0000aaaa
def w86 : Nat := 0xfcfcfc00fcfcfc00
def w87 : Nat := 0xfffffc00fffffc00
def w88 : Nat := 0xfffffefeffffaaaa
def w89 : Nat := 0xcc00cc00cc00cc
def w90 : Nat := 0x3300330033003300
def w91 : Nat := 0xf3f3f0f0f3f3f0f0
def w92 : Nat := 0xcfcfcccccfcfcccc
def w93 : Nat := 0x8888888888888888
def w94 : Nat := 0xa0a0a0a0a0a0a0a0
def w95 : Nat := 0xcccccc00cccccc00
def w96 : Nat := 0xf0f0f000f0f0f000
def w97 : Nat := 0xffffcccc00000000
def w98 : Nat := 0xfffff0f000000000
def w99 : Nat := 0xffffff00ffff0000
def w100 : Nat := 0xcccccccc88888888
def w101 : Nat := 0xeeeeeeeeaaaaaaaa
def w102 : Nat := 0xf0f0f0f0a0a0a0a0
def w103 : Nat := 0xfafafafaaaaaaaaa
def w104 : Nat := 0xf0fffffffff
def w105 : Nat := 0x3333ffffffff
def w106 : Nat := 0xcc000000cc00
def w107 : Nat := 0xf0000000f000
def w108 : Nat := 0xfffffffffc00fc00
def w109 : Nat := 0xff00cc00ff000000
def w110 : Nat := 0xff00f000ff000000
def w111 : Nat := 0xfeaafeaafeaafeaa
def w112 : Nat := 0xfca8fca8fca8fca8
def w113 : Nat := 0xff3fff00ff3fff
def w114 : Nat := 0xfcfcfcfcfcfcfc00
def w115 : Nat := 0xfefefefefeaafeaa

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12601264037412515552
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [32,64,128,512,1024,2048,8192,32768]
def s2_QM : List Nat := [1,2,4,8,16,256,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_4 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (240,3,[0,1],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s3_s_0
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
def s3_QM : List Nat := [1,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (15,3,[0,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s4_s_0
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (170,3,[1,2],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s6_d_2 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 503847896420845310
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(65280,4,[0,1,2],false),(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
  · exact s7_s_3
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s7_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[2,3,0,4,1]]
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := [[w5,w2,0xeeeeeeeeeeeeeeee,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [2]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 1) (nx := s7_x_4) (decHints s7_P 12 [0x5e13e01e13e02432]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1880844493789993498
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (51,3,[0,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16]
def s8_QM : List Nat := [1,4,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [480]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 255583178743088012
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1285,3,[1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(21845,4,[1,3,2],false),(43690,4,[1,2,3],false),(1285,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,128,256,512]
def s9_QM : List Nat := [1,2,16,32,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[2,0,1,3,5,4,6]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w89,w90,w5,w3],[0xf0c0f0c0f0c0f0c,w5,w2,w0],[w5,w2,0xfcf0fcf0fcf0fcf0,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 3 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w89,w5,w2,w3,w0],[w90,w5,w2,w3,w0],[w5,w17,w2,w3,w0],[w5,w2,w3,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 14 [0x50210412312321]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 4 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 16 [0x3643e0224e0222e1,7685]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9487540333386040234
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(65280,4,[1,2,0],true),(43690,4,[3,1,2],true),(3855,3,[0,3,1],false),(13107,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
  · exact s10_s_3
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,7,8,9,15],[0,2,4,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,128,256,512,32768]
def s10_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[1,0,2,4,3]]
set_option maxRecDepth 16384 in
def s10_d_4 : List (List Nat) := [[w5,w2,w3,w6,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [2]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxRecDepth 16384 in
def s10_d_5 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 8 [0x9e124329e0]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 240805871311356842
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (2863311530,5,[4,3,1,2],true) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (983055,4,[0,4,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (3342387,4,[0,4,2],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (808464432,4,[0,4,3],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (858993459,6,[0,4,3,2],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (3435973836,6,[2,0,3,4],false) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (252645135,6,[0,4,3,1],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (2852170240,4,[4,1,2],true) := mkSlice (w := 9) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(2863311530,5,[4,3,1,2],true),(983055,4,[0,4,1],false),(65280,4,[1,2,0],true),(3342387,4,[0,4,2],false),(202116108,4,[0,4,3],false),(808464432,4,[0,4,3],false),(43690,4,[3,1,2],true),(858993459,6,[0,4,3,2],false),(3435973836,6,[2,0,3,4],false),(252645135,6,[0,4,3,1],false),(4042322160,6,[1,0,3,4],false),(2852170240,4,[4,1,2],true),(65535,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
  · exact s11_s_3
  · exact s11_s_4
  · exact s11_s_5
  · exact s11_s_6
  · exact s11_s_7
  · exact s11_s_8
  · exact s11_s_9
  · exact s11_s_10
  · exact s11_s_11
  · exact s11_s_12
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(10,[(1,1,2)]),(10,[(2,1,2)]),(12,[]),(9,[(1,0,1)]),(10,[(1,1,3)]),(9,[(2,0,1)]),(10,[(2,1,3)]),(7,[(2,0,1)]),(8,[(2,1,3)]),(10,[(1,2,3)])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9,15,16,17,18,20,22,24,25],[0,2,4,6,10,11,12,13,14,19,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512,32768,65536,131072,262144,1048576,4194304,16777216,33554432]
def s11_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 22 22 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[11,2,3,6,1,0,14,9,10,18,7,8,20,13,4,17],[5,22,12,15,16,21,19,26,27,24,25,28,29,23]]
set_option maxRecDepth 16384 in
def s11_d_6 : List (List Nat) := [[w5,w2,w3,w0,0xffff5500ffff5500]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 6 [0x5e4de200fe0]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxRecDepth 16384 in
def s11_d_7 : List (List Nat) := [[0xaaaa0000aaaa,w5,w2,w3,w0,w1],[w13,w5,w2,w3,w0,w1],[0xaa00aa00aa00aa,w5,w2,w3,w0,w1],[0x5500550055005500,w5,w2,w3,w0,w1],[0xaa00aa00aa00aa00,w5,w2,w3,w0,w1],[w5,w2,w3,w0,w7,w1],[w5,w2,w3,w0,w1,w20],[w5,w2,w3,w0,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 1) (nx := s11_x_6) (decHints s11_P 223 [0x31e940e31e1b21e3,0x94b5e31ee31e140e,0x114b1e31b11bb4b9,0xe10e00e40e303e39,0xe13e41e217e47e20,0x13b3e08e1de22e30,0x28e1440e2b0e120e,0x42b2b411ce042e02,0x39e45e23e501fe14,0xe3de201fe062e36b,0xe044008e47e21e07,0x42e5225e4de202f,0x2e2447b7b41100fe,0x7546e10b53b2e5a5,0x3de003fe1855b2e5,0x2e31e08b9b9b8b5e,0x2e542e31e03b2e52,0xbab40afe033ae05b,0xb2e1a121124e144a,0x2e17141145e10b13,0xae1815b]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
theorem s11_n_7 : 8 = s11_d_7.length := rfl
set_option maxRecDepth 16384 in
def s11_d_8 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 8) (nx := s11_x_7) (decHints s11_P 40 [0xebdbcb7887a0b0ba,0xa0ba788766b0c6fb,0x6678687876a0b60b,404508]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_x_8 := toC16 s11_d_8
set_option maxRecDepth 16384 in
theorem s11_n_8 : 1 = s11_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def stop_T : Nat := 217231624763342762
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,1,2,5,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,9,[3,1,2,5,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,32,33,40,41,46,47,48,49,56,57],[0,2,4,6,26,27,28,29,30,31,34,35,36,37,38,39,42,43,44,45,50,51,52,53,54,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,4294967296,8589934592,1099511627776,2199023255552,70368744177664,140737488355328,281474976710656,562949953421312,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,4,16,64,67108864,134217728,268435456,536870912,1073741824,2147483648,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,4398046511104,8796093022208,17592186044416,35184372088832,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [200672]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s12_T : Nat := 17732914946965502
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(1431655765,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s12_s_0
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21],[0,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152]
def s12_QM : List Nat := [1,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_6 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [135136]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
theorem s12_n_6 : 1 = s12_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 4399128843886844
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(858993459,6,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s13_s_0
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,13,15,16,17,18,19],[0,1,8,9,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,8192,32768,65536,131072,262144,524288]
def s13_QM : List Nat := [1,2,256,512,1024,2048,4096,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [143328]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
theorem s13_n_6 : 1 = s13_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 1080317444951510782
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(13107,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s14_QM : List Nat := [1,256,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_3 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 4484830621331182
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (16711935,4,[0,1,4,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(16711935,4,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s15_s_0
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19],[0,4,8,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288]
def s15_QM : List Nat := [1,16,256,4096,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_4 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 4485090715960753726
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (85,3,[1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s16_s_0
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32]
def s16_QM : List Nat := [1,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [480]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 274160810678158286
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s17_s_0
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,128,256,512]
def s17_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 2929636260306233512
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s18_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s18_s_0
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,2048,8192]
def s18_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9870352142957185274
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s19_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_3 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9476699148733644714
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (4278255360,5,[4,1,2,0],true) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (858993459,4,[0,3,4,2],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (252645135,4,[0,3,4,1],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (16711680,4,[1,2,0],true) := mkSlice (w := 16) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (11141120,3,[1,2],true) := mkSlice (w := 17) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (84215045,3,[3,4,1],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (286331153,3,[3,4,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (983055,3,[0,4,1],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (4278190080,4,[1,2,0],true) := mkSlice (w := 24) s20_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(4278255360,5,[4,1,2,0],true),(858993459,4,[0,3,4,2],false),(3435973836,4,[0,2,3,4],false),(252645135,4,[0,3,4,1],false),(4042322160,4,[0,1,3,4],false),(16711680,4,[1,2,0],true),(11141120,3,[1,2],true),(84215045,3,[3,4,1],false),(3342387,3,[0,4,2],false),(286331153,3,[3,4,2],false),(16711935,6,[0,1,2,4],false),(983055,3,[0,4,1],false),(4278190080,4,[1,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
  · exact s20_s_6
  · exact s20_s_7
  · exact s20_s_8
  · exact s20_s_9
  · exact s20_s_10
  · exact s20_s_11
  · exact s20_s_12
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(0,1,3)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(7,[]),(8,[]),(9,[]),(10,[]),(10,[(1,1,2)]),(11,[]),(12,[]),(12,[(0,0,2)]),(12,[(0,1,2)])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,23,24,25,31],[0,2,4,6,18,19,20,21,22,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,8388608,16777216,33554432,2147483648]
def s20_QM : List Nat := [1,4,16,64,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 20 20 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[7,11,13,17,5,3,2,6,0,12,14,16,20,21,15,24],[25,23,22,10,26,27,28,29,30,4,31,33,32,34,35,36],[37,9,19,18,1,52,48,39,41,40,50,47,43,45,44,8],[46,49,42,51,38,53]]
set_option maxRecDepth 16384 in
def s20_d_3 : List (List Nat) := [[w5,w11,w66,w15],[w81,w5,w66,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
theorem s20_n_3 : 2 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
def s20_d_4 : List (List Nat) := [[w5,w11,w6,w1,w15],[w81,w5,w6,w0,w1],[w82,w3,w91,w0,w1],[w83,w2,w92,w0,w1],[w5,w11,w66,w0,w1],[w5,w2,w3,w66,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 7 [0x1b1b2b92b11b]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
theorem s20_n_4 : 6 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
def s20_d_5 : List (List Nat) := [[w44,w5,w2,w48,w0],[w45,w5,w49,w3,w0],[w72,w45,w5,w3,w0,w1],[w72,w5,w2,w48,w0,w1],[w72,w5,w2,w3,w1,w15],[w44,w73,w5,w2,w0,w1],[w44,w5,w11,w2,w0,w1],[w73,w5,w49,w3,w0,w1],[w73,w5,w2,w3,w1,w15],[w45,w5,w11,w3,w0,w1],[w93,w2,w3,w7,w1],[w94,w2,w3,w7,w1],[w5,w11,w2,w3,w1,w15],[w5,w11,w6,w0,w1],[w5,w49,w3,w6,w0,w1],[w5,w2,w48,w6,w0,w1],[w5,w2,w3,w6,w7,w1],[w5,w2,w3,w6,w1,w15],[0xc0ccccc0c0ccccc,w5,w2,w48,w0,w1],[w44,w83,w2,w0,w1],[w44,w5,0xc0c0ccccc0c0cccc,w2,w0,w1],[w44,w5,w2,w92,w0,w1],[0x3030f0f03030f0f0,w5,w49,w3,w0,w1],[w45,w82,w3,w0,w1],[w45,w5,0xc0c0f0f0c0c0f0f0,w3,w0,w1],[w45,w5,w3,w91,w0,w1],[w81,w5,w2,w3,w0,w1],[w82,w2,w3,w0,w1],[w83,w2,w3,w0,w1],[w5,w49,w3,0xfcfcf0f0fcfcf0f0,w0,w1],[w5,w2,0xcfcf0000cfcf0000,w3,w0,w1],[w5,w2,w48,0xfcfcccccfcfccccc,w0,w1],[w5,w2,w3,0xf3f30000f3f30000,w0,w1],[w5,w2,w3,w66,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 6) (nx := s20_x_4) (decHints s20_P 120 [0x5500e5110e0330e4,0xe0110e8b44111e2,0x20e06c6c0e23e011,0x4b2b642e11b2e00e,0x5b1b102216691b4,0xb42e07c7c1e46b0e,0x52e08c8c1e57b006,0x3e19162b0800107b,0x9c9c5062e04e23e0,0x840504b084060110,1456]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
theorem s20_n_5 : 34 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
def s20_d_6 : List (List Nat) := [[0xa0a0a0a0a0a0a0a,w5,w2,w3,w0,w1],[w72,w5,w2,w3,w0,w1],[w44,w5,w2,w3,w0,w1],[w44,w5,w2,w0,w1],[0x2222222222222222,w5,w2,w3,w0,w1],[w73,w5,w2,w3,w0,w1],[w45,w5,w2,w3,w0,w1],[w45,w5,w3,w0,w1],[w93,w5,w2,w3,w0,w1],[w94,w5,w2,w3,w0,w1],[w5,w11,w2,w3,w0,w1],[w5,w49,w2,w3,w0,w1],[w5,w49,w3,w0,w1],[w5,w2,w48,w3,w0,w1],[w5,w2,w48,w0,w1],[w5,w2,w3,w6,w0,w1],[w5,w2,w3,w7,w1],[w5,w2,w3,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 34) (nx := s20_x_5) (decHints s20_P 325 [0x23e14e00e80e44e2,0xc001e9444e22e00e,0xe094b46b7b614e2a,0x10e04e36556bc042,0xb013e05b449b3e01,0x2e3ec4dc4cc7e01,0x2e1550e10dfe01b0,0xe0110e00e14e00e8,0xe1fc773e0b552e13,0x2e00bbb5b15ab163,0x1e30b0b440e50d05,0xe057b5cb3e0660e0,0x3d52d51d9e02b061,0x60e10dfe02b002e3,0xb4d0e16e00e82e16,0xeeb4e23e0111e0d,0x21e0fb00e16e00e8,0xd001e9116e22e00e,0x91c9b1cb0e60c165,0xe088990b0b44ae2,0x2b064e0ab62c655,0xb772e37d66d604fe,0x16b3c11658e1ee72,0x1b014e0440e06e3,0xbe30b0b9d8d102fe,0xc0440e2114e01b00,0xc6652c1e50c163b4,0x3b5c400ad1e3b43,0x124c1ae0fb2e0db,0x9fe0bb4b5c1c1afe,0]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
theorem s20_n_6 : 18 = s20_d_6.length := rfl
set_option maxRecDepth 16384 in
def s20_d_7 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 18) (nx := s20_x_6) (decHints s20_P 39 [0x4c0e01b0cb04b0bb,0xea5b2b3cdb1e00ea,0xc1eaab9b001cfb1,0xea5c006b7b002c]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 16384 in
theorem s20_n_7 : 1 = s20_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 264027556895392682
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,128,256,512]
def s21_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 13617967166949997820
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s22_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768]
def s22_QM : List Nat := [1,2,256,512,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2784]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12442509728149187756
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,128]
def s23_QM : List Nat := [1,2,16,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 15 4 4 16 4369 65535 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s23_d_2 : List (List Nat) := [[w5,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
set_option maxRecDepth 16384 in
theorem s23_n_2 : 1 = s23_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 3 := lowSearch s23_B s23_l_2 (by decide +kernel)

def s24_T : Nat := 12460593756672683008
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3435973836,5,[0,3,4,2],false) := mkSlice (w := 2) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1431655765,5,[1,3,4,2],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (4278190080,3,[0,1,2],false) := mkSlice (w := 24) s24_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(4042322160,5,[0,1,3,4],false),(3435973836,5,[0,3,4,2],false),(1431655765,5,[1,3,4,2],false),(4278190080,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[10,11,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,3,4,5,6,7,8,9,12,16,17,20,24,25,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[2,1,0,3]]
set_option maxRecDepth 16384 in
def s24_d_6 : List (List Nat) := [[w5,w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 11 [0x1e35e29e15e026e0]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 16384 in
theorem s24_n_6 : 1 = s24_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 4539134736135503614
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s25_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s25_s_0
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s25_QM : List Nat := [1,256,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s25_d_4 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
theorem s25_n_4 : 1 = s25_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 12460524401540771052
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,16,256,512,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_3 : List (List Nat) := [[w5,w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def cap_T : Nat := 217231624763342762
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,1,2,5,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,3,4,5,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (6124988953138320640,5,[4,5,1,2],true) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,3,4,5,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[1,0,3,5,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (71777214294589695,5,[0,4,1,2,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (13889313184910721216,5,[0,3,5,4],false) := mkSlice (w := 6) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (281470681808895,8,[3,1,2,0,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (23925738098196565,4,[4,1,2,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (12297829379609722880,5,[4,1,2,3],true) := mkSlice (w := 33) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (64424509455,3,[0,5,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,5,3,1,2],true) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (1407396358717445,3,[4,5,1],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (252645135,5,[0,3,4,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,5,3,2],true) := mkSlice (w := 3) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,0,3,5,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (14355442858917939,4,[0,4,5,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (219043332147,3,[0,5,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_20 : SliceProp true stop_R stop_T (4785147619639313,3,[4,5,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_21 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_22 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,5,3,1],true) := mkSlice (w := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_23 : SliceProp true stop_R stop_T (93458488382720,4,[5,1,2],true) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_24 : SliceProp true stop_R stop_T (6124988951712235520,4,[4,1,2],true) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_25 : SliceProp true stop_R stop_T (187647121162240,4,[1,2,3],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_26 : SliceProp true stop_R stop_T (93823560581120,4,[1,2,3],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_27 : SliceProp true stop_R stop_T (93458488360960,3,[1,2],true) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_28 : SliceProp true stop_R stop_T (93823560602965,6,[3,1,2,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_29 : SliceProp true stop_R stop_T (858993459,5,[0,3,4,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_30 : SliceProp true stop_R stop_T (84215045,4,[3,4,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_31 : SliceProp true stop_R stop_T (269488144,3,[3,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_32 : SliceProp true stop_R stop_T (264913582878960,4,[3,1,0,5],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_33 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,5,1,2],true) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_34 : SliceProp true stop_R stop_T (1229782938247303441,6,[3,4,5,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_35 : SliceProp true stop_R stop_T (186916976765440,4,[5,1,2],true) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_36 : SliceProp true stop_R stop_T (361700864190383365,6,[3,4,5,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(6148914691236517205,9,[3,1,2,5,4],false),(1085102592571150095,7,[0,3,4,5,1],false),(6124988953138320640,5,[4,5,1,2],true),(3689348814741910323,7,[0,3,4,5,2],false),(17361641481138401520,7,[1,0,3,5,4],false),(71777214294589695,5,[0,4,1,2,5],false),(13889313184910721216,5,[0,3,5,4],false),(281470681808895,8,[3,1,2,0,5],false),(3233857728,4,[0,3,4],false),(23925738098196565,4,[4,1,2,5],false),(12297829379609722880,5,[4,1,2,3],true),(64424509455,3,[0,5,1],false),(12297829382473034410,7,[4,5,3,1,2],true),(1407396358717445,3,[4,5,1],false),(252645135,5,[0,3,4,1],false),(808464432,4,[0,3,4],false),(9838263505978427528,4,[4,5,3,2],true),(14757395258967641292,7,[2,0,3,5,4],false),(14355442858917939,4,[0,4,5,2],false),(219043332147,3,[0,5,2],false),(4785147619639313,3,[4,5,2],false),(202116108,4,[0,3,4],false),(11574427654092267680,4,[4,5,3,1],true),(93458488382720,4,[5,1,2],true),(6124988951712235520,4,[4,1,2],true),(187647121162240,4,[1,2,3],true),(93823560581120,4,[1,2,3],true),(93458488360960,3,[1,2],true),(93823560602965,6,[3,1,2,5],false),(858993459,5,[0,3,4,2],false),(84215045,4,[3,4,1],false),(269488144,3,[3,4],false),(264913582878960,4,[3,1,0,5],false),(12249977906276641280,5,[4,5,1,2],true),(1229782938247303441,6,[3,4,5,2],false),(186916976765440,4,[5,1,2],true),(361700864190383365,6,[3,4,5,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
  · exact cap_s_20
  · exact cap_s_21
  · exact cap_s_22
  · exact cap_s_23
  · exact cap_s_24
  · exact cap_s_25
  · exact cap_s_26
  · exact cap_s_27
  · exact cap_s_28
  · exact cap_s_29
  · exact cap_s_30
  · exact cap_s_31
  · exact cap_s_32
  · exact cap_s_33
  · exact cap_s_34
  · exact cap_s_35
  · exact cap_s_36
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(3,[(1,0,1)]),(4,[(1,1,2),(1,0,4)]),(5,[(1,2,3)]),(6,[(1,0,1)]),(7,[(1,0,3),(1,1,2),(0,0,1),(0,2,7)]),(8,[(1,0,1)]),(7,[(1,0,3),(1,1,2),(0,1,2)]),(9,[(1,1,2)]),(5,[]),(7,[(1,0,3),(0,0,1),(0,2,6)]),(7,[(1,0,3),(0,1,2)]),(9,[]),(10,[]),(4,[(1,1,2)]),(11,[]),(1,[(1,0,1),(1,1,3)]),(1,[(1,0,1),(1,1,3),(0,4,6)]),(12,[(0,3,4),(1,3,4)]),(1,[(1,0,1),(1,3,5)]),(1,[(1,0,1),(1,2,3)]),(13,[]),(12,[(0,3,4)]),(3,[(1,0,1),(1,2,5)]),(3,[(1,0,1),(3,2,5)]),(14,[(0,1,3),(1,0,1)]),(15,[(1,0,1)]),(16,[]),(17,[(1,1,2)]),(7,[(0,1,4),(1,0,3)]),(14,[(1,0,1)]),(18,[]),(19,[]),(20,[]),(21,[(1,0,1)]),(22,[]),(7,[(1,1,2),(1,0,3)]),(7,[(0,0,1),(1,0,3),(1,4,6)]),(4,[(1,1,2),(3,4,5)]),(23,[]),(7,[(0,0,1),(1,0,3)]),(24,[]),(12,[]),(7,[(1,0,3)]),(25,[(0,0,2)]),(26,[]),(25,[]),(7,[(0,0,2),(1,0,3)]),(25,[(0,1,2)]),(17,[(1,1,2),(3,4,5)]),(27,[]),(1,[(1,0,2)]),(7,[(0,1,2)]),(3,[(1,0,2)]),(7,[(0,1,2),(1,1,2)]),(4,[(1,1,4)]),(1,[(1,0,2),(1,1,3)]),(28,[(0,1,2),(1,1,2)]),(1,[(1,0,2),(1,3,5)]),(7,[(0,1,2),(1,1,2),(1,3,4)]),(28,[(0,1,2)]),(7,[(0,1,2),(1,3,4)]),(29,[(1,0,2)]),(15,[(1,0,2)]),(7,[(1,1,2)]),(7,[(0,1,4),(1,1,2)]),(14,[(1,0,2)]),(21,[(1,0,2)]),(7,[(0,2,4),(1,1,2)]),(7,[(1,1,2),(0,4,5)]),(7,[(1,3,4),(1,1,2),(0,4,6)]),(28,[(1,1,2)]),(7,[(1,1,2),(1,3,4)]),(7,[(0,0,1)]),(7,[]),(28,[]),(7,[(0,1,4)]),(17,[(1,1,4)]),(7,[(0,0,2)]),(7,[(0,2,4)]),(7,[(1,3,4)]),(1,[(1,0,3)]),(8,[]),(30,[]),(15,[]),(21,[]),(31,[]),(0,[(0,1,2)]),(1,[]),(0,[(0,1,2),(1,4,5)]),(0,[(1,1,2),(0,1,2),(1,4,6)]),(3,[]),(0,[(0,1,2),(1,1,2)]),(4,[]),(7,[(0,1,2),(1,1,2),(0,4,6)]),(0,[(1,1,2)]),(17,[]),(0,[(0,0,2),(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(4,[(1,2,4)]),(32,[]),(0,[(2,2,4),(1,1,2)]),(0,[(1,1,2),(3,4,5)]),(4,[(2,2,4)]),(33,[]),(34,[]),(35,[]),(0,[(1,1,4)]),(0,[(1,1,4),(0,0,5)]),(36,[]),(0,[(1,2,4)]),(0,[(1,2,4),(0,0,5)]),(17,[(1,2,4)]),(17,[(2,2,4)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CP : List Nat := [1243,64,1629,3053,1397,3071,747,1024,3122,2986,3047,454,512,2084,2048,1562,1373,877,861,1202,2147,3189,731,1414,3006,1564,739,1527,3051,2988,2982,812]
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [11318913,16444040,6917264,6917392,16444033,16443552,11200672,11724960,11056769,16443521,16705665,11052673,11589377,11052688,11318928,10252688,9179152,9990544,11056784,11589392,11319056,9187470,13448846,13182606,16443808,7964306,16709825,6858912,6896784,8055432,6863496,6919956,13307152,15435521,9312577,7444114,13831312,16443649,15959681,9836737,6848513,7272903,8055434,8054944,11467207,14346890,9179144,7082016,16444042,11200903,8917008,6819872,11200967,11042817,8917000,13448840,13172737,6891680,15395011,15395009,15394976,16443680,16443152,16443024,16443536,11200800,11467073,16443713,16444168,16443664,6892720,7360800,15919264,15919392,9703440,11991233,16443585,11851536,9441296,6828192,7424288,16705696,9312416,9187457,9187472,11318920,11052680,8925328,11585296,9312544,9720065,9720080,11851528,11585288,9457936,7090312,11056776,7622920,16443528,7956240,11176096,6828161,9187488,15435408,7956112,11176224,7360769,9720096,15435536,16709792,13182616,13448856,10252686,14346400,7125185,7090336,7622944,7157953,16447681,7125640,16709953,6915860,7182100,13307156,15435540,16443156,16443668,15435528,7895169,11200833,7440018,7706258,13831314,15959698,16443026,16443538,15959688,7895297,11724993,16710087,16709827,13182600,8321219,14612675,10152584,11725450,11201292,9836739,9312581,13182602,7706819,7182661,8054920,10152586,14346376,7440010,6915852,7796931,7272773,11991235,11467077,15661251,15395464,16443587,10414728,16447683,16443523,7092384,16443847,16443783,16443724,16443660,16444172,16443717,11200837,9043969,16443594,16443530,11724995,10414730,8945665,9570435,9046277,6830240,13448842,16443653,7440003,6915845,11724931,11200773,15919299,15919235,11567105,15395271,11053216,9187464,11176080,16705672,11175568,7957776,9720072,11176208,9221776,8955536,11175696,7957648,9195792,7960336,8925320,11176065,9992449,8925313,7181968,7960208,9457928,11176193,9992321,9457921,7182096,7923872,7956640,16447648,16447809,8157313,7924000,7391520,7956768,8157441,8321479,14612935,8055052,16709957,8054922,8055564,16444072,14346508,14346378,14612805,14347020,15395596,16185669,15919752,15919754,15661511,16447943,16447813,11700384,15435400,15959816,7125187,8321349,14346888,16444041,16443617]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[15,2,17,8,41,4447,43,1,84,4508,47,3,28,34,86,4458],[52,4322,4504,11,85,32,13,4443,14,29,16,4490,6,44,4519,4614],[4455,33,31,46,87,48,45,4326,0,36,4333,4451,30,4734,4643,4492],[4615,4330,4,90,4605,4375,4675,9,83,4608,76,4551,4456,66,4627,93],[37,4526,4676,23,53,4666,4365,4533,4688,38,4460,4669,4371,64,4367,81],[78,4601,4516,22,4503,4737,55,4517,71,4523,4582,35,95,4510,4673,21],[88,18,56,4594,65,82,4611,4318,4378,70,67,4468,4530,4642,50,4401],[4335,54,4587,5,4331,4357,4540,4560,4621,4249,4502,4518,24,4553,4354,20],[4489,4748,4438,2428,4668,4408,60,1973,98,73,4603,4610,77,75,80,69],[4386,4529,4563,4572,4584,4393,4398,4461,4469,4482,4246,39,4480,4536,4344,4499],[4562,116,4242,130,4442,4368,1524,1612,1532,4581,125,123,134,132,74,167],[4542,4687,121,126,124,127,131,133,3345,4324,25,4317,209,4483,4485,108],[4555,4607,4238,118,120,122,135,4281,12,168,163,170,204,208,212,4373],[3344,2034,921,892,923,890,1593,106,119,10,129,68,4377,4391,4325,137],[139,162,166,169,171,164,196,195,191,192,193,207,214,210,211,220],[4498,107,1585,4241,4233,128,72,4385,4404,289,143,142,145,140,172,165],[174,175,177,61,4428,1407,194,198,200,203,57]]
set_option maxRecDepth 16384 in
def cap_d_5 : List EntM := [([w13,w5,w11,w25,w9],4,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_5 : LevelM cap_T cap_d_5 := loopM_ok (cuts := cap_cuts) (D := []) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok (LevelM_nil cap_T) cap_d_5 (decHints cap_H 0 []) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6_0 : List EntM := [([w64,w5,w2,w3,w10,w9],5,1),([w13,w5,w11,w25,w1,w4],5,1),([w13,w5,w11,w6,w10,w9],5,1),([w13,w5,w2,w3,w25,w9],5,1),([w13,w5,w2,w3,w40,w10],5,1),([w22,w11,w6,w0,w4,w9],5,1),([w22,w2,w3,w14,w4,w9],5,1),([w22,w2,w3,w21,w0,w9],5,1),([w22,w2,w3,w0,w40,w4],5,1),([w22,w2,w6,w0,w29,w4],5,1),([w22,w3,w6,w0,w28,w4],5,1),([w65,w11,w6,w0,w1,w4],5,1),([w65,w2,w3,w14,w1,w4],5,1),([w65,w2,w3,w21,w0,w1],5,1),([w8,w5,w11,w25,w0,w9],5,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM cap_T cap_d_6_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_0 (decHints cap_H 7 [0x6f66f1b66f5701ef,0x66f3b6]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6_1 : List EntM := [([w8,w11,w31,w0,w4,w18],5,1),([w39,w5,w11,w0,w1,w10],5,1),([w39,w11,w80,w0,w1,w4],5,1),([w39,w11,w0,w7,w1,w4],5,1),([w39,w11,w0,w1,w4,w18],5,1),([0x3030303ffaaffaa,w2,w3,w0,w1,w10],5,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM cap_T cap_d_6_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_1 (decHints cap_H 11 [0xf3d6df3b396df92f,0xf6701ef396df396d,0xf9a5df7701ef715d,552990]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6 : List EntM := (cap_d_6_0 ++ cap_d_6_1)
set_option maxRecDepth 16384 in
theorem cap_l_6 : LevelM cap_T cap_d_6 := (LevelM_append cap_l_6_0 cap_l_6_1)
set_option maxRecDepth 16384 in
def cap_d_7_0 : List EntM := [([w71,w5,w2,w3,w0,w1,w10],6,1),([w71,w2,w3,w0,w7,w1,w4],6,1),([w71,w2,w3,w0,w1,w88,w4],6,1),([w42,w2,w6,w0,w7,w1,w4],6,1),([w42,w2,w6,w0,w1,w63,w4],6,1),([w43,w3,w6,w0,w7,w1,w4],6,1),([w43,w3,w6,w0,w1,w62,w4],6,1),([w64,w5,w2,w3,w0,w4,w9],6,1),([w64,w5,w2,w3,w1,w4,w10],6,1),([w64,w2,w3,w0,w1,w4,w12],6,1),([0xfcfc0000fc00,w5,w2,w3,w0,w1,w4],6,1),([w41,w5,w2,w3,w0,w10,w9],6,1),([w41,0xaaaafeaaaaaafeaa,w2,w3,w0,w1,w4],6,1),([w41,w2,w3,w0,w7,w4,w9],6,1),([w41,w2,w3,w0,w1,w4,w16],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM cap_T cap_d_7_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_0 (decHints cap_H 21 [0x8fde8df78fd801ef,0xacdfdacdff801ef7,0xacdfbacdf0901efd,0x76f66f9bf66f8bfb,0xf66f9bf3901ef8bf,0xe4901e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_1 : List EntM := [([w41,w2,w3,w0,w4,w9,w18],6,1),([w13,w5,w11,w2,w3,w10,w9],6,1),([w13,w5,w11,w6,w0,w4,w9],6,1),([w13,w5,w11,w6,w1,w4,w10],6,1),([w13,w5,w2,w3,w14,w4,w9],6,1),([w13,w5,w2,w3,w21,w0,w9],6,1),([w13,w5,w2,w3,w21,w1,w10],6,1),([w13,w5,w2,w3,w25,w1,w4],6,1),([w13,w5,w2,w3,w6,w10,w9],6,1),([w13,w5,w2,w3,w0,w40,w4],6,1),([w13,w5,w2,w6,w0,w29,w4],6,1),([w13,w5,w3,w6,w0,w28,w4],6,1),([w13,w11,w6,w0,w1,w4,w12],6,1),([w13,w2,w3,w14,w1,w4,w12],6,1),([w13,w2,w3,w21,w0,w1,w12],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM cap_T cap_d_7_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_1 (decHints cap_H 38 [0x1f88f1b8bf5901ef,0xdf9bf62f88f8bf8,0x9bf48bf68bf88f57,0x1bd9f570df9bf98f,0x8f8bfd9f88f66fec,0xbf76f3badf1bab29,0x8bf76f8bf76f76f8]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_2 : List EntM := [([w22,w11,w2,w3,w0,w4,w9],6,1),([w22,w11,w6,w0,w1,w4],6,1),([w22,w23,w3,w6,w0,w1,w4],6,1),([w22,w2,w24,w6,w0,w1,w4],6,1),([w22,w2,w3,w14,w1,w4],6,1),([w22,w2,w3,w21,w0,w1,w4],6,1),([w22,w2,w3,w6,w0,w4,w9],6,1),([w22,w2,w3,w0,w28,w4],6,1),([w22,w2,w3,w0,w29,w4],6,1),([w61,w5,w11,w6,w0,w1,w4],6,1),([w61,w5,w2,w3,w14,w1,w4],6,1),([w61,w5,w2,w3,w21,w0,w1],6,1),([w65,w11,w2,w3,w0,w1,w4],6,1),([w65,w2,w3,w6,w0,w1,w4],6,1),([w8,w5,w11,w25,w0,w1,w4],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM cap_T cap_d_7_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_2 (decHints cap_H 66 [0xf78ff5f78fe9f77f,0x277ff5f22cde9f76,0xf5f78f2f6f22b87f,0xfa8ff5f22b76f78f,0x8f77f07f97f76f76,0xdf87ff5f02f07fa,0xff5f80fbbf5f2ba1,0x73901efbbf5f22f6,0x1ef9bf3901ef9bf,0x9fabfa7fa7f9bf39,0x1ef8570df3b78ff,0x86ff5f8901ef79]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_3 : List EntM := [([w8,w5,w11,w31,w0,w4,w9],6,1),([w8,w5,w11,w6,w0,w10,w9],6,1),([w8,w5,w2,w3,w14,w10,w9],6,1),([w8,w5,w2,w3,w25,w0,w9],6,1),([w8,w5,w2,w3,w0,w40,w10],6,1),([w8,w11,w6,w0,w7,w4,w9],6,1),([w8,w11,w6,w0,w1,w4,w16],6,1),([w8,w11,w6,w0,w4,w9,w18],6,1),([w8,w2,w3,w14,w7,w4,w9],6,1),([w8,w2,w3,w14,w1,w4,w16],6,1),([w8,w2,w3,w21,w0,w7,w9],6,1),([w8,w2,w3,w21,w0,w1,w16],6,1),([w8,w2,w3,w21,w0,w9,w18],6,1),([w8,w2,w3,w31,w0,w4,w18],6,1),([w8,w2,w3,w0,w7,w40,w4],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM cap_T cap_d_7_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_3 (decHints cap_H 51 [0xf9b88f9be3fb7f3b,0xf9c3b66fe3fe3f86,0x3f77f81f98f86fd9,0x1efa7f42ff5f0ee,0xb901ef9b21ff5fa9,0xbff5f0ee3fa8fb7f,0xf5ff9ff5f07ff5fa,0x2fb901efc901ef9b,0x1efc901efb7f45f9,0xee3f97fb901efb90,62960]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_4 : List EntM := [([w8,w2,w3,w0,w40,w88,w4],6,1),([w8,w2,w6,w0,w7,w29,w4],6,1),([w8,w2,w6,w0,w29,w63,w4],6,1),([w8,w3,w6,w0,w7,w28,w4],6,1),([w8,w3,w6,w0,w28,w62,w4],6,1),([w113,w5,w6,w0,w1,w4],6,1),([w39,w5,w11,w31,w0,w1,w4],6,1),([w39,w5,w11,w0,w1,w4],6,1),([w39,w5,w11,w0,w1,w4,w9],6,1),([w39,w5,w26,w27,w0,w1,w4],6,1),([w39,w5,w2,w3,w0,w1,w10],6,1),([w39,w2,w3,w80,w0,w1,w4],6,1),([w39,w2,w3,w0,w7,w1,w4],6,1),([w39,w2,w3,w0,w1,w4,w18],6,1),([w34,w5,w2,w3,w0,w1,w52],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM cap_T cap_d_7_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_4 (decHints cap_H 70 [0x1bb901efc901ef9b,0x1ef9b21f0ee3ff6f,0xaf0ee3f87fab2d90,0xf883f2bb901ef9b0,0x383f7f801efe901e,0xf901ef83ff901ef8,0x8f80a01efb03df82,0x852f3bc7f1a01ef7,0xdf17f7a6df2a01ef,0x7a6df27f883b8060,0xb25df3bb8f3a01ef,0xf78f9c3b27f3b78f,0xef17f78fd801efc7,0x61dfb25dfb8fa801,3772]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_5 : List EntM := [([w34,w5,w2,w3,w1,w15,w10],6,1),([w34,w2,w3,w0,w7,w1,w10],6,1),([w34,w2,w3,w0,w7,w1,w9],6,1),([w34,w2,w3,w0,w1,w20,w10],6,1),([w34,w2,w3,w0,w1,w15,w12],6,1),([w34,w2,w3,w0,w1,w30,w4],6,1),([w34,w2,w3,w0,w1,w10,w16],6,1),([w34,w2,w3,w0,w1,w16],6,1),([w34,w2,w3,w0,w1,w9,w18],6,1),([w34,w2,w3,w0,w1,w18],6,1),([w53,w5,w26,w31,w0,w1,w4],6,1),([0xf0f0f0fffaaffaa,w2,w3,w0,w1,w4],6,1),([w35,w2,w14,w7,w1,w4],6,1),([w35,w2,w6,w0,w1,w30,w4],6,1),([w54,w5,w27,w31,w0,w1,w4],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM cap_T cap_d_7_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_5 (decHints cap_H 65 [0xb3ab1b4a01efab1b,0x1bb61dfeb0af21fe,0xdfeb78febf3cdfab,0x1ef3abab1b1b880,0x1efebebab1b1b5a,0xa01ef21f0af21f6a,0xebbbfeb0afeb21f7,0xa76f9a01ef8a01ef,0xefdb5df376fdb5df,0x1efdb5df42f9a01,0x75dfb61dfb62dfaa,0x1ef323ba01ef7d3b,0xca01ef22f80]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_6 : List EntM := [([0x33333333ffaaffaa,w2,w3,w0,w1,w4],6,1),([w36,w3,w14,w7,w1,w4],6,1),([w36,w3,w6,w0,w1,w30,w4],6,1),([w5,w11,w25,w0,w1,w9],5,2),([w5,w11,w25,w1,w15,w4],5,2),([w5,w11,w31,w0,w1,w10],5,2),([w5,w11,w114,w0,w1,w4],5,2),([w11,w25,w115,w0,w1,w4],5,2),([w11,w25,w0,w7,w1,w4],5,2),([w11,w25,w0,w1,w20,w4],5,2),([w11,w25,w0,w1,w4,w16],5,2),([w11,w31,w80,w0,w1,w4],5,2),([w11,w31,w0,w7,w1,w4],5,2),([w11,w31,w0,w1,w4,w18],5,2),([w6,w79,w7,w1,w4],5,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_6 : LevelM cap_T cap_d_7_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_6 (decHints cap_H 99 [0x76faea01efda01ef,0x3fa01ef1bda01ef3,0x1ef32b30b01ef1c,0x1ef1b01ef7c2b09,0x6f3b01ef3b01ef2b,0x1ef1b01ef4b01ef8,0x1eff5f6b01ef5b0,0x1b01ef3b8b01ef7b,0xf6a01ef27f2b01ef,0xef1b01ef4b01efe3,0x1efe3fc8fc8f5b01,0xef0ec8fab01ef8b0,0xf310dfcb01efbb01,0x1efe3f0ec8fdb01e,0xfc8fc8f5b01efcb0,0xb01efeb01ef7901e,0xfc8fab01efb10dfc,0x6f4a01efbb01efc8,0x1ef76fc7fab01ef7,0xfcb01efbb01effb0,0xef0c01ef17fdb01e,0x5dfcb01efe3f1c01,0xb01efb8fab01efb2,0x83f76f2c01efb7ff,0xf3c01ef3700df83f,0xeff901ef83f3c01e,0xf700df4c01ef4c01,0x5c01ef5c01efe3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := ((cap_d_7_0 ++ (cap_d_7_1 ++ cap_d_7_2)) ++ ((cap_d_7_3 ++ cap_d_7_4) ++ (cap_d_7_5 ++ cap_d_7_6)))
set_option maxRecDepth 16384 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := (LevelM_append (LevelM_append cap_l_7_0 (LevelM_append cap_l_7_1 cap_l_7_2)) (LevelM_append (LevelM_append cap_l_7_3 cap_l_7_4) (LevelM_append cap_l_7_5 cap_l_7_6)))
set_option maxRecDepth 16384 in
def cap_d_8_0 : List EntM := [([w71,w5,w2,w3,w0,w1,w40,w4],7,1),([w71,w5,w2,w3,w0,w1,w4],7,1),([w42,w5,w2,w6,w0,w1,w29,w4],7,1),([w42,w5,w2,w6,w0,w1,w4],7,1),([w42,w2,w3,w0,w7,w1,w4],7,1),([w42,w2,w3,w0,w1,w29,w4,w12],7,1),([w42,w2,w3,w0,w1,w63,w4],7,1),([w42,w2,w3,w0,w1,w4,w12],7,1),([w104,w2,w3,w0,w7,w1,w4],7,1),([w43,w5,w3,w6,w0,w1,w28,w4],7,1),([w43,w5,w3,w6,w0,w1,w4],7,1),([w43,w2,w3,w0,w7,w1,w4],7,1),([w43,w2,w3,w0,w1,w28,w4,w12],7,1),([w43,w2,w3,w0,w1,w62,w4],7,1),([w43,w2,w3,w0,w1,w4,w12],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_0 (decHints cap_H 268 [0xb9b3b88f3d2f6b6b,0x6b86b7f01ef6b6b9,0x1ef33c2f6bd2f86b,0xef8d1f570df6b7f0,0xd111efc111efb111,0xf70e1afc111ef66f,0x11ef52f210ddf298,0x3e01ef2e111ef2e1,0x8e2fd9ff111ef7fc,0xc10ddf2fc8e2ffc2,0x26b6b26b6bd2ffcf,0x11ef7fc0e6b26b6b,0xf7fcd7ffcd9f6b02,0xf3ccfca2fcfc79cd,0x6b6b34faa79cdfcb,0x4f6b6b2293f0e6b2,0xf8dfb111ef98f6b3,0xf255f279cdf293ff,0xecc8ccccc34fa93,0xbfcbf9bcc34f331f,0x9cdf8c31f31f8ccc,0xbd2fa31f31fa31f7,0xf3211ef71e6b32e6,0x4211ef2d7f30211e,0xef5211ef6111ef32,0xba8f0b5211ef6211,0xf2be7f9b7cffcdf2,0x11ef0b2afe7f7ce7,0x2b8f2f77f837df82,0xfcdf7c2af8f2f2af,0xf6b6b7c6b2af2aff,0x6b2bd2fd2f2b6bd2,0xf6ba5f0b2afa5f6b,0xe2af99cdf0b2af77,0xcdfc2f3cc2afa7c0,0xcd2fcccc2bccaa99,0x6b2b2ba211efd2fc,0xba211efa8fcccc6b,0xefc111ef2b99cdf2,0xcccac111ef2bd111,0x1ef34fcc34fcccc8,0xc2fc2f9bcccc3b21,0x99cdf8cb211ef8cc,0x211effc5dfb211ef,0xab211efb211efab]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_1 : List EntM := [([w105,w2,w3,w0,w7,w1,w4],7,1),([w106,w78,w2,w3,w0,w1,w4],7,1),([0xcc880000cc88,w22,w2,w3,w0,w1,w4],7,1),([w37,w5,w2,w33,w0,w1,w4],7,1),([w37,w5,w2,w27,w0,w4,w9],7,1),([w37,w5,w2,w3,w0,w10,w9],7,1),([w37,w5,w19,w6,w0,w1,w4],7,1),([w37,w2,w3,w77,w0,w1,w4],7,1),([w37,w2,w3,w0,w7,w4,w9],7,1),([w37,w2,w3,w0,w1,w4,w16],7,1),([w37,w2,w3,w0,w4,w9,w18],7,1),([w37,w3,w6,w0,w7,w1,w4],7,1),([w107,w78,w2,w3,w0,w1,w4],7,1),([0xf0a00000f0a0,w22,w2,w3,w0,w1,w4],7,1),([w38,w5,w17,w6,w0,w1,w4],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_1 (decHints cap_H 258 [0xb6b3d2f6bd2f0e6b,0x5f3211ef0b6ba5f6,0x1ef37cc211ef1b3a,0xf8bb5f6db5f8bd21,0xb48b2420b775dfb5,0xb6d2b6d1db80fdb5,0xdf0311eff211ef0d,0x4f7f6ddb122dff11,0x5f6bac6dff8df80f,0x6bab6b43f6b26b7b,0x43f29ca44ac837df,0xdf43fabaab5b81fa,0xfa2311efaacac837,0xb3311efa43fa9c3a,0x44837dfa443b41b9,0xbbcaa43ba41b3ba,0x1ef43ff53df83f77,0xb2b3b2b6c6cab521,0x6b8b6bdb6b73b3b1,0x2837df1b6b36b43f,0x1b81f1b1b2b0b43f,0x43f1b1b43f31b31b,0xc1bcc42fa1bac4ac,0xb1bcc1bcc3ccdbfc,0xa5b21f41b41bdbf1,0xafa3afa92fa3af0e,0xb770ba5baa3afa3,0xf6c0b5211ef43f0b,0xb1b1be0fcd0e1b02,0xf8bb5f5311efb5f8,0xb48b6c427775dfb5,0x25311ef1db02fdb5,0xeff91df0db5311ef,0xddbebf7311ef6311,0x3f70b7ac6d02f426,0xb1e21afa4f1e3df8,0x3b3b223]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_2 : List EntM := [([w38,w5,w32,w3,w0,w1,w4],7,1),([w38,w5,w26,w3,w0,w4,w9],7,1),([w38,w5,w2,w3,w0,w10,w9],7,1),([w38,w2,w76,w3,w0,w1,w4],7,1),([w38,w2,w3,w0,w7,w4,w9],7,1),([w38,w2,w3,w0,w1,w4,w16],7,1),([w38,w2,w3,w0,w4,w9,w18],7,1),([w38,w2,w6,w0,w7,w1,w4],7,1),([w64,w41,w5,w2,w3,w0,w1,w4],7,1),([w64,w5,w2,w3,w0,w1,w4],7,1),([w41,w5,w2,w3,w0,w1,w4,w10],7,1),([w41,w5,w2,w3,w0,w4,w9],7,1),([w41,w2,w3,w0,w7,w1,w4],7,1),([w41,w2,w3,w0,w1,w4,w12],7,1),([w13,w5,w11,w2,w3,w0,w4,w9],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM cap_T cap_d_8_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_2 (decHints cap_H 235 [0xa4f6b6c6b0bb5f6b,0xf2b3ba44ac6b1b6b,0xca4f1ba1b5b1baa4,0xe01efa9311efaaca,0x9ba311efaa4fa3b9,0x43b9ca44a449b4ab,0x6bdb6b0bbcaa4aba,0xdfec6b36ba4f6b8b,0x81feca4f2ec27737,0xdfaceca4f381f30e,0xfaabac4a4f81f119,0xcb311efcc42fcc42,0xf42f4eccc42fcc3c,0x5b21f4ab42fb311e,0x1ef45fa9e01ef0ea,0x1efaa9e01efa9e0,0x1afa4f2e7a5baa9e,0xcdd7ffbabec80f27,0x3311efabfecece0f,0xb5f8b6b08fc311ef,0x3311ef6b76b0bb5f,0x8f22311ef8b6b36b,0x7f97f3311eff6f0,0xb86f08f6b87f897f,0x11efa7f3311ef9c3,0x660df307f81f1b33,0x7f2311ef8f9f43f3,0x7fa4f9c43f3b3afb,0x8b6b76b0b3311efa,0x3f6b36b43f6bdb6b,0x1ef8e01efa4fd7f4,0xf86f8e01efe0f8e0,0xfccf6fccabcc1bf9,0xefdbfcc9bcc3ccdb,0x7f886f3311efb311,0x81fd311efd311ef3,0x27fc7fb76df3af]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_3 : List EntM := [([w13,w5,w11,w2,w3,w1,w4,w10],7,1),([w13,w5,w11,w6,w0,w1,w4],7,1),([w13,w5,w23,w3,w6,w0,w1,w4],7,1),([w13,w5,w2,w24,w6,w0,w1,w4],7,1),([w13,w5,w2,w3,w14,w1,w4],7,1),([w13,w5,w2,w3,w21,w0,w1,w4],7,1),([w13,w5,w2,w3,w6,w0,w4,w9],7,1),([w13,w5,w2,w3,w6,w1,w4,w10],7,1),([w13,w5,w2,w3,w0,w28,w4],7,1),([w13,w5,w2,w3,w0,w29,w4],7,1),([w13,w5,w2,w3,w10,w9],7,1),([w13,w78,w2,w3,w6,w0,w1,w4],7,1),([w13,w11,w2,w3,w0,w1,w4,w12],7,1),([w13,w2,w3,w6,w0,w7,w1,w4],7,1),([w13,w2,w3,w6,w0,w1,w4,w12],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM cap_T cap_d_8_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_3 (decHints cap_H 196 [0xf17fb76df608f62f,0x7783fb5fb5f26b27,0xd70bdf6b70bdf26b,0x293f2775df6b36b6,0xe2b76df83ffbf08f,0xbb5fc7f17f6dcd0,0xb5f6c0cf208f6bab,0x8b2d80df208f6b72,0x11efc311efb5fb5f,0x11ef6b6d6b6b8be3,0x8f293f8b775dff3,0xb8f66dcd26c090df,0x1cf08fac6b6b3b5f,0xec1b880df4af2cf1,0x80dfb8fc7f3af07f,0x7f08f97fec1b5af8,0xb6c5afa80df4af1,0xdf837df36d0bab6c,0xf5b3af2b93f6c775,0xd727224a6d6c6c0c,0xb08f293f2775df36,0x3b2e4a6d22d80df5,0xaf27f67e46449b44,0x4640e60e40e60e45,0xb28e01efb5f8b6c2,0xc90bdf70bdfcc1b8,0xb70b3affbfb76dfc,0xec1b8e01ef8b26b8,0xf090dffbfccccf6f,241436]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_4 : List EntM := [([0xffaa0000aaaa,w2,w3,w0,w1,w4],7,1),([w22,w11,w2,w3,w0,w1,w4],7,1),([w22,w17,w2,w3,w0,w1,w4],7,1),([w22,w69,w2,w3,w0,w1,w4],7,1),([w22,w23,w2,w3,w0,w1,w4],7,1),([w22,w2,w19,w3,w0,w1,w4],7,1),([w22,w2,w70,w3,w0,w1,w4],7,1),([w22,w2,w24,w3,w0,w1,w4],7,1),([w22,w2,w3,w6,w0,w7,w1,w4],7,1),([w22,w2,w3,w6,w0,w1,w4],7,1),([w22,w2,w3,w0,w4,w9],7,1),([w85,w2,w3,w0,w4,w9],7,1),([w61,w5,w11,w2,w3,w0,w1,w4],7,1),([w61,w5,w2,w3,w6,w0,w1,w4],7,1),([w65,w2,w3,w0,w1,w4],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM cap_T cap_d_8_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_4 (decHints cap_H 337 [0x6bdbdb80fdb02fdb,0xb2cc0db6bd311ef0,0x1e2db02b2b22bdb9,0xb0020db773df2db0,0xc6b6d6b249df80fd,0x2a10df02bbcd1dbc,0xbbdb290df6d390df,0xcc6b6d6b6bdb6b6b,0xef20db6d26dcd2db,0xf976df1411ef0411,0xbdb646dd8fdba10d,0x411eff211ef6b6bb,0xb6d6b122dff11df2,0xb6dcd1db80fdbcc6,0xf1411ef80f0db6d2,0x2fdb06da10dfff8d,0xcc6b6d6b02fcccc0,0xa10dfcd1db820df2,0x10df490df990df7c,0x11ef3411efa10dfa,0x6bbbdb06d2c2df44,0xb6d6b6bdb249df6b,0x1efcddb2b2bdbcc6,0x1ef0db5311ef2531,0xb2776df6411ef541,0x6bbbdbf91df646dd,0xbf7411ef6311ef6b,0x2f02fdbcc6b6d6be,0x1ef25311efcd1db0,0x2d7f6411ef0db531,0xb80f6b6b80fdb06d,0xdf330df2cc6b6d6,0x22a90df22cd1db59,0xc2df9411ef8411ef,0xf80f6bdb70b06d0,0x2f80f6d1dbdb02f8,0xcc6b6d6b820dfdb0,0xfe0f2390df2a10df,0xdf590dfe0f2b490d,0xe0fcd1690dfdb820,0x4ac890df6d0790df,0xf290df6d2e00e4ac,0x6d8e0462e046890d,0x311ef2e0668ca8ca,0xf7e0662e0669b9bd,0x8f6b77e01ef773d,0x7f70b7e01efb90df,0xc90dfb90df08f6b8,0xcc6d1cc12e4d90df,0x14f90dfe90dfcc04,0x6f0a406f140a406f,0x6f146d10]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_5 : List EntM := [([w8,w5,w11,w2,w3,w0,w10,w9],7,1),([w8,w5,w11,w6,w0,w1,w4,w10],7,1),([w8,w5,w11,w6,w0,w4,w9],7,1),([w8,w5,w17,w2,w3,w10,w9],7,1),([w8,w5,w2,w19,w3,w10,w9],7,1),([w8,w5,w2,w3,w14,w0,w4,w9],7,1),([w8,w5,w2,w3,w14,w1,w4,w10],7,1),([w8,w5,w2,w3,w21,w0,w1,w10],7,1),([w8,w5,w2,w3,w21,w0,w9],7,1),([w8,w5,w2,w3,w25,w0,w1,w4],7,1),([w8,w5,w2,w3,w31,w0,w4,w9],7,1),([w8,w5,w2,w3,w6,w0,w10,w9],7,1),([w8,w5,w2,w3,w0,w40,w4],7,1),([w8,w5,w2,w6,w0,w29,w4],7,1),([w8,w5,w3,w6,w0,w28,w4],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM cap_T cap_d_8_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_5 (decHints cap_H 256 [0x6afce01ef9b27f9b,0xbb90df817f9b6bfc,0x7ce01ef9b47f93f6,0x2f6dfc6af6d0a0df,0xcd3c7f89b81f72f7,0xfe8f93ffc87af3fc,0xe01effc9bfc89b53,0xaf43ffc1a0dffc8c,0x43b1b3b1b446dfc6,0x4643b69b648c1bfc,0xfc4ab9bab43b4fc6,0x646649c9b6433fab,0xc53f8af0b8f07ffc,0x1ef6df8f6dfc0fcf,0xf93fc90df897ff31,0xf4af86b6df8f6d09,0xcf9b3b3cf93fd90d,0xfcd3ab1bd1f6d6d4,0xdf93f9af83fc880d,0xb9b43f3b3b53fda0,0x87f9c3b6b6d4a4f9,0xa0df93f08a80df6b,0xf6d6dfca4f743f10,0x1a0df5cf039c3baa,0xa7f9c3bd1ffc0fc0,0xaaff8f9c3b6af5af,0xfc2cfab1bd1ffcfc,0xf0b0df93ffc6cf33,0x9bfc43ffc3bfc853,0xbbfc4cf6dfca4ffc,0x80df283b1be2fe2f,0xc282b0df7cf37fcd,0xff2f0efc2fc8fc2f,0xbfc0cf7c89babf2,0x4b0df3b0df837df3,0xfc7cfc8fc2bfc2b8,14]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_6 : List EntM := [([w8,w11,w2,w3,w0,w7,w4,w9],7,1),([w8,w11,w2,w3,w0,w1,w4,w16],7,1),([w8,w11,w2,w3,w0,w4,w9,w18],7,1),([w8,w11,w6,w0,w7,w1,w4],7,1),([w8,w11,w6,w0,w1,w4,w12],7,1),([w8,w69,w3,w6,w0,w7,w1,w4],7,1),([w8,w23,w3,w6,w0,w7,w1,w4],7,1),([w8,w2,w70,w6,w0,w7,w1,w4],7,1),([w8,w2,w24,w6,w0,w7,w1,w4],7,1),([w8,w2,w3,w14,w0,w1,w4,w12],7,1),([w8,w2,w3,w14,w7,w1,w4],7,1),([w8,w2,w3,w112,w0,w7,w1,w4],7,1),([w8,w2,w3,w21,w0,w7,w1,w4],7,1),([w8,w2,w3,w21,w0,w1,w12],7,1),([w8,w2,w3,w6,w0,w7,w4,w9],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM cap_T cap_d_8_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_6 (decHints cap_H 223 [0xce01effc290df81f,0xdfcc42f6d0efc7af,0xd47fee01ef31fe90,0x1efe8f053f9b21f6,0x26bfb6b0e753f0f0,0xb36b390df80fcd6b,0x1efcdce01effc776,0xc6dfc43ffcfb7ce0,0xf7affc47f6dcd6df,0xccfbfcc8ccdd1b8c,0x1fddcc9b9b8cfcc3,0xee01ef8cfee01ef3,0x6d31f8dbf31fdddd,0x53f8cf31f831f47f,0x80fff8df80f0b53f,0xff8dff11dfa4f6d7,0xdf7490df6bab0b6d,0x702f6dfc2ba4f3b0,0x5311ef43f702fd7f,0xdf6b71b6dd7febf,0x6f6dfc27cf43f759,0x6d31f52f090dfccf,0xbfb6b1b53f09f6d0,0x36b690dfdb26b8b6,0xc2a4ffc2b43ffc6b,0xffc09f6d26dfc6df,0xfbd7fdb6bdbd7f8a,0x13790df6b36d6dfc,0xc1b9af3cf6d6cffc,0xbbfcc1cfcc3ccabc,0x9bdbf31f3bcc9b9b,0x31f831fb311ef31f,0x3f53fbbf31f3cf6d,0x7af890dff9fec1b5,0xc43ffc9af8affcfc,1759]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_7 : List EntM := [([w8,w2,w3,w6,w0,w1,w4,w16],7,1),([w8,w2,w3,w6,w0,w4,w9,w18],7,1),([w8,w2,w3,w0,w7,w28,w4],7,1),([w8,w2,w3,w0,w7,w29,w4],7,1),([w8,w2,w3,w0,w28,w62,w4],7,1),([w8,w2,w3,w0,w28,w4,w12],7,1),([w8,w2,w3,w0,w29,w63,w4],7,1),([w8,w2,w3,w0,w29,w4,w12],7,1),([0xff0fff00ffffff,w5,w2,w3,w0,w1,w4],7,1),([0xff33ff00ffffff,w5,w2,w3,w0,w1,w4],7,1),([w113,w5,w2,w3,w0,w1,w4],7,1),([w39,w5,w2,w3,w31,w0,w1,w4],7,1),([w39,w5,w2,w3,w0,w1,w4],7,1),([w39,w5,w2,w3,w0,w1,w4,w9],7,1),([w34,w5,w2,w3,w0,w1,w15,w4],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM cap_T cap_d_8_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_7 (decHints cap_H 310 [0x7ff90dfcc86fec1b,0x31f09fb311efdbf4,0x7f45f92f6d3cfdbf,0xf53f0f01efe8f9bb,0xab7c0b53f5cfda0d,0xbfc990df02f7c6c,0xc43ffc0bfc3b0df3,0x6dfc6dfc2bfca4ff,0xf0e271bbbfca6d2b,0xfc7cf37fca90df80,0xfca4ffc7fcd7f43f,0xbfca6d26dfc6dfc2,0xb2b53f2b0af2b2bb,0x11ef4b0dfac9bac2,0xf2b53fa211ef2ba2,0xf2b53f2ba211ef53,0x331f5bab8c1ba053,0xdbf31fa31f89baa3,0x1ffc5dfb311ef31f,0xf53fa31f031fa6d3,0xbac2293f0e221f53,0x3f0f01ef2b0dfac9,0x1ef93f293fff8df9,0x1ba093f293f220f0,0x89baa3331f5b8cab,0x1ef31fa31fdbf31f,0x31f031fa6d31fb31,0x1ef6b6b8b53f53fa,0xb411ef0e6bd2fa41,0xb9cf6bcbf8b76b6b,0xdff53df6c5b29cf8,0x6b8b33fb411ef1e3,0xf0e6bd2fa411ef6b,0xc2f8b0b6b6bb411e,0xdf25b29cf8b9cf6b,0x8cb411ef1e3dff53,0xbd2fa411ef6b6b8b,0x8b76b6bd411ef0e6,0x6c829cf8b9cf6b83,0x1e3dff53df5b0df2,0xdfd2f6b6b8b411ef,0xb52f9c3b6b0dfbb0,0x6b6b86b7f01ef6b6,0x1ef36bc2f6bd2f8,0xf0e8d1fcb0df6b7f,0x8d1f9c8d1f3b7b0d,0x7f01ef6b36bab0df,0xcf9c3b8b0dfdb0df,0xafc2f6be411ef6ba,0xdaf39cdfab1bcafb,962783]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_8 : List EntM := [([w34,w5,w2,w3,w0,w1,w10],7,1),([w34,w5,w2,w3,w0,w1,w9],7,1),([w34,w2,w3,w0,w7,w1,w4],7,1),([w34,w2,w3,w0,w1,w20,w4],7,1),([w34,w2,w3,w0,w1,w12],7,1),([w53,w5,w26,w27,w0,w1,w4],7,1),([w53,w5,w26,w3,w0,w1,w4],7,1),([w53,w2,w27,w0,w1,w4,w18],7,1),([w53,w2,w3,w0,w1,w4,w18],7,1),([w35,w5,w2,w14,w0,w1,w4],7,1),([w35,w5,w2,w6,w0,w1,w15,w4],7,1),([w35,w2,w3,w0,w1,w30,w4],7,1),([w35,w2,w3,w0,w1,w4,w16],7,1),([w35,w2,w3,w0,w1,w4,w18],7,1),([w35,w2,w6,w0,w7,w1,w4],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_8 : LevelM cap_T cap_d_8_8 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_8 (decHints cap_H 333 [0xeaff411ef88336f8,0xb1bccf5c0dfebbcf,0xf0e9bab0511ef0e3,0xef8eb0dfdaf1511e,0x11ef836111efaf01,0xf7c0dfebd1ffaf25,0x9b0511ef3b1b3bdc,0xdfd1f1511ef9bab,0xe01ef6bd2f0e6beb,0x5f7d36ba5f6b6b31,0xfababc211ef1b1ba,0xcf3ebbafeaf4211e,0xc2f6bd2f0e6bfafc,0x11ef6b6b21f21f6b,0x1ef21f3511efeb35,0xfd1f4211ef0afc21,0xdcf21febd1fbcfba,0x511ef883bbf381e3,0xab31b31b33b1b334,0xbcafbbf3ab3ab39b,0xb6dcfebbbfccfeb9,0x1e6bd2fa411ef6b6,0x1ef74f06b5511efa,0x74f0e07511ef0751,0x8c74f8511ef9c0df,0x6b609511ef74f74f,0x74f6bd2fa411ef6b,0xf06b5511ef1b1e6b,0x3b74f0e07511ef74,0x4f74f8c74f8511ef,0xa1ecc34f09511ef7,0x4fcbfcbfb4fcc34f,0x4f8511ef096f45f7,0xb9511ef74f74f8c7,0xfa1ecc74fcc34f0c,0x74fcbfcbfb4fcc34,0x74f8511ef096f45f,0xf09511ef74f74f8c,0xff01effb0e20cb74,0x311ef782ecf280f2,0xe01ef82c511ef28c,0xcdf1e219f3e01ef3,0x6b221e6b06bd2f39,0xf8df19f0211ef20e,0xef01ef4211ef022f,0xecc3cc34f020c2df,0x33ac0df0334f331,0x1efd511ef42f42f,0x5dffb1df0fb2dfef,0xfa1ecc0cc34f0fc,0x21fcbfcbfb4f34f5,0x1efd511ef8c6021f,0x111ef060fb2dfef0,0x73e01efe111ef77e,0xef773e01ef3e01ef,0xfecf20e380f2e511,0x319fef01ef280]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_9 : List EntM := [([w35,w2,w6,w0,w1,w20,w4],7,1),([w54,w5,w26,w27,w0,w1,w4],7,1),([w54,w5,w2,w27,w0,w1,w4],7,1),([w54,w26,w3,w0,w1,w4,w18],7,1),([w54,w2,w3,w0,w1,w4,w18],7,1),([w36,w5,w3,w14,w0,w1,w4],7,1),([w36,w5,w3,w6,w0,w1,w15,w4],7,1),([w36,w2,w3,w0,w1,w30,w4],7,1),([w36,w2,w3,w0,w1,w4,w16],7,1),([w36,w2,w3,w0,w1,w4,w18],7,1),([w36,w3,w6,w0,w7,w1,w4],7,1),([w36,w3,w6,w0,w1,w20,w4],7,1),([w5,w11,w25,w0,w1,w4],6,2),([w5,w11,w25,w0,w1,w4,w10],6,2),([w5,w11,w31,w0,w1,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_9 : LevelM cap_T cap_d_8_9 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_9 (decHints cap_H 317 [0xe111ef90f2e111ef,0xf50f90f90f3e01ef,0xfcf221f45f2f111e,0xf19fe2fef01efaa2,0xf6b7f01ef6b6b621,0x7f01efa6bd2f6bd2,0x611ef00611ef56b,0x51611efdc0df51e0,0x6b6b602611ef558c,0x6bd2f6b6b57f01ef,0x56b7f01efab6bd2f,0x11ef9c51e00611ef,0xcc02611ef558c516,0xfccccacc34fcc34f,0x11ef92f5c2fc2f21,0xd2611ef558c516,0xc34fcccc504611ef,0x2f21fccccacc34fc,0xc51611ef92f5c2fc,0xef00d502611ef558,0x11ef1d0e6c04611,0x2f737df6c837df4,0xe311ef0b82b0bf6c,0xfe7f82b5611ef7c8,0xcdf2b7c2bab29fe7,0xbd2f6bd2f6b6b039,0x7fa5f6b6bf7ff7f6,0xef0f7ff7f29fa5ff,0xc2c2df3011efc211,0xc34fcc34fcccc307,0xb1b3ec0df03cc33c,0x2df3011ef6611ef1,0xcc34fcccc0e0301c,0xc2f21fccebacc34f,0xf6611ef8c692fc2f,0x6021f01c2df3011e,0xbe7fe7f0b0be7f0,0xabab5c0b0be7fe7f,0x1ef7c02f0bf6c0e3,0xfb1f2be7f329f301,0x1efebb1fb1fe7fe7,0x92f2b21f92f2b821,0x9ff2f3011efa7c7c,0xd0df1bf5d0df92f2,0x8f2bf0e83b1c3b87,0x1eb0f10f10f6b6b1,0x8d0df6b6bfc0a0df,0xb0f9011efa3f3b3b,0xf9d0df6b36ffcb0f,0x3b1c3b8060dfad0d,0xf10f10f6b6b3bf88,0xfc2fc2f7b0df6b0d,0x6b6bfc060d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_10 : List EntM := [([w5,w11,w31,w0,w1,w4,w9],6,2),([w5,w11,w6,w0,w1,w4,w52],6,2),([w5,w11,w6,w0,w1,w10,w9],6,2),([w5,w11,w6,w1,w15,w4,w10],6,2),([w5,w32,w33,w25,w0,w1,w4],6,2),([w5,w26,w27,w31,w0,w1,w4],6,2),([w5,w2,w3,w14,w1,w4,w52],6,2),([w5,w2,w3,w14,w1,w10,w9],6,2),([w5,w2,w3,w86,w1,w4,w10],6,2),([w5,w2,w3,w21,w0,w1,w52],6,2),([w5,w2,w3,w21,w1,w15,w10],6,2),([w5,w2,w3,w25,w0,w1,w9],6,2),([w5,w2,w3,w25,w1,w15,w4],6,2),([w5,w2,w3,w31,w0,w1,w10],6,2),([w5,w2,w3,w114,w0,w1,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_10 : LevelM cap_T cap_d_8_10 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_10 (decHints cap_H 139 [0x1efa3facf3bbd0df,0xdfb011ef8b0df901,0xf744f6b6111ef1a0,0x611ef9011efa3f39,0xf18f9b6b36f6d4b9,0x6011efa3fcdacf3b,0xf6afaf01efb611ef,0xbf62f8011ef8011e,0xf0f9011efa3f3cd2,0xb0e411ef36fc5f6d,0xf611efe611efa3f3,0xb0c011effcb0fb0f,0xdf9c0dfdc0dfa3f3,0x11effcb011ef9b0,0x11ef0711efa3febc,0x1ef36f6d2711ef17,0xf03f3711efa3ff31,0x11efd5ff8f7011e,0x1711ef0711efa3f8,0x711ef36ffc6711ef,0x11ef8711efa3feb7,0xb1b6b6d4beb0df97,0x9711ef8711efa3fa,0x8fe411efc5f6ddaf,0x1efa711efa3facf1,0xf7011ef7011efb71,0xa3fcd2bf8011efaa,0x11efd711efc711ef,0xc011efb011ef6da0,0xa711efa3f9c3b3bf,0xf01efab0dfb711ef,0xf7139f08011effca,0xfd711efc711efa3,0xc011effcb0fb]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_11 : List EntM := [([w5,w2,w3,w0,w1,w40,w10],6,2),([w5,w2,w3,w0,w1,0xfffffcfcfffffc00,w4],6,2),([w5,w2,w3,w1,w87,w4,w10],6,2),([w5,w6,w79,w0,w1,w4],6,2),([w11,w6,w0,w7,w1,w4,w10],6,2),([w11,w6,w0,w7,w1,w4,w9],6,2),([w11,w6,w0,w1,w20,w4,w10],6,2),([w11,w6,w0,w1,w15,w4,w12],6,2),([w11,w6,w0,w1,w30,w4],6,2),([w11,w6,w0,w1,w4,w10,w16],6,2),([w11,w6,w0,w1,w4,w16],6,2),([w11,w6,w0,w1,w4,w9,w18],6,2),([w11,w6,w0,w1,w4,w18],6,2),([w17,w2,w33,w7,w1,w4],6,2),([w17,w2,w33,w1,w4,w16],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_11 : LevelM cap_T cap_d_8_11 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_11 (decHints cap_H 190 [0xf9711ef8711efa3f,0x11ef66f4cfaf01e,0x1ef8711efa3f7108,0xefb0f6db011ef971,0x1ef8711efa3fc011,0xef36f6711ef6d971,0x4bf83fe9f83f7711,0x3f83f7f53df83f82,0xfe711ef1af1af828,0x1ef5b0df83fe711e,0xf1affc2f711eff71,0x1111ef31bf762f1a,0x6ffc49f1811ef16f,0xacf44f2ad0df76b3,0xf4111ef16f1111ef,0xdf6b6111ef7af49,0x1ef44fcd7d0df2a3,0x11ef93fc5fe5f901,0xdf39cdf1b6b36f21,0xb28fe011ef44ffb1,0x2a3f4811efc2f6d4,0xe38f44fcdcd0e2cd,0x5fa5f6dcdc2fc2f1,0xf8d0df42f1b6b6ba,0x6f31fc5f28fe011e,0xf3344f3342f6b6b3,0xc2f1e6811ef44f44,0xb4f1e6b31f47fc2f,0x8fe011efacfbd0df,0xb6b6111efe8f11f2,0xbeb44fb4f8cfb4f6,0x6811ef44f8cf44fe,0x6b53f8cfc2fc2f1e,0x1eb0f0e1b10df21e,0xc6b6bfc21e7811ef,0xb0f1fc5df1b10dfe,0xf48811ef8811ef1e,0x1e6b31]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_12 : List EntM := [([w17,w19,w6,w7,w1,w4],6,2),([w23,w3,w14,w7,w1,w4],6,2),([w23,w3,w6,w0,w1,w30,w4],6,2),([w32,w19,w3,w7,w1,w4],6,2),([w32,w19,w3,w1,w4,w16],6,2),([w2,w24,w14,w7,w1,w4],6,2),([w2,w24,w6,w0,w1,w30,w4],6,2),([w2,w3,w14,w111,w1,w4,w10],6,2),([w2,w3,w14,w0,w1,w4,0xfffffffffeaafeaa],6,2),([w2,w3,w14,w0,w1,w4,w16],6,2),([w2,w3,w14,w0,w1,w4,w18],6,2),([w2,w3,w14,w7,w1,w4,w108],6,2),([w2,w3,w14,w7,w1,w4,w10],6,2),([w2,w3,w14,w7,w1,w4,w9],6,2),([w2,w3,w14,w1,w20,w4,w10],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_12 : LevelM cap_T cap_d_8_12 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_12 (decHints cap_H 156 [0x4fb0fb0f1b2b10df,0x332b336b6bfc23e5,0xfc2b1eb0f0c0c0bf,0x11ef29f7c2b26b6b,0x1ba6f4d6d4b16fb8,0xefd811ef11310df1,0xb6bfc2b3e54fd811,0xe811ef11b10df1b6,0xb31f41e54fe811ef,0xcf316f16f32331e6,0xe26b6bfc21eb0fe,0x6d4b16f19ff811ef,0x11ef0711ef3a6f4d,0xfc1911ef0911ef17,0x46f5bf3f311ef36f,0xc4911ef31fb0fb0f,0x31fb0fb0f46f5bfc,0xf5bfeb04cc4911ef,0x911ef53fb0fb0f46,0x1ef0711ef321bcc4,0x6ffc49f0911ef171,0x1ef0711ef321b6b3,0x6ffc49f0911ef171,0x1efacfeb8b21b6b3,0xf5911ef1711ef071,0xfeb6b6111ef8af49,0x711ef1711ef0711e,0x1ef36f1911ef93f6,3889]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_13 : List EntM := [([w2,w3,w14,w1,w15,w4,w12],6,2),([w2,w3,w14,w1,w30,w4],6,2),([w2,w3,w14,w1,w4,w10,w16],6,2),([w2,w3,w14,w1,w4,w16],6,2),([w2,w3,w86,w0,w1,w4,w12],6,2),([w2,w3,w21,w0,w7,w1,w10],6,2),([w2,w3,w21,w0,w7,w1,w9],6,2),([w2,w3,w21,w0,w1,w20,w10],6,2),([w2,w3,w21,w0,w1,w15,w12],6,2),([w2,w3,w21,w0,w1,w30,w4],6,2),([w2,w3,w21,w0,w1,w10,w16],6,2),([w2,w3,w21,w0,w1,w16],6,2),([w2,w3,w21,w0,w1,w9,w18],6,2),([w2,w3,w21,w0,w1,w18],6,2),([w2,w3,w25,w115,w0,w1,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_13 : LevelM cap_T cap_d_8_13 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_13 (decHints cap_H 174 [0x1ef46f5bfeb39cdf,0x3f4811ef11f6d271,0x16febdb22bff8dfa,0x6d2b0fb0f0c0c16f,0xbfec1b6b6ba5fa5f,0x36f31f6711ef46f5,0x31b3f311eff311ef,0xf3ff3f28f28febeb,0x1e6b31f09fb0fb0f,0xfb0f46f5bf0fb1df,0x1ba3f4811ef31fb0,0x811efeaf7b91f3ab,0x91febacf6bfc49f1,0xaf49f4111effaf7b,0x7b91feb0af21f6b9,0xb2111ef93fc5fbcf,0xb39cdffb1dfab1b6,0xcaf9711ef8711efe,0x91feb1a3fc2f6d4b,0x1ba6f4d6d4bbaf7b,0x5c0df7b91fabab1b,0xab1b1b6b6b31fc5f,0xf3ff3f28f28febeb,0x31f3cfc2fc2fccf3,0x91facf0af21fcccc,0xbda0df11f7c0df7b,0xbbfeb0afeb21f6b6,0x1ff3ff3f28f28feb,0x53fbbfc2fc2fdcf2,0x911ef005d0dfcccc,0xf31f0eb0fa911ef9,166]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_14 : List EntM := [([w2,w3,w25,w0,w7,w1,w4],6,2),([w2,w3,w25,w0,w1,w20,w4],6,2),([w2,w3,w25,w0,w1,w4,w16],6,2),([w2,w3,w31,w80,w0,w1,w4],6,2),([w2,w3,w31,w0,w7,w1,w4],6,2),([w2,w3,w31,w0,w1,w4,w18],6,2),([w2,w3,w6,w74,w7,w1,w4],6,2),([w2,w3,w79,w7,w1,w4],6,2),([w2,w3,w109,w7,w1,w4],6,2),([w2,w3,w50,w1,w4,w16],6,2),([w2,w3,w110,w7,w1,w4],6,2),([w2,w3,w51,w1,w4,w16],6,2),([w2,w3,w0,w7,w1,w40,w4],6,2),([w2,w3,w0,w1,w87,w4,w12],6,2),([w2,w3,w0,w1,w40,w88,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_14 : LevelM cap_T cap_d_8_14 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_14 (decHints cap_H 189 [0x11ef17dec71b11bf,0xffc0eb0fb811eff8,0x11ef0cd117d0dfa6,0x3fb0fb0fd711efc7,0x18d0dfa6f2111ef9,0x1ef9911ef33ec11b,0xc36f31fb0fb0fa91,0xef9911ef009d0dfc,0x1f11fccbb0dfa911,0xf18b70bad0dfa6f3,0xcb0dfb811eff811e,0xdfa6ffc49f4111ef,0x11efacfebeb00bd0,0x11fdb0dfa911ef99,0xef8b2cc6111ef5cf,0x9cf16fb811eff811,0xb4bf1c1ca6ffc49f,0xb0c0c16f16f3d8f8,0xbfcd8fa5fa5f9cf8,0xc16f16f8c28b26b6,0xc2a5fa5f9cf8b0c0,0x28f28f0eeb36b6bf,0xf06fb0fb0ff3ff3f,0x6f33f28b6c1e6b31,0xa5f9cf8b0c0c16f1,0x50f1b36b6bfc2a5f,0xff3ff3f28f28f50f,0x70b1e6b31f454f54,0x9f4111ef7b91f18b,0xb1dfa6f570df6cf4,0x1f9711ef8711ef0f,0xa3f4811efb0f6d1,0x8f0b0df11f7b91f0,0xa6fcc8]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_15 : List EntM := [([w2,w6,w0,w7,w1,w29,w4],6,2),([w2,w6,w0,w1,w29,w63,w4],6,2),([w3,w6,w0,w7,w1,w28,w4],6,2),([w3,w6,w0,w1,w28,w62,w4],6,2),([w6,w0,w7,w1,w75,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_15 : LevelM cap_T cap_d_8_15 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_15 (decHints cap_H 61 [0xf811ef6c210ddf0b,0x9f7cf49f4111efad,0x811ef210ddf2a6fd,0x8f2b0dfb011efadf,0xffcdf7a6f2111ef9,0xfb911efb811ef27c,0x77f3b0df49f4111e,0x11ef2bffcdf2ba6f,0xefa8f4b0df11f9b8,0x1c83f0e7da6fd911,0xefadad33e9fcd4bf,0x2fce01efcd1ef711,0x1af1af22f2]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := ((((cap_d_8_0 ++ cap_d_8_1) ++ (cap_d_8_2 ++ cap_d_8_3)) ++ ((cap_d_8_4 ++ cap_d_8_5) ++ (cap_d_8_6 ++ cap_d_8_7))) ++ (((cap_d_8_8 ++ cap_d_8_9) ++ (cap_d_8_10 ++ cap_d_8_11)) ++ ((cap_d_8_12 ++ cap_d_8_13) ++ (cap_d_8_14 ++ cap_d_8_15))))
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_0 cap_l_8_1) (LevelM_append cap_l_8_2 cap_l_8_3)) (LevelM_append (LevelM_append cap_l_8_4 cap_l_8_5) (LevelM_append cap_l_8_6 cap_l_8_7))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_8 cap_l_8_9) (LevelM_append cap_l_8_10 cap_l_8_11)) (LevelM_append (LevelM_append cap_l_8_12 cap_l_8_13) (LevelM_append cap_l_8_14 cap_l_8_15))))
set_option maxRecDepth 16384 in
def cap_d_9_0 : List EntM := [([w42,w5,w2,w3,w0,w1,w29,w4],8,1),([w42,w5,w2,w3,w0,w1,w4],8,1),([w104,w5,w2,w3,w0,w1,w4],8,1),([w43,w5,w2,w3,w0,w1,w28,w4],8,1),([w43,w5,w2,w3,w0,w1,w4],8,1),([w105,w5,w2,w3,w0,w1,w4],8,1),([w106,w13,w5,w2,w3,w0,w1,w4],8,1),([w37,w5,w2,w19,w3,w0,w1,w4],8,1),([w37,w5,w2,w3,w0,w1,w4,w10],8,1),([w37,w5,w2,w3,w0,w4,w9],8,1),([w37,w5,w3,w6,w0,w1,w4],8,1),([w37,w2,w3,w0,w7,w1,w4],8,1),([w37,w2,w3,w0,w1,w4,w12],8,1),([w107,w13,w5,w2,w3,w0,w1,w4],8,1),([w38,w5,w17,w2,w3,w0,w1,w4],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_0 (decHints cap_H 736 [0x71e525591f00f552,0xfa8f2ac0e2556f0e,0x29911ef827b88f77,0x911ef241f2741ddf,0x60dfaa29911ef22f,0x575291f3b00f255f,0x256f874b752525a2,0xfa298fac2ac7aca5,0x25b2d9f8707faa41,0xddfa4b727a841f4b,0xaa4b2a224b2a7241,0x3535391f300f3558,0xa11ef3735253525,0xa297fac23231b56f,0x20e32328338a341f,0xa322ec11ef0e3a23,0x57c503f552b46fa3,0x3f0e0b91f591f0e,0xff9f2bac0e2bc4f5,0xb61ddf7c7bf6fab,0x82b9911ef2b51f2b,0x9911ef2b2ba911ef,0xb03f2b556bfaa2b,0x2b91f2b59b57c7c5,0x3f80b71f0b91f2b5,0x2bacac4fac0b57c0,0x86faa51fa7ca7fac,0xc71f0b2b0b87f80b,0xc5b2ba0b2b61ddf7,0x2b71f7ca851f71f7,0x3f3558aa71f7ca2b,0xf352b91f35353530,0xf0a11ef30b357c91,0xfac2b3abc4f31b03,0x1b8338a351fa7cb7,0xabdc11ef0e37c1b3,0xefa3a32b7c0e37c3,0xc28b48fdb8b1aa11,0x27fdb8b8b68b5c25,0x8b25c28b57f6c57f,0x25b96f210f8bb6f4,0xc770be1f55b45c8b,0x5cd3df8b556c7556,0xcc4f5ab560fcd3df,0xb2b6ca80df6c02f6,0xaf3b6cd4f6c1d0b3,0x11efa1b2bbb60f24,0xe3be53df3c11efbb,0xf53b41b59be1f50,0x4c4f5540b40b5a56,0xf41b3b2cf4402fa4,0x7f43b3b1d0b40b60,0xdfa41bc121ef41b1,0x1b9b1bac1b4bb880,0x81b3b1b81b5b3b1b,0xca1bac4fac1b60fa,0xd80dfaa3ba1b5afa,0x3b0e1b5b1b3b1b1b,0xbb8f3b0e1b3b60fa,0x3b0ba5b880dfa1b1,0xd3b3b0b1b8d70b0b,0xf1b80b2a11ef60f1,0xfe4fc4f1be4f1be4,0x1b20f20fe0f0cf52,0xf1be0f1b4af0e3b,0xbbe0f1b3b1b3b1b2,0x1b3b1b20fe0f0e1b,0x50e0b50b70b3b20f,0x50e0b560f0b50e0b,0xb60f4e0b0cf0b0b,0xe1bbb1b02f1b6c0b,0x41bbc4bb41b2bbb0,0x1bdd1b5afbcbb2cf,0x65fa2f0d5b3b1b0d,0xda9b1b0d1b81b0d,0xa2fa1b5b1b3b1b1b,0xe1ba1b3ba0e1b65f,0xcfa5ba1b5ba1b3b0,0xdb8b1a2faa3ba1b2,0x8b13f213f6c8b48f,0xef6c8bfbfdb8b8b6,0x8b25c3c11ef23c11,0xc5b96f210f8bb6f4,0x70b7e1f55b45c8b6,0x5e54df8b5520b552,0x280f2525c0fe54df,0x12ffb273b22590df,0xb11ef1cf23ba22bb,0xbc0f23bc53df57f9,947]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_1 : List EntM := [([w38,w5,w2,w3,w0,w1,w4,w10],8,1),([w38,w5,w2,w3,w0,w4,w9],8,1),([w38,w5,w2,w6,w0,w1,w4],8,1),([w38,w2,w3,w0,w7,w1,w4],8,1),([w38,w2,w3,w0,w1,w4,w12],8,1),([w41,w5,w2,w3,w0,w1,w4],8,1),([0xff0000000000,w5,w2,w3,w0,w1,w4],8,1),([w13,w5,w11,w2,w3,w0,w1,w4],8,1),([w13,w5,w17,w2,w3,w0,w1,w4],8,1),([w13,w5,w23,w2,w3,w0,w1,w4],8,1),([w13,w5,w2,w19,w3,w0,w1,w4],8,1),([w13,w5,w2,w24,w3,w0,w1,w4],8,1),([w13,w5,w2,w3,w6,w0,w1,w4],8,1),([w13,w5,w2,w3,w0,w4,w9],8,1),([w13,w5,w2,w3,w1,w4,w10],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_1 (decHints cap_H 760 [0xf59b462f59be1f5,0x80fa445547475a5c,0xdf43b3b9c790df44,0xb747c0f462fec290,0xbb490dfa4abd5f4f,0x81fec9b81fac81f4,0x881f9bab881f5b9b,0xfacaac81fecac0fa,0x890dfaa9baab690d,0xbecabec3b9cec81f,0x81f5b81fec390df3,0xdfaabc0fa9b81fab,0xc8d0b779b7a5b490,0x87f3fc0ffb9c9c7e,0xfe4ffbe4fece4fec,0xf20fe0f990df760d,0xfec1cf3b9c9bec20,0xb9cec9bec20fece0,0xfe0ffbecfbbbe0ff,0xe79c20fec9cec20,0xe75c0f750e750e75,0xc80fec2990df7750,0x8ddf0e7ecabecbbe,0xbb422bb77c0f1e7e,0xbcbb790df480fbc4,0xdab0decddab690df,0xdab0d26fa2f0d5bd,0xecab0daddab0dabd,0xc9becabecaec3b9c,0xab26fa2faab5babe,0x90dfa5baab5baa0e,0xf5e4fa2faa9baab7,0xf51d0b20fe1f660d,0xb90dfa90df5fb720,0xdf88560ffb5660df,0x4ffbe4f1de4f5660,0xfe0fe90df860dfe,0xe4f96f20ffa11ef2,0xf1d3bfb8f90df52f,0xffb9c1d860f1de0,0xf20fe0ffb8c0ffbe,0xfe0fc90df80b11e,0xfe1f5bdb53d90df2,0xdb5625373530b3e1,0x35b4db5bdb8b3db3,0x238b0e3238b335b6,0x5663ad5f4328b0e3,0xb552778be1fe1f2,0x8bdf748bdf548bdf,0x80f15355c68bdf56,0xda0df96f210f2b6f,0x2bb8f6df18f6df8b,0xa0df5cbb6af26c62,0xbe1fe1f8b50a0df1,0x5557f0b558b0b0b8,0x8f8bdb158b55c58b,0xb96f210f8b676df4,0xf268b5c25c8b28b5,0xb6c6f6df57fdb11e,0xe1fe1f6c5645c8b8,0x556c0b556c0b0b8b,0x8f6c02f15355c5ab,0x6f2b10f6cb6fc4f4,0xb416c8b960df25b9,0xf7c6cf8f8af2b6cb,0xf33df1c11efdc11e,0xbe1fe1f8b56a5c7c,0xc11ef7558b778b58,0x8f8bdb158b55c553,0xb5b96f210f8bb6f4,0x13f213f8b8b6c6c8,0xf3c11ef2c11ef68b,0xe1f25645c8b24f6d,0x5527552778b52e1f,0xb6f48f280f15355c,0x370df25b96f210f2,0x209f22bb4128baaf,0x3df6c11efec11ef2,0x1fe1f3cf56a5c2d3,0xf8b59c76c53b0b2e,0x355c554b90df960d,0x20f10f5cfb6fac15,0x20f26af26c6cf96f,0x960dfaaf20f6cf8f,0xf67af20fbb14cf8b,0x5b5b4447fe8f5ce0,0xc466446649b5b43b,0x6466464b6f464645,0xf0a0df2611ef610f,0xaf6443e643e64647,0x9b443b0e415c4669,0x4ac121ef458f5c14,0xa4196f410f414141,0x44e8f1a0df41b6f1,0x60e41446a441446a,0x5c1bb49af]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_2 : List EntM := [([w13,w78,w2,w3,w0,w1,w4],8,1),([w13,w2,w3,w0,w7,w1,w4],8,1),([w13,w2,w3,w0,w1,w4,w12],8,1),([w22,w2,w3,w0,w7,w1,w4],8,1),([w22,w2,w3,w0,w1,w4],8,1),([0xffcc0000ffcc,w5,w2,w3,w0,w1,w4],8,1),([0xfff00000fff0,w5,w2,w3,w0,w1,w4],8,1),([w58,w5,w2,w3,w0,w1,w10],8,1),([w58,w5,w2,w3,w0,w4,w9],8,1),([w58,0xaaaaffffaaaaaaaa,w2,w3,w0,w1,w4],8,1),([w58,w2,w3,w0,w7,w1,w4],8,1),([w58,w2,w3,w0,w1,w4,w12],8,1),([w85,w2,w3,w0,w1,w4],8,1),([w85,w2,w3,w0,w1,w4,w12],8,1),([0xffff0000cccc,w5,w2,w3,w0,w1,w4],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_2 (decHints cap_H 760 [0x2fbf8be1f6c27f8b,0x1f45b8be1f5c2e1f,0xb6f8b80fdb02fdbe,0xb5611ef45c4bb4db,0xc2bbb6c8b3cf244d,0xbb8bac22bb28bac6,0xb8b5b4bb448b5c2,0x55611ef15278b56c,0x1db18b5cf2545b8b,0x2bb1db18b66c2bbb,0x18b5611ef1bb8b62,0x611ef45611ef1bb4,0xd43b5b64bb41db5,0x5b5b0d5c40d4dd5b,0xdf0d0d445b5b0d4,0x5b65b5b445b6cfda,0x4a465b65b5b445b6,0x64660e4b6f6a465c,0x502f0bdbf0ff0f5b,0x55c1514db580f7db,0xdb8b0df80f50acdb,0x2f4bb413b0dfdb1,0x4bb416b0dfdb1db0,0xbbbb1db5c1bb080f,0xbb41acdb5c45c1,0x5c450e4090df4c7f,0xdf9b0df7cf0d4ac5,0xfac4b0dfbcbb42b0,0xac7b0dfbcbb45b0d,0xb0dfbcbb45b5c4bb,0x51d0b6ce1f02f51a,0xc560f15146c5476c,0xf41411411d1545b6,0x6c1d6c5b4196f410,0xb16c1d6c60f1d6c1,0xc5c16c65be56df42,0xb2e1f80f51642b16,0xc0f151425fb72540,0x41411fb141545b25,0x12fb25b4196f410f,0xffb21265bcd5df42,0x4642125c12fb2c0,0xf004d5fa48ca8caa,0x8400404404040438,0x402e49b402e43b48,0x633833830030bb1e,0x1b332e030e030306,0x33000e3ab3000e3,0xef3834611ef3831e,0x4611ef8c5b34611,0xa0a3ab31b4611ef0,0xe31b31b33a03a08c,0x3a03a8c0e3ab3ab0,0x45b35373530b300a,0x31b3350055a0ac35,0xbb3ab3ab0e3bb31b,0x3bc0bb4034bb0e3,0xd3dd30d38300bb3a,0x31b330d000d65b30,0xf33ab3ab31b0e31b,0x3a06a0368c3ab3c6,0xa5ba9ba9ba08c00a,0xdaa0dab11ef2c0d,0x9ba2fa5b52f52f9b,0xf5baa9ba2fa5b9ba,0xbabb0df0ea5b4f3d,0x65ba0d8cdda0d8c9,0xd0a8c0dab11ef00d,0xb2c0aa8c65b9b9b0,0x9b2c0aa8c65b2c09,0x5b6064f3df68c2c0,0x1ef2c0a2c008c2c0,0xe1f051bab11efab1,0xb1b51b71b51b0b1b,0x1b50bc1b560f0565,0xe1ba00a06ac06060,0xb5b01b60f1d1b1d0,0x1b01b68c01b1b8c1,0]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_3 : List EntM := [([0xffff0000f0f0,w5,w2,w3,w0,w1,w4],8,1),([w61,w5,w2,w3,w0,w1,w4],8,1),([w8,w5,w11,w2,w3,w0,w1,w4,w10],8,1),([w8,w5,w11,w2,w3,w0,w4,w9],8,1),([w8,w5,w11,w6,w0,w1,w4],8,1),([w8,w5,w17,w2,w3,w0,w4,w9],8,1),([w8,w5,w17,w2,w3,w1,w4,w10],8,1),([w8,w5,w17,w3,w6,w0,w1,w4],8,1),([w8,w5,w23,w2,w3,w0,w4,w9],8,1),([w8,w5,w23,w3,w6,w0,w1,w4],8,1),([w8,w5,w32,w3,w0,w1,w4],8,1),([w8,w5,w26,w2,w3,w0,w4,w9],8,1),([w8,w5,w26,w3,w0,w4,w9],8,1),([w8,w5,w2,w19,w3,w0,w4,w9],8,1),([w8,w5,w2,w19,w3,w1,w4,w10],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_3 (decHints cap_H 747 [0xab5ec0babe1f05ab,0xb5c0f0565bab5fb7,0x6ac060ab0650bca,0xec8cec5bfbaba00a,0xabc0ffbabfbab0ab,0xf405100ab0ab68c0,0x445474540b4e1fe1,0x1010150bc455c151,0xdfa0196f410f0141,0x140a4414db0dfcb0,0x9b5004145c140a44,0x10f5cb0df81a0df5,0x1709611ef4b9b0bf,0xf5c4bdaf5c70beaf,0x1f1bbb9b81f63f63,0xdf0434bbb30a0df8,0xbf0f29f10f4b8ec0,0x9611ef4b9b4b0849,0x3b4bfaf889611ef0,0xafc0f4b9b4b60f4b,0xfcd5572f72f5c4bd,0xf72f5cd8d772f7e1,0x872f5cd6af25cd12,0xdf2fbb30df875cd,0xf10f72f4bcd18fe5,0x72bf9bb30df10f72,0x72f9611ef24b728d,0xbcdfb288d79611ef,0x5c24bcdfb860ffb4,0xb6faf72f4bcdeaf2,0xb21b63b1bbb3b1b5,0x610f4b6603b041b4,0xc4b64b006689bf0f,0x21efd121ef3b5c05,0x60f4b64b6c53dfe1,0xc4bbcf64c0f4b64b,0xb4f121efb3fb3f45,0xb3f3bb3f1bb3f3b1,0x4b8cb3f4b3f3b1b4,0x5c4b9b48c10f410f,0xf48c60f4b3b8c5c4,0xf644b4c0f4bd121e,0xb0b2e1f5525c4bbc,0x51b5253b51cf2253,0x70b3b10f210f4b22,0xc0f4b225c25c4b8d,0xb3b60f4b57f2c0f2,0xbbb83a63b4b3b5c4,0x34b036ab0221ef1,0xf4b0e86df0c4f1e,0x221ef684688f0f01,0xb04be07df0221ef1,0x4b0c0f4b04b860f4,0x80bf2fe1f55f2f5c,0x8f557c859babf2f5,0x10f4b39fc4f8535f,0x84b28d70b810ff2f,0xfc0f4b2bdc0dff2f,0xf4b7c4b2b8c0ff2,0x4184b5c4b1c11ef6,0xdf452b0b0be1f055,0x150a45142b52b290,0x410f04b141101ac0,0xb0b10b3b0ba0110f,0x44b2b12b00b5c2b4,0xb12b5c14b2b0ac0f,0xb1babb81ba6004b2,0xc4b6e04b0063b7c3,0x3b3b004689bc5f03,0x4b04b60f060f0066,0xc3ba06013f4b0c0f,0x2e07c667c390dfa7,0x3bc5f03c04bae04b,0x4b04b0e06600663b,0x3b613f04b1e0c0f0,0x2ab681fbb9b81f5b,0x10f4b6609b04ab4b,0xf4b64b9c89bf0f6,0x3f013f4b64b00666,0xb64b6e53df3d23f1,0x3f45c4bcaf64c0f4,0x4b3f3bf121efb3fb,0xb4b3f62fb3f9b62f,0xf4b33fb3f4b3f9ba,0x433f4221ef44221e,0x413f4b460f4b9c9b,0xf433fc0f4b33f13f,0x221ef4bcaf644b23,5]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_4 : List EntM := [([w8,w5,w2,w19,w6,w0,w1,w4],8,1),([w8,w5,w2,w24,w3,w0,w4,w9],8,1),([w8,w5,w2,w24,w6,w0,w1,w4],8,1),([w8,w5,w2,w33,w0,w1,w4],8,1),([w8,w5,w2,w27,w3,w0,w4,w9],8,1),([w8,w5,w2,w27,w0,w4,w9],8,1),([w8,w5,w2,w3,w14,w0,w1,w4],8,1),([w8,w5,w2,w3,w21,w0,w1,w4],8,1),([w8,w5,w2,w3,w6,w0,w1,w4,w10],8,1),([w8,w5,w2,w3,w6,w0,w4,w9],8,1),([w8,w5,w2,w3,w0,w28,w4],8,1),([w8,w5,w2,w3,w0,w29,w4],8,1),([w8,w5,w2,w3,w0,w99,w4],8,1),([w8,w5,w2,w3,w0,w10,w9],8,1),([w8,w11,w2,w3,w0,w7,w1,w4],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_4 (decHints cap_H 766 [0xb54af6c2be1f552b,0x2b5ec56c59c59c72,0xb9c10f2b10f4b2b,0x2b60f2b60f4b28d7,0x11ef2b13f2b13f4b,0xb9c5c4b9b60f4b3c,0xef81fbb83a1b69c4,0x6df2e034b0366221,0x8f0f010f4bc6f0d4,0x1ef64660f4b04b1e,0x4bc07df6221ef722,0x55e2f5c4b0c0f4b0,0x87e2f53b1be2fe1f,0xb1bf8535aaf55285,0x8d70b810fe2f10f4,0xb2b860fe2f60f4b2,0xf4b24b219fe2f84,0x4184b5c4b6c11ef6,0x52775217f4e1f055,0x11ac070150a45142,0x7a0110f410f04b14,0x7170a60f44b2129c,0x125c14b20713f24b,0xabb881fa3b6004b2,0xb6e04b0068c9b81f,0xb9c9b89bf0f010f4,0xf0066004660f4b04,0x605c4b08221ef0c0,0xe68c9ba8cb8fa0,0xf010f04bae04b2e,0x4b04b0e0669c9bf,0x5525c04b3e06660f,0xb90df8b25256ce1f,0xdc5854cf8b255cd,0x4b8d0df2460df2c2,0x1d0b7d0df10f210f,0xfb72b60f4bd121ef,0xc4bcd4b2c0f4b23f,0xdf5c25c4b025c25,0xbe1f55d1fbaf4b5c,0xaf55cd83d1f5ab51,0xdf2c80dc583d1f57,0x9b10fd1f10f4bad0,0xf4b3b1d0bbd0df8,0xf4b9bfb70c11ef6,0x84bcd4b125c11efc,0xf4bccf5c4becfd1f,0xdf9c3b57c0df8d1,0x10f5db0df8e8f5c9,0xc3b60f3beafdd0df,0x60f4b5c0df9cc0f9,0x4bac0df5c1dcfccf,0xc20f3b1b20f20f5c,0x7fbbd90df820f9ce,0x4b84bf0434be0f34,0xfaf88f0fed0df10f,0xb89c60f4b3b4b83b,0xdf884bafc0f4b9c4,0x60f4b9c0df4b07c0,0x1fa5c4bac0df60f0,0x9b51f7c7c0b0b7c5,0xa0b4b0b7c8af2b7c,0xc2bacac4fac0b7c8,0xf10fac4b2bfd0dfa,0xb2e0dfaaf0f1e0d,0x1f4b0b2b0bdc0df8,0xb5b2ba0b60f2b4b5,0xc2b4b2ba8c0f84b2,0xf241fa0a4b2ba2b5,0xb7209f2a27723b41,0xdfac2ac7aca28a74,0x3e0df10fac4b20e0,0x219f874e0dfaa10f,0x4b727a860f84b25b,0xc24b2a7c0f24b41f,0x23b2b2640a4b2a25,0x2b20e64b226229b2,0xf610f64b2642626,0xf2b4b22b282664f,0x262c0f24b0e262b6,0xb26c121ef425c24b,0xdf44880df4040064,0xbb0e049af1e4490,0xcf4ac0dfdafbe04b,0x4b4e04caf43e04b,0xb55cd0e704b04b0e,0x357cf80fbb525750,0x9611ef4b74b17175,0x18f70b079611efbb,0x4b5c4bc0f4b60f4b,0xec0df4b0bf5cbb5c]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_5 : List EntM := [([w8,w11,w2,w3,w0,w1,w4,w12],8,1),([w8,w17,w2,w3,w0,w7,w1,w4],8,1),([w8,w17,w2,w3,w0,w1,w4,w12],8,1),([w8,w69,w2,w3,w0,w7,w1,w4],8,1),([w8,w23,w2,w3,w0,w7,w1,w4],8,1),([w8,w23,w2,w3,w0,w1,w4,w12],8,1),([w8,w100,w2,w3,w0,w1,w4,w12],8,1),([w8,w2,w76,w3,w0,w1,w4],8,1),([w8,w2,w101,w3,w0,w1,w4],8,1),([w8,w2,w19,w3,w0,w7,w1,w4],8,1),([w8,w2,w19,w3,w0,w1,w4,w12],8,1),([w8,w2,w70,w3,w0,w7,w1,w4],8,1),([w8,w2,w24,w3,w0,w7,w1,w4],8,1),([w8,w2,w24,w3,w0,w1,w4,w12],8,1),([w8,w2,w102,w3,w0,w1,w4,w12],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_5 (decHints cap_H 814 [0x1b0d0d4dd1bf30df,0xd30dda0df0dab0d,0x4d4dd0d9b9bf30df,0xeff30dfb611ef4d4,0x2bfdd80dd0ddb611,0xbf5c4d26f4d65f4d,0xff0ff30df4d84d0,0x8b5250b55cd0e0bf,0x1b52b0dfdb255d8f,0xb5c25c4b0b4bfb75,0x37df57f9221ef200,0x4bc0f4b20b60f4b6,0x45c25c4b45c4bd8f,0x1b0d0d43b1b5b64b,0x5b0d1b0d5b0d3b0d,0xc4d44d8dd0d52f5b,0xb2c05b5b05b5c5b5,0x3dfb221efa221ef3,0x26f4d5b5b65f4dc5,0xf5b4d64d48c5c4d,0x4f0b55cd0e0bf0ff,0xdb2b5db580f84f58,0xdc0bfb751b53b0df,0xf00b5c2b5c4b0b4b,0xa11efda11ef57f3b,0xf84f84f4bc91dfc,0xc4bc0f4be92df0b6,0xe0b04b45c2b5c4b5,0x6c5ab557c0b55cd0,0xb75354b0df02f7c5,0x4b0b4b410b0b10bf,0xb0b39ffd0df7c0b,0xf0c11ef60f4b0b4b,0xbc0f4bf33df1c11e,0xa04ba5c7c5c4b5c4,0xb0d0d8c1b0d0d483,0xd9baa0d30d5b0da,0xdfa84d44d45b8dd,0xef65f4d8c4d5b82e,0xfe33df1c11efc221,0x4da5c4d826f4dc4,0xd49b1baf0ff0fa4d,0xb0d9b0d0d8c1b0d0,0xdd0d9b2ca0d1b0d5,0xf0faf0f4d44d45b8,0x65f4d8c4d5b9bdca,0x21efd221ef1c11ef,0x92df26f4dc91dfe2,0xf2c4d04d2c5c4de,0x2cac2c520b0bf0ff,0x8f252590df2506bf,0x1d0b00b50ac8c524,0xf0b60f1d4b0b1d0b,0xc04b2dc020204b7d,0xf24b0e22c005c2c5,0x4b2025c24b202c0,0xf2cac2c0d2b0b0b0,0xf2b0d2b9bac0d06b,0xb0d0ac8c0d2b48,0x65f2b4d0b2b0b80b,0xf04d2b402b02c00b,0xb5b2bdc00f0f2cf0,0xb4d2b0acc0fac4d2,0x756c004d2b02b5c2,0xdb25528b5755cd0e,0xb22b1d75ab55b0df,0x13f213f4b74b60f4,0xdf3c11eff221ef07,0x5c4b24b7c0f4b437,0xd3b64b45c25c4b4,0xb0dab0d0d4ddab5b,0xd0d9b5b5b0dab0d5,0x3f4d44d65f4d9c8d,0x2c05b5b05b13f5b1,0x53df1321ef0321ef,0x3f5c4d5b5b26f4de,0xff0ff0f5b4d64d43,0x7e8ddf55cd0e7502,0xb0dfdb25db5e8ddf,0x2df5d0df1d75ab56,0xf4b74bdc760f4bc1,0xef3c11ef0713f213,0xbe91df3b11ef4b11,0xb7e8ddfe8ddfc0f4,0x1b04b45c25c4b5c4,0xf252552755cd0e75,0x1bf1d75357b0df80,0x4b74b41771760f4b,0xf4b74b770e0df27,0x3df6c11ef5c11efc,0x4ba5c25c4b5c4bd3,0xab0d0d4dd3a0d1b0,0x6f3c6f0d5b0d0d8c,0xf4d88dd0d9baa0dc,0xdfadd4d44d45b865,0xef26f4d8c4d5b4e0,0xdc33df6c11ef2321,0xf0c6f4dac32df5c4,0xa0d3bf0ff0fa4dc6,0xd0d8cab0d0d4ddab,0xd9b2ca0dab0d5b0,0xbc12df65f4d9c8dd,0xcac5fac5f4d44d45,0x11ef26f4d8c4d5bd,0xdf4321ef3321ef6c,0x2c4d04d2c5c4de91,0xf0ff0f]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_6 : List EntM := [([w8,w2,w3,w77,w0,w1,w4],8,1),([w8,w2,w3,w103,w0,w1,w4],8,1),([w8,w2,w3,w6,w0,w7,w1,w4],8,1),([w8,w2,w3,w6,w0,w1,w4,w12],8,1),([w8,w2,w3,w0,w84,w1,w4],8,1),([w8,w2,w3,w0,w7,w4,w9],8,1),([w8,w2,w3,w0,w1,w4,w16],8,1),([w8,w2,w3,w0,w4,w12,w9],8,1),([w8,w2,w3,w0,w4,w9,w18],8,1),([w34,w5,w2,w3,w0,w1,w4],8,1),([w53,w5,w2,w27,w0,w1,w4,w9],8,1),([w53,w5,w2,w3,w0,w1,w4,w9],8,1),([w35,w5,w2,w3,w0,w1,w15,w4],8,1),([w35,w5,w2,w3,w0,w1,w4,w10],8,1),([w35,w5,w2,w3,w0,w1,w4,w9],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_6 (decHints cap_H 833 [0x2c5fb7752a80df2b,0x248f250f60df2cac,0x2b202bfb750ac8c5,0xfb70702b60f2b4b2,0xb2dc0207c0ffb4b7,0xb22c0010f2c10f04,0x23bac004b2025c24,0xf60df2cac2c52775,0x8750ac8c5248f250,0xac60fac4b25b202c,0x20726f24b727070,0xc0010f2c10f04b24,0xf004b2025c24b2d,0x990df7e0f50cf0be,0xf55cde90dffbe0f5,0x9b0df8b0dfe0f55c,0xf4b3bf218f70b535,0xd0df2b39f60f1d60,0xfb1bfc0ffbc0f4b5,0xd4b19d0df18d0df2,0xad0df60ffb60f4bc,0xdf5ce0f5c4b5c4b0,0xd3b1b37f4bf4bdd0,0xdf837f0d9cec37f0,0xd30d6cf0d0d4f90,0x2bfdd80d52f9b37f,0x9b865f37f65f4d3b,0x9c826f37f26f4d9c,0x7f65f4d44d47d0df,0xd09b0bd0df8865f3,0x37f4d84ddd0df5c4,0x29b2523b2bf0ff0f,0xb0df2cac2c525b25,0x2b2b28250ac8c500,0xe202b60f2b4b20,0x4b2dc0202c0f24b2,0xf2cf0f04b2025c2,0xb5afbc004b2dc00f,0xc0bb64bb690dfbcb,0xbbbb00bbab0df0b,0x2e0464bfec0df04b,0x4b2e04660f04b04b,0x4b04b1e0c0f04b0,0xcf45c05c04b1e05c,0xd06f790df40d06f2,0xdf0e40d0a40d1440,0x14dd0df0bf0d1eb0,0x141440a65f44d06f,0x6f1440a26f44d06f,0xf004d06f145c14d0,0xa8c3ba5c5c414d06,0xb0df0a2e00e68c9b,0x4d2e0668804d00b,0xd1e0c6f06665f04d,0x5c04d4e026f04d04,0x80dfaf0f0f0f04d0,0xe00e68c890dfa8cd,0x29fbb0df0a00f0f2,0x5f0c5f0e066ed0df,0xf0f0e0660e0f0f0c,0xf0f064e0c5f0f0f0,0x3535303f355880e0,0x835d1fcb35891f35,0x9b9b3ab31b03ffb3,0x3fe0df9bd1fee0df,0x33b1b330f0df89b8,0x39babdc11ef0e31b,0xdfd1fec11ef0e3ab,0xe0df83ce0df83be0,0x81f1e591f00f556d,0xf56f56f9b556f9ba,0x4d11ef04d11ef75,0x11ef9c75f3f0df3e,0xd11ef01f0df09c7d,0x75f75fa8c81f75f5,0xf0208d11ef6d11ef,0xf556d6f7d11ef46,0x8a81f1e575f591f0,0xef75f56f56f8556f,0xc75f4f0df3e04d11,0x2f0df03b7d11ef9,0xfa8c81f75f5d11ef,0xf07076d11ef75f75,0x6f0208d11ef75f75,0xf552d6f7d11ef4,0x5755221e5252591f,0xdf200e2b6f56f25,0x372722326f0df67f,0x33df9d11efec11ef,0xf00f55603659f22d,0x856f8a0e53550591,0x1e0404df0056f56f,0xf33b01b81b88f0df,0x1ef5321ef8c9b662,0xd5f63707405df9d1,0x50591f00f5560203,0x56f56f856f88a31e,0xdf0e0c6f0d46df00,0x1f633b01b81b89f0,0x9d11ef6321efa8c8,0x46f02063707c07df,55027]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_7 : List EntM := [([w35,w5,w2,w6,w0,w1,w4],8,1),([w35,w2,w3,w0,w7,w1,w4],8,1),([w35,w2,w3,w0,w1,w20,w4],8,1),([w35,w2,w3,w0,w1,w4,w12],8,1),([w54,w5,w26,w3,w0,w1,w4,w9],8,1),([w54,w5,w2,w3,w0,w1,w4,w9],8,1),([w36,w5,w2,w3,w0,w1,w15,w4],8,1),([w36,w5,w2,w3,w0,w1,w4,w10],8,1),([w36,w5,w2,w3,w0,w1,w4,w9],8,1),([w36,w5,w3,w6,w0,w1,w4],8,1),([w36,w2,w3,w0,w7,w1,w4],8,1),([w36,w2,w3,w0,w1,w20,w4],8,1),([w36,w2,w3,w0,w1,w4,w12],8,1),([w5,w11,w2,w3,w0,w1,w4,w52],7,2),([w5,w11,w2,w3,w0,w1,w10,w9],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_7 (decHints cap_H 720 [0xef8377b911ef3788,0x7e2f70611ef8b911,0xf52f9b3831b9fb38,0x3bf0df52fe2faf0d,0xf8383831b33b1b88,0x11ef0e3ae2f35f0d,0xf783836f0dfe2f9d,0x7557757575775791,0xdf77d911ef1e7575,0x8e70e32380f32af0,0x33dfb711ef1a11ef,0xdf037f0df020322d,0x5005291f90f038f0,0x5590fa90f2525252,0x1ef90f90f7321ef0,0x25b2bf0df90f2832,0xa2290f2021f0a45f,0x11ef1a11ef020a22,0xdf02241f2d33dfb7,0xf39f0df0e02027f0,0xddd0d030d3f711e,0x11efdd3dd30da0d3,0xb83322f22fddddf7,0x3ddab31b38331b31,0x11ef9321ef0e3aab,0x2df36a3abc33df9d,0xac6f038f0df060c3,0x91f503f5569f0df0,0x3b503f3ba1b591f5,0xdd11ef85f03f03f,0x5fef0df3e0dd11ef,0x7c1b85fed11ef3b8,0x1effd11ef85f85fa,0x11ef0cf0df03b0e1,0x11efaa11ef06c01e,0x5585f03f556d6f0e,0x503f8a1b591f591f,0xdd11ef85f03f03f8,0x1ef3b85fff0df3e0,0x5f85fa7c1b85fed1,0x85f00b00bfd11ef8,0xf0df03b0e11ef85f,0x11ef06c01e11ef0d,0xf552bd6f0e11efaa,0x91f552b91f552b03,0xb91f91f0b552b2b5,0xb00e2bb6fc4f03f2,0x7c2b101df6201df2,0x1efdc11ef30b2b0b,0xf7c6c3abf33df2e1,0x1f55003f55603659,0x803f8a591f91f359,0x1df3e0c4f03f03f,0x11efa0f8c3b61b83,0x8ab30b00b605df2e,0xdf3b321ef639b0ab,0x55003f55607c0e74,0x803f88a3591f591f,0xe86df00c4f03f03f,0xfa7c1b68401df1e0,0xbe07df2e11ef94,0x6c0639b0ab8ab30b,0xb88e76df3aa11ef0,0xef830b0b1611ef30,0xf2f0b1611ef81611,0x4f383abc1f1d380b,0xf9bf2f501df9b9bc,0x83ab39bab883601d,0x37cf2f3001df8383,0x101dff2f2e11ef0e,0x1f0b50b50b0b8383,0xb550b0b91f0b50b9,0xb04f1e0b50b04f0,0xa11ef8e0b501df0b,0xc3ab3abf33df16f9,0x1df07c032b7c0e37,0x1f50e03301df0320,0xc91f2b52b91f2b5b,0x3f055b1fab1f2b57,0xfb1f2bc3fb1fb1fc,0xb7c7c2bb1f2b601d,0x6f9a11ef02b0a2b2,0xa92f7c5b2bf33df1,0xf02b2b51f7c021f0,0x1df0e07c02b201d,0x8f711ef30d30d034,0x83830daf711ef30d,0x33b1b833cbcb880d,0xf2e11ef01f0e3a1b,0x3ab3abc4f31be33d,0x1df06036a3ab383,0xf1714f401df0a033,0xf0ee6fe5f70bb01d,0xf049b5d5f5c7e11e,0x21efe5fbbd6fc01d,0x38fdaf7711ef0ee3,911]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_8 : List EntM := [([w5,w11,w2,w3,w1,w15,w4,w10],7,2),([w5,w11,w6,w0,w1,w15,w4],7,2),([w5,w11,w6,w0,w1,w4,w10],7,2),([w5,w11,w6,w0,w1,w4,w9],7,2),([w5,w17,w2,w33,w0,w1,w4],7,2),([w5,w17,w2,w33,w1,w4,w10],7,2),([w5,w17,w2,w27,w0,w1,w4],7,2),([w5,w17,w2,w3,w1,w10,w9],7,2),([w5,w17,w19,w6,w0,w1,w4],7,2),([w5,w23,w3,w14,w0,w1,w4],7,2),([w5,w23,w3,w6,w0,w1,w15,w4],7,2),([w5,w32,w2,w33,w0,w1,w4],7,2),([w5,w32,w19,w3,w0,w1,w4],7,2),([w5,w32,w19,w3,w1,w4,w10],7,2),([w5,w32,w33,w3,w0,w1,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_8 (decHints cap_H 448 [0xbbd01df8f6df662f,0xef5c0ef321efe5f3,0xe2b6f58fd5fae11,0x6df2021dfebf244f,0xcd27d1e21c72728f,0x55b01df3d01df59f,0xcbcb5c2cbcb1ee6f,0x80f8f11dfd11df55,0x62f321df221df44f,0xe81c79b70e89b9b,0x1df7d701df801df,0x5b01dfcdc01df32d,0x54beafcbcb1ee6f5,0x4f80f872fe11df1e,0x81f9b521df421df4,0xf8872f1c79b7872f,0xdf72f7d901dfa01d,0x5d6f3cdb01df2c01,0xfaf72fcbcb1ee6f5,0x2621df11202111e5,0x16c53df11201e276,0x54b21e4c1e0c550e,0x2f721df11648c8c5,0x3fb3f141169cab46,0x21ef5021ef1e0cb,0x760e202021e54b45,0x566c53df2ec201e2,0x4b2cbcb75f21e0c5,0xb3b641b9b6448c55,0xef82f82f44644641,0x21ef0421ef1e4811,0xf38f82f82fbcf404,0xdf83fe9f83f83f38,0xf283f2770b3b2821,0x53b23bc53df11b83,0x6c554b23e4c0c0c5,0xf6c02f4b7df6cc4f,0xc830b6c6c82b921d,0x2f001df6c5582b07,0xdf554b2b1e0c32f3,0x9f2b7c2bab0b2a21,0xfaf11ef101dfe5f5,0x154fcb5c7e11eff1,0x42119c7001011001,0x55010044119c3b00,0x16c554b41e4c1e0c,0xb62bb21df1106c1,0xdf1101b2b6c16c6c,0x3e4c0c0c55116e53,0x116433f33f554b2b,0x41161b43b1bc21df,0x1efb021efb3fb3f1,0x1101e54b41e4cb02,0xb110e3b0b000e100,0xc55010044110042,0x554b43e4c0c]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_9 : List EntM := [([w5,w32,w33,w0,w1,w4],7,2),([w5,w26,w2,w27,w0,w1,w4],7,2),([w5,w26,w19,w3,w0,w1,w4],7,2),([w5,w26,w27,w3,w0,w1,w4],7,2),([w5,w26,w27,w0,w1,w4],7,2),([w5,w2,w19,w3,w1,w10,w9],7,2),([w5,w2,w24,w14,w0,w1,w4],7,2),([w5,w2,w24,w6,w0,w1,w15,w4],7,2),([w5,w2,w3,w14,w0,w1,w4,w108],7,2),([w5,w2,w3,w14,w0,w1,w4,w10],7,2),([w5,w2,w3,w14,w0,w1,w4,w9],7,2),([w5,w2,w3,w14,w1,w15,w4],7,2),([w5,w2,w3,w14,w1,w4,w10],7,2),([w5,w2,w3,w86,w0,w1,w4],7,2),([w5,w2,w3,w21,w0,w1,w15,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM cap_T cap_d_9_9 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_9 (decHints cap_H 400 [0xf3b01102e1011011,0x4411004411e01d,0x1e4c0c0c550e02e1,0xa2629c77e0554b4,0xb550e0a8c669c3b0,0x5f9cf1ff1fdf0df3,0xc06c6c554bacbcb7,0xb7c6c6c0b62b6c06,0x566e53df6c1b01b2,0x554b2b3e4c85f6c5,0xa7c66c0e3b0b7e0,0x85f3b550e0a8c660,0xbcb32f32f2f0df9c,0xf01df3bce0554bac,0x6600a8c6600a8c66,0xdf85fcf0df552e0,0x3f554bacbcb75f1f,0xb64ab6449c9b6443,0x421ef82f82f4464a,0xfcaf41ebd2421ef2,0x80f2238f38f82f82,0x200e283782d21df2,0xc5f0df2f1ff1f558,0x722e21df554b21e0,0xf0df61fe5f59f0e2,0x4fcb5c7e11eff1f6,0xb26c031df331df05,0xe11efde11efe5f88,0x31df05d5f4b0c0ce,0xe5f8b8b26c131df4,0xc0cee11efde11ef,0x31df531df05d5f4b,0xf111df08b0bb26c2,0xde11efe5fd6f011d,0x46fbaf0c0cee11ef,0xdf831df2eb22b6f5,0x9fcd8b27d2b1c731,0xff1ff1f55011df65,0xcbcb5c20c0c32f32,0xfeb8631dff21df55,0x11c3b81a31df931d,0x1df38bb11df7d9c8,0xf1fb3fb3f011df11,0xdf0c0c32f32ff1f,0xdf22020dc1e54b5c,0x18b220b72b271b31,0xff1f55211df032cd,0x54b21e0c32f32ff1,0xb1bf31df041dfac5,0x11df411df59f131a,0x6f11ef5f11efe5f3,0xfcb5c7e11efbe0df,84]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_10 : List EntM := [([w5,w2,w3,w21,w0,w1,w10],7,2),([w5,w2,w3,w21,w0,w1,w9],7,2),([w5,w2,w3,w25,w0,w1,w4],7,2),([w5,w2,w3,w25,w0,w1,w4,w10],7,2),([w5,w2,w3,w31,w0,w1,w4],7,2),([w5,w2,w3,w31,w0,w1,w4,w9],7,2),([w5,w2,w3,w6,w74,w0,w1,w4],7,2),([w5,w2,w3,w6,w0,w1,w4,w52],7,2),([w5,w2,w3,w6,w0,w1,w10,w9],7,2),([w5,w2,w3,w6,w1,w15,w4,w10],7,2),([w5,w2,w3,w79,w0,w1,w4],7,2),([w5,w2,w3,w109,w0,w1,w4],7,2),([w5,w2,w3,w50,w1,w4,w10],7,2),([w5,w2,w3,w110,w0,w1,w4],7,2),([w5,w2,w3,w51,w1,w4,w10],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_10 : LevelM cap_T cap_d_9_10 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_10 (decHints cap_H 433 [0x1dfebe31dfc31df8,0xb1c0e3b1b241df14,0xf911df8b37d0e9ba,0x1ff1f55311df411d,0xbcbce0df832f32ff,0x1fd31df8554bccfc,0xb3b441df341dfebd,0xd347d9bab9b1c3b1,0x1f55311dfd1fd6fc,0xde0df832f32ff1ff,0xdc557c0dfd1fcbcb,0x41df641df0541df0,0x3b713b1701df0e87,0xd18b889c0b79c788,0x1df611df03a11dfc,0x32f32ff1ff1f5551,0x41df0554bdcf1e0c,0x9c9c13b3b1801df8,0xcaf11ef61fe5f88,0x941df0dc5d5f4b0c,0x1df0e8d1fa41df0,0xc78d1f3b70b3b0b9,0xfcd18b8d1f9c0b79,0xff1f55711dfbb3d1,0xdf8e0df32f32ff1,0xdf0554bd1fcbcb9e,0xbb9c03b0a01dfb41,0x11ef61fe5fd6fd1f,0xdf8811efae0dfaf,0xb2c41dfeb546f9c,0xe5fe0fcd3df7d8b7,0xf70ff1faf11ef61f,0xbb01dfeb54f4b70,0x11df311df4011df7,0x1faf11ef61fe5f18,0x1df5d5f5c7e11eff,0x11df4111df9c3bc0,0xfe5fe0fd6f711df5,0xef95f8f11ef7f11e,0xf38f38fac0df7711,0xdf211df4ec1bd01d,0xfe5f3e0f611df411,0x5c9e11efaf11ef61,0xdbdc58fd5fae11ef,0x6c82d41df8bdb08b,0x7cd3df1c0bc11df2,0x82008b371e54df7d,0x8b32f32ff1ff1f55,0xdc554b2cbcb7e0df,0xb2e41df8bdb08bdb,0xdf7d7cd3df1c0b25,0x8c2bbbb8b30b1e54,0x8b32f32ff1ff1f55,0x8c554b2cbcb6e0df,0x1c418f41df4eb8c4,0xb3f4434e54df462f,0xf5021eff1ff1fb3f,0xc1e54b40c0c5021e,0x2051df8bdb08bdbd,0x7d7cd3df1c0b6c5b,0xf2bbbb8b371e54df,0x32f32ff1ff1f5533,0x554b2cbcb5e0df8b,0x151df450f33f433f,0x4347d41cd3df41b8,0x1efb021efb3fb3f4,0x4b44c4c32f32fb02,485]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_11 : List EntM := [([w5,w2,w3,w0,w1,0xffffccccff00cc00,w4],7,2),([w5,w2,w3,w0,w1,0xfffff0f0ff00f000,w4],7,2),([w5,w2,w3,w0,w1,w87,w4],7,2),([w5,w2,w3,w0,w1,w40,w4],7,2),([w5,w2,w3,w1,w59,w4,w10],7,2),([w5,w2,w3,w1,w60,w4,w10],7,2),([w5,w2,w6,w0,w1,w60,w4],7,2),([w5,w2,w6,w0,w1,w29,w4],7,2),([w5,w3,w6,w0,w1,w59,w4],7,2),([w5,w3,w6,w0,w1,w28,w4],7,2),([w5,w6,w0,w1,w75,w4],7,2),([w11,w2,w3,w0,w7,w1,w4,w10],7,2),([w11,w2,w3,w0,w7,w1,w4,w9],7,2),([w11,w2,w3,w0,w1,w20,w4,w10],7,2),([w11,w2,w3,w0,w1,w15,w4,w12],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_11 : LevelM cap_T cap_d_9_11 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_11 (decHints cap_H 419 [0xb8a02b0dc2b2bc4f,0x118b2b7d71c12b12,0x2ff1ff1f55032b0b,0xc0c4b2bcbcb32f3,0x21c0b8a020dc2255,0x550327118b27d727,0xcbcb32f32ff1ff1f,0x20dc22554c4c4b2,0x18b8b7d71c1351df,0xff1ff1f5503b11df,0xc0c5c2cbcb32f32,0x1df0dcd1f251df55,0xab1c0b3b0b1b8045,0x11df18bd1f7d79b7,0x32ff1ff1f55bb339,0x66fecfd1fcbcb32f,0xb3b48c8c455570df,0xf11ef430e462f411,0x1ef9e11ef4f11ef4,0x45421ef5421ef9e1,0x8f7811ef7811ef5c,0x41b9c433f33f41e5,0xf4f11ef430e4162f,0x421ef6421ef4f11e,0x3f47421ef7421ef6,0x58f8421ef8421ef1,0xb20b2b29c0e2b1e,0x3ff3f39cfb6c0e2b,0x11efcf11ef1ef4ff,0x1ef9421ef13f2bcf,0x2f551dff3ff3f942,0x20be2f1b28651dfe,0x2e2fe7ddf2e2f80b,0x4ff3ff3f336ce2fa,0xfcf11efcf11ef1ef,0x3ff3fd9f88f19fe2,0x3b2e2727223b0e2f,0x1ef2a11ef2a11ef3,0x421efb421ef1ea42,0xc421efc421ef5c2b,0xfc4f2a11ef2a11ef,0xb2b8851dff2f751d,0xdf7cf2f872b7f2fa,0x332f2f7c7cf2fc7d,0x21ef2a11ef2a11ef,0xb421efb421ef1ea4,0xef87ff6fdc0dff2f,0xdb30df2a11ef2a11,0x2fcd951dfc50df27,0xfcd7d28831c272f7,0xcd7d37d72f1c7d72,0x372f3831cc11df22,0xff4ff4ff3ff3f1c8,0xef72fcf11efcf11e,0xd421efd421ef9611,0x11df17062ff3ff3f,0xef11ef0e05f370bd,0xdf1c7bb5d5f4b5bf,0x5fd6f14f270be11,0xec0df5bf1911ef0e,0x11df120a30df546f,0xee421ef14fbb22bf,0xf811ef10fae11ef0,0x21df11b8f6df5d5f,0xeb2f14fc32df59f0,0x21efcb5c7e11ef0,58865]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_12 : List EntM := [([w11,w2,w3,w0,w1,w30,w4],7,2),([w11,w2,w3,w0,w1,w4,w10,w16],7,2),([w11,w2,w3,w0,w1,w4,w16],7,2),([w11,w2,w3,w0,w1,w4,w9,w18],7,2),([w11,w2,w3,w0,w1,w4,w18],7,2),([w11,w6,w0,w7,w1,w4],7,2),([w11,w6,w0,w1,w20,w4],7,2),([w11,w6,w0,w1,w4,w12],7,2),([w17,w2,w19,w3,w7,w1,w4],7,2),([w17,w2,w3,w77,w0,w1,w4],7,2),([w17,w2,w3,w0,w1,w30,w4],7,2),([w17,w2,w3,w0,w1,w4,w16],7,2),([w17,w2,w3,w0,w1,w4,w18],7,2),([w17,w2,w3,w7,w1,w4,w10],7,2),([w17,w2,w3,w1,w20,w4,w10],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_12 : LevelM cap_T cap_d_9_12 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_12 (decHints cap_H 400 [0xbf2f7f0212bbcd12,0xcb3e05f14fbb84fe,0x1b5504f04f5cbbcb,0xf42f1b221df142f0,0x5d5f4dae11ef0eb2,0x3142f0e342f142f5,0xf14f42f14f321df3,0x1e54d0bfcbcb3eb2,0x4f21f421df0b4f8c,0xf0911ef0eb2fd6fb,0x30df44b4f5546f29,0xdf50feb014f0b4ff,0x4ff30df14f14f521,0xff30dfcbcb3eb2f1,0xe7951df5e71e5f0,0xd37dcd7dfb7dfbfb,0xf44fcdd11df32cd7,0x11df3321df44f3eb,0x54b18f1ecb1e05fe,0x44f272f2cd290f25,0xb72fcdeb290f90f2,0x72fcdebfcf44febe,0xcdf11df2ebf44f22,0x521df44fb30df72f,0xf72fcbcb1ee421ef,0xb3dd1b55c3fc3f10,0xcf383dd1b3dd3831,0x21df8cf3eb38338,0xcf83321df44f9b83,0xcb1eb2f521df44f8,0xfb8b8b1e54d2bfcb,0xb1c1b8b437df7d8b,0xdf821df21b637df8,0xc1e0c1b221b8bb10,0xb8b8b7d7554b23e4,0xc53df11c20328b0d,0x1e5d1e0c1b1b211b,0x22cd22554b2cbcb,0x12f7f84f6f6df112,0x5d1e0c11a20dfd8f,0x504f04f5c2cbcb5d,0xdf111b0341b342f5,0xc1106f11b11b637,0x54d4cbcb30f30f1e,0x66065b450fb4f1e,0x12e6c53df4eb92f0,0x5bcbcb30f30f1e0c,0x11b1b3462f1e5f0f,0xcd8f42e1621df121,0xdf1e54b41e5d1e0,0x48c84f92f8c8c4a3,0x21ef1e0c160e4eb,0x3fc3f10f45021ef5,7772]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_13 : List EntM := [([w17,w2,w3,w1,w4,w10,w16],7,2),([w17,w3,w6,w0,w7,w1,w4],7,2),([w17,w3,w6,w0,w1,w20,w4],7,2),([w69,w3,w6,w0,w7,w1,w4],7,2),([w95,w2,w3,w0,w1,w30,w4],7,2),([w23,w2,w3,w0,w1,w30,w4],7,2),([w23,w2,w3,w0,w1,w4,w16],7,2),([w23,w2,w3,w0,w1,w4,w18],7,2),([w23,w3,w6,w0,w7,w1,w4],7,2),([w23,w3,w6,w0,w1,w20,w4],7,2),([w32,w2,w3,w0,w1,w4,w16],7,2),([w32,w3,w0,w7,w1,w4],7,2),([w32,w3,w0,w1,w20,w4],7,2),([w32,w3,w0,w1,w4,w12],7,2),([w32,w3,w0,w1,w4,w16],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_13 : LevelM cap_T cap_d_9_13 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_13 (decHints cap_H 437 [0xdf11b0e11b1b341b,0x30f1e0c106f41721,0xb2770b3e54d430f,0x10e2e9f821df83f2,0x1e5d0c0c1b21b21b,0xe290f22554b21ecb,0x2f92f2221f84f213,0xf2cbcb1e67f0c0c9,0xb770b55c3fc3f10,0xbe92dfe9fe9f0beb,0xdf1e92df180f80f1,0x9d9d1beb1b84fc91,0x2554b3bf1ecb1e5d,0x7f84f212022cd112,0x5d1e0c1159fd8f1f,0x504f04f5c2cbcb5d,0xf11007ccd1250f25,0x3df0e0f7ff7fa21d,0xd9d201dff7f07cf3,0x4f5c7ccbcb5d5d9,0x1b1b3a310e35504f,0x1df30030e33df33,0xacbcb30f30feded3,0xfa44650fb4f1e54d,0x21f0e33df008c692,0xfeded401df21f060,0x1e5f0facbcb30f30,0xbab751df0e0b770b,0x7c02f921df6c0e3a,0x5d501df0b3a21df3,0x22b554b39f1ecb1e,0xf92f2bb1ff2f290f,0xf2f0a7c7c92f2b21,0x601dfb1f92fa21df,0xf10ff2fcbcb1e67f,0x41b11342f55c3fc3,0xb110041b111b1b03,0xbcb30f30f1e0c111,0xb2e10b0b1e54d4c,0x1b2b0e1b21df11e,0xcb5d5d0c0c007e10,0xb12bb1f2b554b41e,0xb1e042b12b2e02b2,0xf0c0c2e010110142,0xc3f10f4cbcb67f67,0x2e0a1b10e1b55c3f,0x11010141e01b416,0xcbcb30f30f0c0c2e,0x41b111b1b1e54da,0x4e1001b41c21df10,0xb30f30f0c0c0e100,0x1e54d4cbc]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_14 : List EntM := [([w26,w2,w3,w0,w1,w4,w18],7,2),([w26,w3,w0,w7,w1,w4],7,2),([w26,w3,w0,w1,w4,w12],7,2),([w26,w3,w0,w1,w4,w18],7,2),([w2,w76,w19,w3,w0,w1,w4],7,2),([w2,w19,w3,w0,w1,w30,w4],7,2),([w2,w19,w3,w0,w1,w4,w16],7,2),([w2,w19,w3,w0,w1,w4,w18],7,2),([w2,w19,w3,w7,w1,w4,w10],7,2),([w2,w19,w3,w1,w20,w4,w10],7,2),([w2,w19,w3,w1,w4,w10,w16],7,2),([w2,w19,w6,w0,w7,w1,w4],7,2),([w2,w19,w6,w0,w1,w20,w4],7,2),([w2,w70,w6,w0,w7,w1,w4],7,2),([w2,w96,w3,w0,w1,w30,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_14 : LevelM cap_T cap_d_9_14 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_14 (decHints cap_H 391 [0xf21f00a44650fb4f,0x1f060a1e0a8c6692,0x30f30fededff0df2,0xc8e0b1e5c5facbcb,0x7c7c001b7c001b6,0xc1ecb5d5d85f0b7e,0x2e0a1b60e1b554b7,0x660e0c6f01b8c1b6,0xcb30f30f85f3b7e0,0x6692f21f1e54dacb,0xe62e0aa8c6600a8c,0xf30f85fef0df4e00,0xc0b1e5c5facbcb30,0x708bdb8b4b7df6c1,0xe53df11c0328bec2,0x554b23e4c1e9dec2,0x11022cd84f22beb2,0xd11130df2124f6df,0x4f04f5c23e4c9d9,0x3442f11bec342f55,0xd114142f437df110,0xb4f1e54d43e4cede,0xf0066065b4645feb,0xeded11e6e53df450,0xc62f1e5f0f5b3e4c,0xe162f34b21df11be,0xe54b43e4c9d9d244,0xe33f4445fa30df1,0xefb021ef164450f4,0xf4221ef41e4cb021,0xf11bec1b1e5c3fc3,0xd1440e1ab341c21d,0xe73e54d41e4cede,0xb2be9f821df83f1b,0xc2bec6cab1fb72ba,0xb554b2b5e4c9d9de,0xaf2b12e2b290f22,0x68f68f45f45f2b2b,0x5c3fc3f10f2b3e4c,0xbc12dfe9fe9f0e75,0xc12df1fb750f7abe,0xbebabe8ddfe91df1,0xdf1ecb1e5d9d9de,0x1184f2beb2554b5d,0xf212fb9df21022cd,0xf5c23e4c9d9d1159,0x5504f04]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_15 : List EntM := [([w2,w24,w3,w0,w1,w30,w4],7,2),([w2,w24,w3,w0,w1,w4,w16],7,2),([w2,w24,w3,w0,w1,w4,w18],7,2),([w2,w24,w6,w0,w7,w1,w4],7,2),([w2,w24,w6,w0,w1,w20,w4],7,2),([w2,w33,w3,w0,w1,w4,w16],7,2),([w2,w33,w0,w7,w1,w4],7,2),([w2,w33,w0,w1,w20,w4],7,2),([w2,w33,w0,w1,w4,w12],7,2),([w2,w33,w0,w1,w4,w16],7,2),([w2,w27,w3,w0,w1,w4,w18],7,2),([w2,w27,w0,w7,w1,w4],7,2),([w2,w27,w0,w1,w4,w12],7,2),([w2,w27,w0,w1,w4,w18],7,2),([w2,w3,w14,w111,w0,w1,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_15 : LevelM cap_T cap_d_9_15 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_15 (decHints cap_H 450 [0x2cd1284fe21dfeb2,0x2d33df0e0221100,0xcb5d5d7f0df29d9d,0x1e35504f04f5c2cb,0x3df3342f42fa3130,0xeded0c6fc32df0c3,0xcbcb30f30f8f0df3,0x1f21febb4f1e54da,0xc33df008c6a44602,0xf9f0dfb4feded060,0x1e5f0facbcb30f30,0x51df0e73380f20e7,0x1df3280fd21df235,0xd9daf0df79d9d3e2,0xf22b554b1bf1ecb9,0xfe2f2b21f45f290,0x21dfe2f0aa2fcf29,0xdf90f68f68f21fe,0xfe2fcbcb68f68fbf,0x2f342f55c3fc3f10,0x1103442f0e11bec4,0xc6fc32df1100442f,0x71e54d43e4ceded1,0x700ec20e1621df17,0x43e4c9d9d007e16e,0x21e0421290f2554b,0xe0101101422e0221,0xf10f41e4c68f68f2,0xec416ecab55c3fc3,0xf0142e0aab1ab1e0,0xe0c6f001101c32d,0x2f1e54da1e4ceded,0x100ec41721df1ec4,0xc32df0e100442f2e,0xe4ceded0e1c6f001,0xfb4febb4f1e54d41,0xa8c6600a4460a45,0x4f0dfb4feded061e,0xe5f0facbcb30f30f,0x6e700ec200ec2771,0xecb75f79d9d7e022,0x8cec6ecab554bac1,0x662e0aab6ab1e0ec,0xcbcb75fddeded7e0,0x8c6645fb4f1e54da,0xe600a8c662e0aa,0xcb75f3f0dfeded4e,0xc1c1c8b1e5f0facb,0xbdb0328b27d7d8b6,0xdf21df2031df2fb8,0x554b23e0c5d5d9d9]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_16 : List EntM := [([w2,w3,w14,w0,w7,w1,w4],7,2),([w2,w3,w14,w0,w1,w20,w4],7,2),([w2,w3,w14,w0,w1,w4,w12],7,2),([w2,w3,w14,w7,w1,w4],7,2),([w2,w3,w112,w0,w7,w1,w4],7,2),([w2,w3,w21,w0,w7,w1,w4],7,2),([w2,w3,w21,w0,w1,w20,w4],7,2),([w2,w3,w21,w0,w1,w12],7,2),([w2,w3,w6,w0,w7,w1,w15,w4],7,2),([w2,w3,w6,w0,w7,w1,w4,w10],7,2),([w2,w3,w6,w0,w7,w1,w4,w9],7,2),([w2,w3,w6,w0,w1,w20,w4,w10],7,2),([w2,w3,w6,w0,w1,w15,w30,w4],7,2),([w2,w3,w6,w0,w1,w15,w4,w12],7,2),([w2,w3,w6,w0,w1,w30,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_16 : LevelM cap_T cap_d_9_16 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_16 (decHints cap_H 429 [0x27d8b0b76c1c8b71,0xf2431df328b032cd,0x3e0c5d5d9d9d131d,0xb1e22bebeb2554b2,0x22db02000e2bbcdd,0x31df631df831dfeb,0xe0c67f67f68f68f2,0x31b55c3fc3f10f21,0x51df49c833ab3b83,0x31df00031df9b033,0xdfa31dfeb131df87,0xe0c30f30feded231,0xb7d1c1e54d7d0df1,0x921df31c21cdb1c8,0xf37dfb7ddb7d8b1c,0xb331df328b7dd21d,0xa31dfeb3831dfebd,0xc5d5d9d9d531df3,0xf1c71554b8d0df1e,0xb80fe8ddf7d0b702,0xbeb03ebcddcfb8bd,0xdf1ecb1e5d9d9de,0x71c1b1b70b554b9d,0xf31133137dabab0b,0xeb041dfc31df251d,0xd9d9dd31df241df3,0xdf1ecbee0df35d5,0xf0eb21feb0554bad,0x4d1fcd1250f0af50,0x1df041dfd1f0021f,0xf441df21febd1fe3,0xdf21f67f67f68f68,0xc3f10fd1fcbcbfe0,0x31b33b1b1e355c3f,0x3ab3ab39bab0e31b,0xeb9bf31dfbbf8383,0xd441dfebbbf241df,0xb0f0df830f30fede,0xb20d0d4dbd0dfcbc,0x21efebd7f12bb270,0x1911ef9d8021efc0,0x1dfd811efcb5c5bf,0xdf431df7ec0b1bd1,0xc021ef31641dfc31,0xbfef11ef9d8021ef,0xf70be11df5d5f4b5,0xa41dfd31dfbb531d,0x21efd6febc41df7d,0x1911ef9d8021efc0,0xff11df546f4bf5bf,0x631df90f45fb1f92,0xbe0f1741dfe31df4,0x1ef68faf11ef61fe,0x5d5ff811ef10fae1,0x21ef59f12bb22b22,0x7e11ef9d8021efc0,0x21dfd811efcbcb5c,0xb31df4731dfec1b0,0xebc32df59ff31df1,0xefed7121ef6121ef,0x5f1021efcb5c7e11,0x1dfebeb2ebf2f7fe,0xebe21dfeb50f2ba2,0xbebbbcdeb1831df2,0xd9debe0f0041df1e,0x4f5ce0fcbcb1e5d9,0x5504f0]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_17 : List EntM := [([w2,w3,w6,w0,w1,w4,w10,w16],7,2),([w2,w3,w6,w0,w1,w4,w16],7,2),([w2,w3,w6,w0,w1,w4,w9,w18],7,2),([w2,w3,w6,w0,w1,w4,w18],7,2),([w2,w3,w50,w0,0xffaaeeaaffaaeeaa,w1,w4],7,2),([w2,w3,w50,w0,w7,w1,w4],7,2),([w2,w3,w50,w0,w1,w4,w12],7,2),([w2,w3,w50,w7,w1,w4],7,2),([w2,w3,w51,w0,0xffaafaaaffaafaaa,w1,w4],7,2),([w2,w3,w51,w0,w7,w1,w4],7,2),([w2,w3,w51,w0,w1,w4,w12],7,2),([w2,w3,w51,w7,w1,w4],7,2),([w2,w3,w74,w7,w1,w4],7,2),([w2,w3,w0,0xffaacc88ffaacc88,w7,w1,w4],7,2),([w2,w3,w0,0xffaaf0a0ffaaf0a0,w7,w1,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_17 : LevelM cap_T cap_d_9_17 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_17 (decHints cap_H 457 [0x1dfecec1b1b221df,0x1ef1841df141df93,0xe11efed7121ef612,0xb321df3355d5f4da,0x31df3eb33ec1b331,0x1df0e306f1a31df1,0xe30fededeb1eb324,0xf1e54ddd0dfcbcb1,0x41df8c45f92f421d,0x6121efd6f0b41df3,0xdf0911efed7121ef,0x1df50feb5546fed0,0xf45feb92feb92f52,0xebeb231dfeb21f50,0xb0441df21febeba4,0x1e30fededeb37f0e,0x8b21e5f0f37fcbcb,0x28be54df1c8b1c1c,0x9d5b28c21ddb8b03,0x2554b23e0c5d5d9d,0xb11c8b7d71c8b1c1,0x5d9d9d424328b030,0x331b8554b23e0c5d,0xb5b035b4e54df3ab,0xbf41dfeb48c5b005,0xb1e0c30f30feded5,0x1c8b1d1c1c1e54d5,0x1c8b1c31cd8f1cdb,0x328b1c31cd8f1cdb,0xfeb3a20dfebd8f8c,0x5d9d9da20df3f41d,0xb554ba20df1e0c5d,0x7d7d8bcd3df1c8bf,0x233f2fbdb8b0328b,0xb23e4c5d5d9d9d5b,0x7d71c8b1c0bfb554,0xd424328b03717d8b,0x554b23e4c5d5d9d9,0x5b433abcd3df31b8,0xf433f5b005b5b03,0xf30feded5b151df5,0xd1c1e54d5b1e4c30,0xc31c21cdb1c8bfb7,0x7d37dfb7ddb7d8b1,0x30df50fdb33f328b,0x130df3151df50f31,0x30df1e4c5d5d9d9d,0xb6c8bc41df2554b1,0x220db28b002b20d,0xe0db00db008b28b0,0xac1e70f5d5d9d9d1,0x784f1c1c180f554b,0x1dc1ddb8be92df7d,0x5d5d9d9debeb030b,0xfb554b2b1e9dcbcb,0x8b7d7d7c12df1c0b,0x9d50f20371dcfbdb,0xb21e5dcbcb5d5d9d,1364]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_18 : List EntM := [([w2,w3,w0,w7,w1,w75,w4],7,2),([w2,w3,w0,w7,w1,w59,w4],7,2),([w2,w3,w0,w7,w1,0xffffcc88ffffcc88,w4],7,2),([w2,w3,w0,w7,w1,w97,w4],7,2),([w2,w3,w0,w7,w1,w28,w4],7,2),([w2,w3,w0,w7,w1,w60,w4],7,2),([w2,w3,w0,w7,w1,0xfffff0a0fffff0a0,w4],7,2),([w2,w3,w0,w7,w1,w98,w4],7,2),([w2,w3,w0,w7,w1,w29,w4],7,2),([w2,w3,w0,w1,w59,0xffffeeaaffffeeaa,w4],7,2),([w2,w3,w0,w1,w59,w4,w12],7,2),([w2,w3,w0,w1,w28,w62,w4],7,2),([w2,w3,w0,w1,w28,w4,w12],7,2),([w2,w3,w0,w1,0xffffccccffff8888,w4,w12],7,2),([w2,w3,w0,w1,w67,w4,w16],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_18 : LevelM cap_T cap_d_9_18 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_18 (decHints cap_H 485 [0xb0e70e0b951df70b,0x331dbbb1d41df1c8,0xbb1ecb5d5d9d9d1c,0xb25505f05f9611ef,0xbd7fd8f8b7d70b10,0x34121db2db411d28,0x5c21ecb5d5d9d9d0,0xf84f0b0beb550c0c,0xe92df0b84f84f184,0xebdb11deb8bdb7d7,0x5d9d9d03eb1eb1db,0x559d9d5c2b1ecb5d,0x7c137d71c1c0b1b3,0x5d9d9d7c0b331313,0x55b7f34b7c1ecb5d,0xb61ddf0b0b751df,0x1df2b8b7c7d77c1e,0x33a12b1db7c7c1e4,0x7c1ecb5d5d9d9dbb,0xb2b55a7f2bfd0df,0xfb28bd7f28b0e71c,0xd9d034121db2db41,0xc4c13f21ecb5d5d9,0x71c0bc12df50f554,0x1db2db1fb28bdb1e,0xb5d5d9d9d0350f12,0xb3555d5d13f21ec,0x2137d7d72e8ddf1c,0x5d5d9d9d27331313,0x1df5597f34b21ecb,0xdf77e8ddf1c0b255,0x1051df28b21e741d,0x9d9dbb33a121db22,0xf20e0df21ecb5d5d,0xc3e284feb0e25598,0xbcb5d5d9d9d5b028,0x1b1b3b551e0c5c2c,0xf3df48c15b5b3ab3,0xfeded005b5b035b4,0xc0c5c5bcbcb30f30,0xddf2b2b851df1e50,0xb50f0e2beb02b061,0xbcb5d5dededa03e2,0xd0df9f2b1e0df2bc,0xa061ddf8c1b8550,0xa3a15bac6f3abab3,0xf30feded00aa03a,0x6fabf2e0dfacbcb3,0x735df8c1beb1e58,0xbae92df3abeb30eb,0xed00ebeb030eeb15,0xf0facbcb30f30fed,0xf4df06f331e5eded,0xb1f41df34eb33eb6,0x30f30feded1eb33e,0x1e5eded65f4cbcb]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_19 : List EntM := [([w2,w3,w0,w1,w60,0xfffffaaafffffaaa,w4],7,2),([w2,w3,w0,w1,w60,w4,w12],7,2),([w2,w3,w0,w1,w29,w63,w4],7,2),([w2,w3,w0,w1,w29,w4,w12],7,2),([w2,w3,w0,w1,0xfffff0f0ffffa0a0,w4,w12],7,2),([w2,w3,w0,w1,w68,w4,w16],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_19 : LevelM cap_T cap_d_9_19 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_19 (decHints cap_H 181 [0x233f4e284feb22b,0xf2cbcb5d5d9d9d5b,0xbab31b9c551e4c13,0x674df433f15b5b3a,0xfeded005b5b035b,0xc4c13f5bcbcb30f3,0x84feb22651df1e54,0xda05e202041ddf22,0xdf2cbcb30f30f9d9,0x85504f04fa8f23e0,0xa041ddf8cab31b1b,0xaa03aa3a15ba30,0xfacbcb30f30feded,0x50f1e507f77f4e0d,0x35df8cabc12df31b,0xf15ba50f3050f05,0xded0050f50f030e5,0xfc5facbcb30f30fe,0x6f31b0e31e530f30,0x151df3450f4f4df0,0xfeded150f3350f1,0xf30f26f4cbcb30f3,124208]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := ((((cap_d_9_0 ++ cap_d_9_1) ++ (cap_d_9_2 ++ (cap_d_9_3 ++ cap_d_9_4))) ++ ((cap_d_9_5 ++ cap_d_9_6) ++ (cap_d_9_7 ++ (cap_d_9_8 ++ cap_d_9_9)))) ++ (((cap_d_9_10 ++ cap_d_9_11) ++ (cap_d_9_12 ++ (cap_d_9_13 ++ cap_d_9_14))) ++ ((cap_d_9_15 ++ cap_d_9_16) ++ (cap_d_9_17 ++ (cap_d_9_18 ++ cap_d_9_19)))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 cap_l_9_1) (LevelM_append cap_l_9_2 (LevelM_append cap_l_9_3 cap_l_9_4))) (LevelM_append (LevelM_append cap_l_9_5 cap_l_9_6) (LevelM_append cap_l_9_7 (LevelM_append cap_l_9_8 cap_l_9_9)))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_10 cap_l_9_11) (LevelM_append cap_l_9_12 (LevelM_append cap_l_9_13 cap_l_9_14))) (LevelM_append (LevelM_append cap_l_9_15 cap_l_9_16) (LevelM_append cap_l_9_17 (LevelM_append cap_l_9_18 cap_l_9_19)))))
set_option maxRecDepth 16384 in
def cap_d_10_0 : List EntM := [([w37,w5,w2,w3,w0,w1,w4],9,1),([w38,w5,w2,w3,w0,w1,w4],9,1),([w13,w5,w2,w3,w0,w1,w4],9,1),([w58,w5,w2,w3,w0,w1,w4],9,1),([w8,w5,w11,w2,w3,w0,w1,w4],9,1),([w8,w5,w17,w2,w3,w0,w1,w4],9,1),([w8,w5,w23,w2,w3,w0,w1,w4],9,1),([w8,w5,w2,w19,w3,w0,w1,w4],9,1),([w8,w5,w2,w24,w3,w0,w1,w4],9,1),([w8,w5,w2,w3,w6,w0,w1,w4],9,1),([w8,w5,w2,w3,w46,w0,w1,w4],9,1),([w8,w5,w2,w3,w0,w47,w1,w4],9,1),([w8,w5,w2,w3,w0,w55,w1,w4],9,1),([w8,w5,w2,w3,w0,w1,w4,w56],9,1),([w8,w5,w2,w3,w0,w1,w4,w57],9,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_0 (decHints cap_H 1325 [0x93b8d0b95f52f90b,0xb973ffd940f40f0b,0xf69f52f0b93b40f0,0xdbca7f6bf15f3b15,0x3b0babf52f15ffdf,0x3ffdbc0b40f0b87f,0x3bfdbc3b07f3b0b7,0xffdbc97f3bfdbc3b,0x799c8d795f9b97f6,0x9b8d7982ffd98d8d,0x60df15f9b79c15f9,0xf9b15ffdfdbc17ff,0xdbc9c86fc7f9c7b8,0x82ffdbc78d79c9bf,0xfdbcb7f9bfdbc9b7,0x5f95f290df49427f,0x948df9f9440fa8f9,0x48f4944af5b971f4,0x44390df47bf448f4,0x490df5b491ffdc1f,0xffd445affbfa80df,0xcffd44d80df5b2c,0x41cf45b71f4bc45b,0xfb90dfa9a090df5b,0x9a8d89a40f895f95,0xca9a90dfa9a4af5b,0xdabcc90dfacaacaa,0xbc5b3b88d90dfaaf,0xbca8fdbc5b9ba8fd,0xfabcbc990dfa5b5b,0x5fbb9963f63fa90d,0xb99bbbb8d763f79,0xa80df29bb779bb0b,0x2c8dc79bb863f9bb,0xeb0df950df28780b,0xc1f63fc1f63f3cbb,0x7428d7daf9be30df,0x4f63f04f23cbb3c,0xb4cf8d40f8a88d7,0x2780b73f2b3c0b2b,0x1f23cbb8782f23c7,0x4aaf63f3cbbf8f27,0xb25f0b95f29925f,0xf2920b0b99bb240f,0x923b5b925af29286,0xbccf40f2c52fdc0b,0x43c2eaf423b252f0,0xbfaf5b4c1f25fc1f,0x23cbb3c0b12f28d0,0x5b40f0b71f25f71f,0xa521ef2be8f3b0ba,0xb73f2b3c0b79ff4f,0x282f23c0e25b40f0,0xc247f4271f23c25b,0x5f7c9951fa7af5b3,0x9bb7c40f0b51f0b9,0x9b51f997c7c0b0b9,0x97c8a97c2cf2b97c,0x7c0df40f2cacdc0b,0xafac2baca69fac0b,0xac1f51fc1fa3c7cc,0xf0b12f88d0bbafa,0xf2b3cbb3c0b42b4,0xb09f80bab0df51f4,0x2b3c7c3c0b2b40f0,0xb89fef11ef9da73f,0xca882f51f3c7c5b2,0xa3c7ca2b71f2b3c7,0xf2b95f29935f48af,0x99bb28d735f79207,0x9b5b92d80df29277,0xf8d2c9bdc79c2b92,0x43c2dcf429b7ec0d,0xc0df5b4c1f35fc1f,0xb0df9c7d4f2b8d79,0x5b2b73f2b3c22b20,0x5ffe11ef23cbb3c7,0xef2a5b8d7fe11ef3,0x82f23c799fedf521,0xcf4271f23c25b8d7,0x29941fa5cf5b3c26,0xd741f7923b41f95f,0xcf299a27799bb28,0x2cacdc7aca928a92,0xc2ecfac2ac70bf8d,0x19faac1f41fc1fa3,0xb22b0df87d4f88d7,0x28d7a873f41f3c25,0xdf41f8d23cbb3c74,0x2f23ca3c728d7bb0,0xf23c2a9fb2f05fa8,0xf20f7cfa3c2a271,0xb20f20f95fe0f992,0xf9c20f20f91d87f3,0xdf12f20f20f9fbc7,0xffbf20f99bbfb880,0x1de4f9e0f820f9e0,0x4f2cfbdce4ffbe4f,0xf3ce0f29f160dfe,0x52fe4fc1f20fc1f2,0x8f3b4cf8d40f818f,0x20f73f1d3ce0f1de,0xb0df9c1d09f873f,0xf20f82ffb3ce0ffb,0xdf12ffb2b0df882,0xfb3cbb3ce0f4fb6b,0xb7b0df873f20f73f,0xdf871f20f3ce0faf,0x9b0df20f3ce0f8b0,0x2923b2b95f2995b4,0x9bb24af5b5b2929b,0x2ac2b925ba925b29,0xb422bf5b2c6dc2ac,0xb64c1f5bc1f43c25,0xc22b25b2b40f2825,0x25b28d262b73f2b3,0xcbb3c26282f23c0e,0x1f23c2cb0df5b623,0x41663c2a9521ef47,0x491d40f2b95f2b99,0xdf442b9142b92b9c,0xd192b5b499bb1790,0xf43c141dc1411411,0x2b1d2b5b41c1f4c1,0x3c2b79ff4fa521ef,0x8d2b12b1d2b73f1d,0xc2b65b82f43c2b41,0x3cbb3c2b12b71f13,0x2b415b2b73f473f1,0x23b495f29941643c,0xdf44291429fb8d29,0x141925b499bb1890,0x1f43c141dc1411fb,0xf212fb25b41c1f4c,0xf265b73f43c24140,0xffb3c299fedf521e,0xc21271f13c2fb282,0x5b282f482f13cbb3,0xa95f099a6643c241,0x965ba98c9ca91d3b,0xb00a0dfaa8c90a8c,0xf03c6ac06060699b,0x82c0dc0a00c1fac1,0xa73f1d3c8c1d5b1d,0x8c65b89fef11ef9d,0xc8ca08da0a82fa3c,0x3c8c405b60671f63,0xf73fa03c3cbb8c00,0x98c3ba95f099a673,0x90a8c965ba9fb9ba,0x699bb01a0dfaa8c,0x1fac1f03c6ac0606,0x65bfb82c0dc0a00c,0xa040fa0a73fa3c8c,0x5fa82ffb3c8cfb5b,0x671f63c8ca9fb2f0,0xbb8c003c8c405b60,0x82f82fa03c3c]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_1 : List EntM := [([w8,w5,w2,w3,w0,w1,w4,w10],9,1),([w8,w5,w2,w3,w0,w4,w9],9,1),([w8,w2,w3,w0,w7,w1,w4],9,1),([w8,w2,w3,w0,w1,w4,w12],9,1),([w35,w5,w2,w3,w0,w1,w4],9,1),([w36,w5,w2,w3,w0,w1,w4],9,1),([w5,w11,w2,w3,w0,w1,w15,w4],8,2),([w5,w11,w2,w3,w0,w1,w4,w10],8,2),([w5,w11,w2,w3,w0,w1,w4,w9],8,2),([w5,w11,w6,w0,w1,w4],8,2),([w5,w17,w2,w19,w3,w0,w1,w4],8,2),([w5,w17,w2,w3,w0,w1,w15,w4],8,2),([w5,w17,w2,w3,w0,w1,w4,w10],8,2),([w5,w17,w2,w3,w0,w1,w4,w9],8,2),([w5,w17,w2,w3,w1,w4,w10],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_1 (decHints cap_H 900 [0xf49497f495f09941,0xfa44911cf0e494b7,0x9bb16af0e490990d,0x4c1f03c141101019,0xf39f441dc1a01c1f,0x43c4147f48b0dff8,0x4419af440f40a73f,0x8d40a82f43c416cf,0x471f13c4413b0df4,0x403c4a9521ef471f,0xf413c3cbb4db0df0,0xbcf6ffd0fd671f71,0xa6090df5bbc27ffd,0xa90df3cabc0a90df,0x5d0df003bf060606,0x9a11ef1bfc1f03c0,0x8af67af9b0dfaaf,0x73f03cda0df3c3cf,0xf3c4b0df07cf65cf,0xb0df0682f03c5b0d,0x9bba7fbc71f03c6d,0xbb390df49bb17fbc,0xbb690df590dfbc49,0xeb0df9bbc90dfbc9,0xc3cbb4bcf4eaf29f,0xdf4dcfaccaf73fb,0xcecf82fbc3cbb4ac,0x3cbb45b71f43cbba,0xb39f4ac71fbc71f4,0xfaabfa2f3bfbc3cb,0x11efab8fa2f0a11e,0xa11efa490df5b0a,0x2fa0a11efad90dfa,0x1ef2ce90dff90dfa,0xfa5bfaf18fdaf0a1,0xfabafee11efa2f24,0x4fa5b9c0df2c5c0d,0xdfa19f5f11efa2f2,0x5b71f5b24fa2cdc0,0xdfa24fa39f2c5ba,0xa11efa2f2c24fa5d,0xef7998d9b9a11ef9,0x8d7974d11ef84021,0x8d88d7941f9798d9,0xdf9b8789bf021ef,0xff60df41fed0dff6,0xdf870e0df9b8fd0d,0x88d70e841f83bdd0,0x1efb021ef87841f7,0xf8ad0df41fa9f612,0x940f9b4bf41fbd0d,0xb98940f0b65f0b9,0x11ef0b940f4d11ef,0xf40f840f0b951f4d,0x6bf9b89b69f80b65,0x8e0df6bf51f7e0df,0x6e0df80b9e0df9b8,0xf80b851f0b840f0b,0x9b89ff121efa021e,0x83e0df51f0e851f8,0xac15e0df51f4e0df,0xf821df214f0e27bf,0x537df1537df2721d,0xf22b62111c7272bb,0xdfbb21c71c0bde0d,0x99ae0df3ce0dfd4d,0xb7b71f27b7b3e23f,0x8621df421df01997,0xa21df921df14f80f,0xb7000e8419b9b62f,0xb1bee0df88111c79,0x1c79b762f1c0b3b0,0xdfbbbe0df32ce0df,0x8f7b7b3e23f99ae0,0x63f521df041e93cf,0x21dfb21df14f80f8,0x863fbcbb81f49bc,0xbfe0df88001c79b7,0x79b781f1c0b3b0b1,0xae0df2be0df63f1c,0xb7b3e23f99b9f3bb,0xfb9b871e9aaf63f7,0xf72fd21dfe50df9b,0x21df9b8e21dfe50d,0x88d7321df8788d7f,0x72ffb8fb72ffb12f,0xdf72fee0df8de0df,0xcf7b7b1e23f99fe0,0x1a41df8bdb1993c4,0x1df8bdb131df8bdb,0x12f8b8b770b3b203,0xb68b28b12ffb8b7,0xc4f0df26cd4f8b1d,0xf1268b28b6c79f16,0xebd1e00f993b2299,0xb6dfc9f211993c23,0xbb226231df0e1213,0x2b10b337df112622,0xf9912125f21122,0x7b71f27b7b2d2d1e,0x31df0e103b11997b,0x4489b331df0e1645,0xb10b69bbdf113b06,0x11410f0df1213b10,0xe00f99124bb4df1b,0x41e93c47b7b2d2d1,0x431df66165b603b0,0xb00665bbcbb1b89b,0x1b79f463b0060b60,0xf0df625b1d0b60b6,0xb218b3f0df6461b2,0xb2d2d1e00f99b9f1,0x3b8c11e97af5b7b7,0xb61631df411b18c1,0x1b1b9b1b731df113,0x3b0e1b81bd11df3b,0x1d13b1b1b3b1b81b,0x61b11f0df3b0e1b4,0xf61f61f143f0df,0x7f2421ef2421ef1e,0x1e93c4]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_2 : List EntM := [([w5,w17,w3,w6,w0,w1,w4],8,2),([w5,w17,w3,w0,w47,w1,w4],8,2),([w5,w95,w2,w3,w0,w1,w15,w4],8,2),([w5,w23,w2,w3,w0,w1,w15,w4],8,2),([w5,w23,w2,w3,w0,w1,w4,w10],8,2),([w5,w23,w2,w3,w0,w1,w4,w9],8,2),([w5,w23,w3,w6,w0,w1,w4],8,2),([w5,w23,w3,w0,w1,w4,w56],8,2),([w5,w32,w2,w3,w0,w1,w4,w10],8,2),([w5,w32,w3,w0,w1,w4],8,2),([w5,w32,w3,w0,w1,w4,w10],8,2),([w5,w26,w2,w3,w0,w1,w4,w9],8,2),([w5,w26,w3,w0,w1,w4],8,2),([w5,w26,w3,w0,w1,w4,w9],8,2),([w5,w2,w19,w3,w0,w1,w15,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_2 (decHints cap_H 795 [0x1b80f80f23b80f0b,0x1df52f2831df80f2,0x8d70b0b3b3b80f93,0xdf21b80bebf20b2,0x11b21b3b23b0e24f,0x3b3b0e21b3b1b1b2,0xb1e2d00f00f993b2,0x140f11993ce8f7b7,0x77df1477df179f0e,0xb20b20b61141e13,0xe20e1d94df179f16,0x79f1337df179f160,0xf4f42160e19bbdf1,0xfd821efd821eff4f,0x111ef4f1e7bf4ff4,0xe1217bf9b9dfc9f2,0x622bb11226b31df0,0x4ddf21122b0e1212,0xb2d2d1e00f99121d,0xb61997b7b71f27b7,0xb00e2b7bf69fc9f2,0x2b2560df26c31df2,0xf112b0b20b2bbb11,0xb30b2b0b7c2b6f0d,0x4ddf7c6c3ab89f62,0xd3d3e0df2b99036d,0x7b71f2b7b7b2d2d3,0xdf3e069f0e01997b,0xb61b8a4186388d31,0x30b00b345df008c3,0x4df36c639b0ab8ab,0x3d4e0df89907c0bb,0x1e93ca7b7b2d2d3d,0x1e0bc6df0069f1e0,0x8abcbb34688e31df,0xbb47df00a7c1b6,0x6c0639b0ab8ab30b,0xe0df899bb6df37c0,0xafa7b7b2d2d3d3d5,0x69f383ab880b1e98,0xdf9bf2ff31df9b9b,0xb38d70b0b883041,0xb39bab221df80b88,0xf2f35f0df838383a,0x836f0dff2f00e37c,0x7b1e2d6e0df89983,0x30e00b993c09f7b,0x3df089f0345df33e,0xa0b60b30b69f30b7,0x89f3999df33ab3ab,0x345df089f366033,0x37c0b47df089f336,0x21efe821efe821ef,0x1ee821eff121eff1,0x11e9ef11efef11ef,0x141df0e1000e1001,0xb3b004413b11b89b,0x3b0e1004413b11b3,0x12b000e17f0df13b,0x47b7b2d2d1e00f99,0xdf110140f011e93c,0x41df01341df01241,0xb40f0b10b3b0b4,0x161403b3b418f0df,0x7b2d2d00f00f9904,0x4e1011993c9af7b,0x13b3b541df2e1011,0x4419f0df1004413b,0xe1bf0df1af0df100,0xf00f9911411e04,0xe01e93c47b7b2d2d,0xcbb1b4689b641df9,0xaa7c1b663b3b00ab,0xc060cf0df03ba2e0,0xe0df3b99b9f07c06,0xcfa7b7b2d2d3d3d2,0xdf060640f00b1e93,0x841df0051f07c741,0xf00b51f0b60b3b0b,0x67c03b51f7c6df0d,0x9121ef40f9907c06,0x993c51f7b7b2d2d,0xc663b3b941df01fe,0xdf0e0aa7c6600aa7,0x667c00ff0df0ef0,0xdf99b9f07c0e061e,0xb7b2d2d9121ef1e0,0xc9f2111e9da0dfa7,0xb26b41df0e1217bf,0x7df11622bb1222b2,0xd9912135f2121713,0x97b7b71f23ebd3d3,9]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_3 : List EntM := [([w5,w2,w19,w3,w0,w1,w4,w10],8,2),([w5,w2,w19,w3,w0,w1,w4,w9],8,2),([w5,w2,w19,w3,w1,w4,w10],8,2),([w5,w2,w19,w6,w0,w1,w4],8,2),([w5,w2,w19,w0,w55,w1,w4],8,2),([w5,w2,w96,w3,w0,w1,w15,w4],8,2),([w5,w2,w24,w3,w0,w1,w15,w4],8,2),([w5,w2,w24,w3,w0,w1,w4,w10],8,2),([w5,w2,w24,w3,w0,w1,w4,w9],8,2),([w5,w2,w24,w6,w0,w1,w4],8,2),([w5,w2,w24,w0,w1,w4,w57],8,2),([w5,w2,w33,w3,w0,w1,w4,w10],8,2),([w5,w2,w33,w0,w1,w4],8,2),([w5,w2,w33,w0,w1,w4,w10],8,2),([w5,w2,w27,w3,w0,w1,w4,w9],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_3 (decHints cap_H 813 [0x164e41df0e109b11,0xc13b9c89bc41df0e,0xdf11064418f0df16,0x124ab11417176bbb,0x1e93c43ebd3d3d99,0x41df66165b609b04,0xdf0df66c5b9c89bd,0x700665bbcbb81fec,0x67681f99f4600676,0xb218b001df646fb7,0x5b3ebd3d3d99b9fa,0x19b33f1ec11e95cf,0x119b61f41df4133f,0xc62fec9b62f051df,0xf0df3becabec49ce,0x862fe11df9b62f19,0x62fab9b62f862fab,0xf14001df6abfb19b,0x421ef8421ef61f61,0xf6c1e93c6cf1ebd8,0xf6cfb02f9c02f702,0xdf360df2b151df02,0x8d70b79c9b02f251,0xc2b6c6c4f0df6c6c,0x7f11df2b7ec9b6c9,0x9becfb2b1fb6cec8,0x9c2b9c9c6c2b6cfb,0xc0b0df3ebd3d3d99,0xdf199f18d1711993,0x61141e1177df1277,0xe1d14df199f16c7,0xf199f1672766c2b2,0xe1bbbdf199f1137d,0xbeded3d3d9942160,0x9dfc9f2111eed1e7,0x6451df0e1217bfcf,0x21622bb0e122b2b2,0x99121d4ddf2120e1,0x7b7b71f23ebd3d3d,0x200e27bfc9f26199,0x1df270df26551df,0x1127272bb1122322,0xddf22a9f62372722,0xd0df23d3d99036d4,0xb7b71f27b7b2d2da,0xf1e0144df2e01997,0x33b01b81b0e8651d,0x8c9b662fa41863,0x90203263707145df,0xb2d2dbd0df83d3d9,0x86df3e01e93ca7b7,0x8751df0e0986df0a,0xbb34633b01b81b0e,0x47df00a8c81f6abc,0x99b9f32020637079,0x7b7b2d2d4bf83d3d,0xb30e8731b1e97cfa,0xf52fe2f851df52f9,0x1b38d70b7883951d,0xf87887383831b33b,0x3ae2f3101df8021d,0x98383201dfe2f00e,0xb3d3ddd0df83d3d9,0x730993c2b0df7b7,0x3df0a9f0145df35e,0x9df331b31b373097,0x366a767033a9f3b9,0xa9f3360145df0a9f,0xf6121ef3a0947df0,0x821eff821ef6121e,0x9b2fb2f1e6121eff,0xdf0e1000e100111e,0xf13b3b9c9b89ba51,0x4419b162f1af0d,0x2e1004419b162f,0x93c43ebd3d3d9912,0x1b51df118d07011e,0x9c7d51df01c51df0,0xd71709b9c410f0df,0xd3d3d99041614078,0x1e1993c3b0df1eb,0xbe51df2e101102e1,0xf1004411f0df19c9,0x19b0e1bf0df17f0d,0x9911411e02e10044,0xe01e93c41ebd3d3d,0x3ba9c9b89bf51df9,0xbcbb81f460ef0df0,0x62e0aa8c81f6600a,0x9b3d3d99b9f02020,0xdfa7b7b2d2d9d0df,0x1e94b0]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_4 : List EntM := [([w5,w2,w27,w0,w1,w4],8,2),([w5,w2,w27,w0,w1,w4,w9],8,2),([w5,w2,w3,w14,w0,w1,w4],8,2),([w5,w2,w3,w21,w0,w1,w4],8,2),([w5,w2,w3,w6,w0,w1,w15,w4],8,2),([w5,w2,w3,w6,w0,w1,w4,w10],8,2),([w5,w2,w3,w6,w0,w1,w4,w9],8,2),([w5,w2,w3,w50,w0,w1,w4],8,2),([w5,w2,w3,w51,w0,w1,w4],8,2),([w5,w2,w3,w46,w0,w1,w10],8,2),([w5,w2,w3,w46,w1,w4,w10],8,2),([w5,w2,w3,0xff00ff00cc00cc00,w0,w1,w4],8,2),([w5,w2,w3,0xff00ff00f000f000,w0,w1,w4],8,2),([w5,w2,w3,w74,w0,w1,w4],8,2),([w5,w2,w3,w0,0xffc0ffc0ffc0ffc0,w1,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_4 (decHints cap_H 954 [0xf06061df068d0706,0xf0df9c7161df0041,0x741f76709b41fa62,0xf8d3d3d990a066a0,0x993c41f7b7b0121e,0x669c9b261df01fe0,0xdf0cf0df0e0aa8c,0xe600aa8c6600ff,0xd3d99b9f0a0e061e,0x7b7b0121ef8d0df3,0xbdb1ddb1e95b0dfa,0xb2c361df0dbdc8bf,0x1df461df460dfdb8,0xdb561df460dfdb76,0xd0b8bfb2661df52f,0xdf6c1d21d1d8b1d1,0xfb8bfbfb78b1d5f0,0xb8bfb101df2fb2fb,0x301df88bb11df2b,0xf401df8b601df28b,0x3d3d99501df2701d,0x3c6b0df1e00f2d2d,0x2c808dc33ab31b99,0xdf9bd1f961df9b9b,0xe3b61df89b83a61,0xd0e31b33b1b1d30b,0xe3ab39babfb3731,0xfc11df8bb31883fb,0x83a01df83901dfd1,0x82d2d3d3d99b01df,0x3c7b0df7b7b7d0df,0x20fc61df7bfac199,0xf271df071dfebe4f,0x20f2de0df22b171d,0xf2b6f0df1c3b20b,0xdf201df7d9c2b72,0xf4bb20f1601df256,0x17d801df2560df20,0xddfe0f20f6901df1,0xd99111df3311dfd4,0x1f20f7b7b1e2d3d3,0xdfd61df01997b7b7,0xdf371dfebe4f8f61,0x3b3b1bee0df88471,0x9c9cec1c3b3b0b88,0xf401df87d9c9c788,0x80a01df0e841701d,0xdf117dc01dfd01df,0x1dfe0f211df38311,0x7b7b1e2d3d3d9911,0x61df041e93c8b0df,0xf571dfebe4f820fe,0xf1b3bfe0df88671d,0xfec9c1c3b3b0b820,0x4501df7d9c9c7820,0x1df8820fbcbb20f,0x7de01dff01df80b,0xdf011df211df20f0,0x3d3d99b9f3e0f111,0x9b0df20f7b7b1e2d,0xdc8b80fdb1ddb1e9,0xdfdb8b2c771df0db,0x4dba71df871dfe60,0xf1d2971df5bdb25f,0x1d1d8b1d1d0b8bd4,0x28bfb278b1d6c1d2,0xf2bb8b5b0e2b94df,0x8b25f28b05b88b25,0xd3d3d995b2611df4,0xb993c25f1e00f2d2,0xf0dbdc8bfbdb02fd,0xf170dfdb8b2cb71d,0xb35f4dbe71dfc71d,0x8b12ffb2d71df5bd,0x2914df6c8b1d6c0b,0xb8bfbfb78b5b6c2b,0x5f2bb8bfb2fb2fbf,0x48b35f28b05b88b3,0x2d3d3d995b2811df,0x3e1993c35f1ebd2d,0x820e141e1934df16,0xe12b21bb4df16c8b,0xe122bb4df1128b0,0x1ef13f13f2e1428b,0xe9521ef7b7b3e092,0x34df100100131311,0xf331b380e3011009,0xe3ab3831003bb4d,0x10e03663100bb4df,0x21ef8421ef61f61f,0x1f2421ef2421ef84,0xdb0db1e93caa1fa,0xb6db8b2c60dbdc8b,0xb0b8b1b260db5b0d,0x61b1d21d1d8b1d1,0xbb8b01e28bfb278b,0x2008b28b0068b62,0xb1e00f2d2d3d3d99,0xbdc8b0db0db993c5,0xb5b0db6db8b2c60d,0x8b1d6c0b8bfb260d,0xbfbfb78b0ab2b26c,0x2bb8b062fb2fbfb8,0x902008b28b0068b6,0x5b1ea1f2d2d3d3d9,0xdbdc8b0db0db993c,0xbf71df60db8b2c60,0x8b011df260db5b0d,0x2914df6c8b1d6c0b,0xdf28bfb278b06c2b,0x68b62bb8b00e2b94,0x20408b628bbc060,0xb1ea1f2d2d3d3d99,0x1e1dc2e1711993c5,0x110b110b11c76114,0x711771771c0b1c0b,0x5df1537df111c71c,0x99431160e1bb11d1,0x93c41e7b2d2d3d3d,9]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_5 : List EntM := [([w5,w2,w3,w0,0xffccffcc00000000,w1,w4],8,2),([w5,w2,w3,w0,0xffccffccff00ff00,w1,w4],8,2),([w5,w2,w3,w0,0xfff0fff000000000,w1,w4],8,2),([w5,w2,w3,w0,0xfff0fff0ff00ff00,w1,w4],8,2),([w5,w2,w3,w0,w1,w75,w4],8,2),([w5,w2,w3,w0,w1,w59,w4],8,2),([w5,w2,w3,w0,w1,w97,w4],8,2),([w5,w2,w3,w0,w1,w28,w4],8,2),([w5,w2,w3,w0,w1,w67,w4,w10],8,2),([w5,w2,w3,w0,w1,w60,w4],8,2),([w5,w2,w3,w0,w1,w98,w4],8,2),([w5,w2,w3,w0,w1,w29,w4],8,2),([w5,w2,w3,w0,w1,w68,w4,w10],8,2),([w5,w2,w3,w0,w1,0xffffff0000000000,w4],8,2),([w5,w2,w3,w0,w1,w99,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_5 : LevelM cap_T cap_d_10_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_5 (decHints cap_H 1056 [0xc6002fdc16113131,0xb3161b336615b412,0x731ab1d0e31b1d30,0x1316c1161e3abfb3,0xd3d3d996362bbb31,0xc5ba1fa1f7b7b2d2,0x4112c0e1dc5e1993,0x19bbdf10b180b611,0x60b2b0b1140f10b1,0x1e16642b117119b1,0x9942b1160e1bb116,0x93c41e7b2d2d3d3d,0x6080fdc161131319,0xdf6a72df615b412c,0xe321d30b31233972,0x3fb0e32fb3731620,0x96362bb311312116,0xa1f7b7b2d2d3d3d9,0xc2e1711993c5ba1f,0xb1876114112c0e1d,0xdf1776642110b113,0x16727118d1771bbb,0x9421160e1bb1161e,0x3c41e7b2d2d3d3d9,0xfb50df21c71c0b99,0xcdc263f63fbb281d,0xb321df881c788301,0xd1c0b0b1c0b0b1c0,0x1c771c771c71c0b1,0x1c411df22bb1c7fb,0x3d9901c8363f3831,0x4f63f7b7b2d2d3d,0x3b252f0b9923f23f,0xfdc225f42381df42,0x1df5b42cb81df06b,0xb0b2b0bebf3b0bc8,0x25b0b1d2b0b0b2b0,0xf2225f25b2fb272e,0x825b2d11df421225,0xb7b2d2d3d3d9905b,0xb9900f00f71f25f7,0x81dfac2b3ab69f31,0x2c80acdc351fa7c5,0xb337c1b31b8338a3,0x7337c3ab1d331d30,0xa312b832b7c33fb3,0xd9951fa351f2bbb3,0x3c51f7b7b2d2d3d3,0xaca69fac0b9977f8,0xb51fa7c681dfac2b,0xfaa2cd81df0acdc2,0x2b0b221df80be81d,0xb0b2b35ddf7c0b0b,0x2ba0b1d2b51f51f0,0xfb872b51f51f7c5b,0x511df2b2b51f7ca8,0x1f2ba51f7ca2b12b,0xb7b2d2d3d3d990a5,0x998fd9fab0df51f7,0x1df4eb4a014469f9,0xf40b335df448809,0x441c9c4ec88ec1c4,0xa4bb432b1611df8,0x3d99111c911df42b,0x3d73f47b7b2d2d3d,0xdf429b79c2b1e93d,0xf048fdc235f42781,0xc7291df5b42c191d,0xb0b22b22b2f11df9,0xb277277275b2b1d2,0x21235f2235f25b7f,0x9905b825b2e11df4,0xf35f7b7b2d2d3d3d,0x3231b99bdbdfe11e,0xdc341fa2981dfac2,0x32328338a32c80ac,0x3733a232331d30b3,0xb3a3128322fb33fb,0x3d3d9941fa341f2b,0x8f83c41f7b7b2d2d,0x81dfac2ac7aca998,0x91df0acdc241fa2a,0x21df87491dfaa2c3,0xd80b241f41f25b20,0x77215ddfa7727a81,0x241f2a7fb241f41f,0x2a41f2a212711df2,0xb2d2d3d3d990a41f,0xdf66fbb0df41f7b7,0xf450f4a014499570,0x1c3b41b881b8691d,0x447d8d47135df448,0x20a4bb4321811df8,0x3d3d99117da11df4,0x2d2d82f47b7b2d2d,0xc15b4161131311e9,0xdf6a72df612c606d,0x31d30b3321233972,0x3fb3733212a72df3,0x3bc6116312cf2df3,0xd3d9966362bb3611,0xa1f3c5b7b7b2d2d3,0xc25b426426262b1e,0xb22b2826642c606d,0xe262b1d2b0b22b5,0x26226262fb27225b,0x3d99066266264421,0xb0df5b7b7b2d2d3d,0x1ea1fc]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_6 : List EntM := [([w5,w2,w3,w0,w1,w4,0xffffffffc0c0c0c0],8,2),([w5,w2,w3,w0,w1,w4,0xffffffffcc00cc00],8,2),([w5,w2,w3,w0,w1,w4,0xfffffffff000f000],8,2),([w5,w2,w3,w0,w1,w4,w52],8,2),([w5,w2,w3,w0,w1,w10,w9],8,2),([w5,w2,w3,w1,w15,w4,w10],8,2),([w11,w2,w3,w0,w7,w1,w4],8,2),([w11,w2,w3,w0,w1,w20,w4],8,2),([w11,w2,w3,w0,w1,w4,w12],8,2),([w17,w2,w3,w0,w7,w1,w4],8,2),([w17,w2,w3,w0,w1,w20,w4],8,2),([w17,w2,w3,w0,w1,w4,w12],8,2),([w69,w2,w3,w0,w7,w1,w4],8,2),([w23,w2,w3,w0,w7,w1,w4],8,2),([w23,w2,w3,w0,w1,w20,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_6 : LevelM cap_T cap_d_10_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_6 (decHints cap_H 844 [0xd47df33e01c71c0b,0xb1c0b1c701cdc0e0,0x1c0b0b1c0b0b1c0,0x601c771c771c71c7,0xe73df311c60e036,0x2d2d3d3d9901cbb0,0xf7e00b1e93ca7b7b,0xb2c0e0dc0e0144d,0x5df00b0ba0b60b1b,0x1b60040f00b0b034,0x60660071e01b8c,0x3d3d9900bb1e0106,0x1e93ca7b7b2d2d,0xc6ec72c0e0dc8e07,0xa767000b1e0ec8ce,0x8d0770145df077,0xbb1e0106006066,0xca7b7b2d2d3d3d99,0xe1dc101106e11e93,0x411111dfae0df2c0,0x441e140f10b1004,0xd3d99004e18d1710,0x1e971f47b7b2d2d3,0xdf4211dfbe0dfde0,0x4001df43e01e43f0,0xbb0e0401e43e01e,0xf2c11ef0bc1e0b9f,0x221ef5221ef2c11e,0x1ef1921ef1921ef5,0xfdb0df44b11ef4b1,0x162e143e11e2c11e,0x4311dfce0df117bf,0x19b1440e16613b14,0xe1bc1bb10e40e166,0xef8021ef1bc1e160,0x6221ef6221ef8021,0x71f44821ef4821ef,0x21ef2921ef2921ef,0xf0e710e710e71e80,0x21df70b700e7281d,0x21df32bb5e75e0bd,0xf14f3821df14fbb4,0xf321ef521df3a21d,0x2993ceb0df1e7b3e,0xf4263f2bbbb4290f,0x1f90f090f90f2014,0x2bbb2b2e21df90fb,0x2b1f2b14f9b9df2b,0x3fbb90f214f22bb2,0x21df2821df14f226,0xdf14fe30df63fbb6,0xf7b7b3eb821efc21,0xd1b99d3fd3fc1f63,0xd1b03dd383a1b63d,0xb31bf21dfdd8303d,0xb0e3ab3ab31b0e31,0x9b83721dff30df3a,0xff30df83a21df14f,0xb3e0421efc21df14,0xb70b1e924fdaf7b7,0xe0b381df0e0bfb0,0xdf10b1831df0b0b0,0x31df8b2e0b10b377,0x20df8b1b0e21db10,0x1df1db531df18b1a,0xe00f62331df1db23,0x3ceaf1e7b70f70f1,0x5f2bb2fcf290f299,0xb1f22c0b1fb1f422,0x1f2b931dfb1f205b,0xf9b9df2b2b279f4b,0x292f2e25bb1f2bb1,0x42231df42225f25b,0x431df5b45b2631df,0xf7b7b64f64f1e00f,0xd1b99d3fd3fc1f25,0x1bc81df3ba1b81bd,0x1b2c03b69b1b01b8,0xb1b81b79f6863b1b,0x1b5b1b3b63b1b1b3,0x663b61b65b1b3b0e,0x431df65b61b331df,0xf7b7bd0fd0f1e00f,0xbfb0b70b1e924ffa,0xb481df0e0bdc10b0,0x10ba31df0b0b00e0,0xb9df0b9d1df10b0e,0xbd2df1db1db1e0b9,0xb1db1db080f1b80f,0xea0f01b2c1db2c1d,0x3cbcf1e7b70f70f1,0xb10e0bfb0b70b99,0xb681df0e0b2c11e,0xb89f08e0bf31df0b,0x32b7c0e37c3ab3a,0x3d31df03c31df07c,0xfa0fa0f7e0df0b0,0xb993ccaf1e7b70f7,0xbb1f2bfcfb1f90f2,0xf042b51f2bbb7c42,0xb041dfb1f2b2c0b1,0xa2b2b7c7c2bb1f2,0x2f7c5b2b89f0b1f0,0x2b2b51f7c021f0a9,0xdf0e07c02bc31df0,0x4f94f8e0dfb1fe31,0x1f51f7b7b64f64f9,0x99d3fd3fc]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_7 : List EntM := [([w23,w2,w3,w0,w1,w4,w12],8,2),([w100,w2,w3,w0,w1,w4,w12],8,2),([w2,w76,w3,w0,w1,w4],8,2),([w2,w101,w3,w0,w1,w4],8,2),([w2,w19,w3,w0,w7,w1,w4],8,2),([w2,w19,w3,w0,w1,w20,w4],8,2),([w2,w19,w3,w0,w1,w4,w12],8,2),([w2,w70,w3,w0,w7,w1,w4],8,2),([w2,w24,w3,w0,w7,w1,w4],8,2),([w2,w24,w3,w0,w1,w20,w4],8,2),([w2,w24,w3,w0,w1,w4,w12],8,2),([w2,w102,w3,w0,w1,w4,w12],8,2),([w2,w3,w77,w0,w1,w4],8,2),([w2,w3,w103,w0,w1,w4],8,2),([w2,w3,w6,w0,w7,w1,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_7 : LevelM cap_T cap_d_10_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_7 (decHints cap_H 839 [0x81df8a3668383dd3,0x833a1b33b1b833e,0xab3ab69f31bb73df,0x1df06036a3ab3833,0xe0df8e31df0a03d3,0xb7bd0fd0f01f01f9,0x1bdd1b1e924fbaf7,0x1dfeba1b6eb9b1b8,0x1b9b1b1bdc081bf8,0x2c0e01beba1beb3b,0x1b1ba1b9b9d1df0,0xc0601b6abd2df02c,0xf1e01f2c02c01b2,0x24f5c0df7b7bd0fd,0xb1d0b1d0b00b1e9,0x2c02c01f7df0b1d,0xa41df2c002c02cdc,0x3bc9fac03b3bac3b,0xb70f70f1ea0f0ac0,0x80b00b993cccf7b7,0xc02c02c00b80b80b,0x8ac89bdc002c02c2,0xe01f0ac08c9fac08,0x7c0df7b7b70f70f1,0x51df771d0e79924f,0xb2b21db1031df8b1,0x700e7781df0e7eca,0x30df8b4e7177df17,0x1df1dbe41df18b11,0xfa0f62c41df1dbb4,0xf2993cdcf5ebda0,0x51df90f2f40df2b9,0x5b2b45f2b2b22b22,0x90f90f4235f2bb2,0x9f490f205b90f22c,0x5f25b90f290f0e29,0xf41df42b41df4223,0x4f94fd41df5b45b2,0x3fd3fc1f35f3ebd9,0x9cecab8ecddab99d,0xec9becabec5bec3b,0xabddab291dfddaab,0xf6dd62c0dd6ddab0,0xddababddabddab99,0xc41df669b6ab65b6,0x1f01fd41df65b6ab,0x1e924f9c0df3ebd0,0xb1db351df771d0e7,0xe70abec2952df1d,0x7700e7881df0e7dc,0xbcddf77bd1df1771,0xdb2c1db1db1db0e7,0x1e70fa0fa0f022c1,0xe7993cac0df1e7b,0x2380f32851df771d,0xe72c11e710e70e3,0x322a9f08e7a81df,0x3651df03551df02,0xf70fed0df7a0fa0f,0xf2993cecf1e7b70,0x1df90f2f40df90f9,0x2021f0a45f25b295,0xf04241f2bb24290f,0xa22a2290f22c090,0xf02241f2a9f090f0,0xf751df0e0202551d,0x64ffd0df90f94f94,0xd3fc1f41f7b7b64f,0x31b83383dd399d3f,0xa366dd331b38331b,0x3aab3ddab491dfdd,0xf36a3ab973df0dd3,0xdf03651df060972d,0x1f01f751df0a986,0xb7bd0fd0f0e0dfdd,0xecddab1e924f19f7,0xabecaec3b9cecab8,0x50fddab952df02c0,0xddab591df50faab6,0x50faab50fddabdc0,0xb6abd1df02c0e0ab,0x1f2c02c0ab2c060a,0xdf7b7b1ed0f01f0,0xdf02cfb71e924fdc,0xb70709b9cac9c131,0x2c02cdc02c07fb7f,0xf0ac09bc9fac2c00,0xdf7b7b1e70fa0fa0,0xc83b02c87993cec0,0xc02c07878707088a,0x8c9facdc002c02c2,0xb1ed0fa0fa0f0ac0,0xdf70b7993c0bf7b7,0xdf0b1c831df0bd21,0x1df0b1d1c0b1ca31,0x1df77d151df71cf3,0xd851df7fb7d77d35,0xd761df461dffbfb7,0xbbfb17d861dffb17,0xe0f07d961df3fb7d,0xebe0fd61df3c61df,0xdf3471dfeb3271df,0x7b1e70fa0fa0fe61,0x993c29f1e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_8 : List EntM := [([w2,w3,w6,w0,w1,w20,w4],8,2),([w2,w3,w6,w0,w1,w4,w12],8,2),([w2,w3,w46,w0,w84,w1,w4],8,2),([w2,w3,w46,w0,w7,w1,w4],8,2),([w2,w3,w46,w0,w1,w20,w4],8,2),([w2,w3,w46,w0,w1,w4,w12],8,2),([w2,w3,0xff00ff00aa00aa00,w0,w1,w4,w12],8,2),([w2,w3,w0,0xffaaffaa00000000,w7,w1,w4],8,2),([w2,w3,w0,w84,w1,w4],8,2),([w2,w3,w0,w7,w47,w1,w4],8,2),([w2,w3,w0,w7,w55,w1,w4],8,2),([w2,w3,w0,w7,w1,w67,w4],8,2),([w2,w3,w0,w7,w1,w68,w4],8,2),([w2,w3,w0,w7,w1,w15,w4],8,2),([w2,w3,w0,w7,w1,w4,w56],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_8 : LevelM cap_T cap_d_10_8 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_8 (decHints cap_H 826 [0x1fe21df90fb1f90f,0x20febe0feb931dfb,0xfeb041dfb1febeb,0xf50fe0f50f251df9,0xf951df90feb50ffc,0xe0f4eb561dffcf50,0xb4ebfcfebbcbbfcf,0xe0f0eba61dffcf0e,0x271dfebe4f20f20f,0x2f20fe0ff61df92f,0x4f94f94f671dfeb9,0xd3fc1f20f7b7b1e6,0x1bf21dfdd8399d3f,0xc39b1b383831b33b,0x39cec38383ec39ce,0x8383a37f63661df8,0x7f039beb03b61df8,0x71dfeb9b83171df3,0x1f671dfeb37f834,0xf18f7b7b1ed0f01f,0xdb38b6380e31e924,0x323db38b6381e323,0x6028b6db8b62ac1e,0xa0fa0f0360360db0,0x93c5b3ea1f70f70f,0x21db18b1d30b0e39,0xe321db18bfb371e3,0x1db00e1ac8b62bb1,0xf70fa0fa0f036136,0x2f2993c5b3ea1f70,0xb2b22b25b2bb1f29,0x2e25b290f202b02,0x22c060425b2bb202,0x4f60e0204060225b,0xb1ea1f64f64f94f9,0x80e399d3fd3fc1f5,0xdd331b0e31b31b63,0xb3972df33ab3ab63,0xdf36060601e6a33a,0xd0f01f01f6060972,0x1e924f5b1ea1fd0f,0xa914df1e69b69b9b,0x94df1e6dd606065b,0xdc01e6a606065bab,0x176df060e067bf66,0xfd0f01f01f60606,0xe924f5b1e3921efd,0x1b1db030b31db331,0x80f1db03731db0e3,0x1dbdc163bc6df0e3,0xf01101db00bb3113,0xf70fa0fa0f03972d,0xac1e4921ef7b7b70,0x88ac02c63b88993c,0xdc06088ac02c69b0,0xacdc002c02c066ac,0xb7b70f70fa0fa0f0,0x2bf3e11ef3e11ef7,0x77df10b11c0b993c,0x72e11c0b1c0b0e13,0xe1dc2e11c31c2b11,0xfa0f431160e1bb6,0x993c43e7b70f70fa,0x1c31c2110b2e17d7,0xd77d7117177df177,0x160e1bb6e1dc2e17,0xb70f70fa0fa0f431,0xb1d1c0b993c43e7,0x35dfbb0b0b1c0b1c,0xcbb1cec1c2b1c0b3,0xd2bbb1c3fb1c71c1,0x11ca71df1d871df1,0xc081dfebbcebbb43,0xdf3bc3091dfeb311,0xf70fa0fa0f01c581,0xfa0f73fbc1e7b70,0xb1c1b1c2fb7d799a,0xd71c3fb7d0b1c1cb,0x5dfbb777dbcddf77,0xbc71dffb2bb7d713,0x50fbb4317de71dff,0x50f317d181dffbbc,0x7d981df3bc3691df,0xe7b70f70fa0fa0f0,0xf29970f70f82fbc1,0x110b12bbb1e1c61d,0x16211712bb1e162b,0xe1dc5e1e4ddfbb1,0xfa0f11614bb0e12c,0x71f41e7b70f70fa0,0xb1c0b1c0b997b7b,0xec89f00b0b1c0b1c,0xc71c1c31cec1c01c,0x30e011c60036601,0xa0f01cbb00311c1e,0xcac1e7b70f70fa0f,7827]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_9 : List EntM := [([w2,w3,w0,w7,w1,w4,w57],8,2),([w2,w3,w0,w7,w1,w4,w10],8,2),([w2,w3,w0,w7,w1,w4,w9],8,2),([w2,w3,w0,w47,w1,w20,w4],8,2),([w2,w3,w0,w47,w1,w4,w12],8,2),([w2,w3,w0,w55,w1,w20,w4],8,2),([w2,w3,w0,w55,w1,w4,w12],8,2),([w2,w3,w0,w1,w20,w4,w56],8,2),([w2,w3,w0,w1,w20,w4,w57],8,2),([w2,w3,w0,w1,w20,w4,w10],8,2),([w2,w3,w0,w1,w67,w4,w12],8,2),([w2,w3,w0,w1,w68,w4,w12],8,2),([w2,w3,w0,w1,w15,w30,w4],8,2),([w2,w3,w0,w1,w15,w4,w12],8,2),([w2,w3,w0,w1,w30,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_9 : LevelM cap_T cap_d_10_9 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_9 (decHints cap_H 826 [0xc31c1b1c01c1b7d7,0xd77d77d707d0b1c1,0x17d600366a9f0777,0x317d1e0bc6df30e0,0x70fa0fa0f07dbb00,0xdf1e93cac1e7b70f,0xe1531df1d61df421,0xe1241df10b100440,0x17100440e1e41df0,0xe1dc5e104e1b51df,0xfa0f11bb10e02c0,0xe93c41e7b70f70fa,0xb0046e61df521df1,0x741df00b0e0bcbcb,0x70e0bcbcbb004600,0x61e046bb00061df0,0xc016e0bb10f71df0,0xfa0fa0fb9f0bbbb2,0xe93bfbc1e7b70f70,0x2b79f4b1f2beb2b1,0x90f2b12beb2b0eeb,0xb142b65beb442b41,0xb41bcbb42b12b112,0xeb442b015b2b014e,0xe7b64f64f94f94f6,0x63399d3fd3fc1f41,0x31ec3eb0e3479f68,0x13143ec0e3ec61dd,0x16361a411914df6,0x1f01f6eb463016eb,0x24f5b1e7bd0fd0f0,0x241b1f21250f21e9,0x99f490f265b50f44,0x11214250f250f0e2,0xb2014241bcbb4212,0x94f94f650f442015,0x3fc1f41e7b64f64f,0xb618311b3399d3fd,0x3499f6dd631b0e31,0xb94df61314350f0e,0x2df6972df361a411,0x50f46301650f0197,0xe7bd0fd0f01f01f6,0x5bebb1f1e924f5b1,0x89f0b1f0e0eb8ceb,0x8c0090f2e0a8c65b,0xf0e0bb2e05b3e06a,0x64f94f94f3e0144d,0x3fd3fc1fa7b7b64f,0xa8c65b50f90f1e9d,0xf8c50f5b00b1f2e0,0x6a8ca9f090f0e050,0x94f6e0bb2e05b3e0,0x1fa7b7b64f64f94f,0xf621df1e9d3fd3fc,0x2e0441631df4f61d,0x41df401341df0b1f,0xc51df090f2e0441f,0xbb2e040110414401,0xf94f2c1013e01bc0,0xc1f47b7b64f64f94,0xfa388331e9d3fd3f,0x3ec3eb33335dfaa2,0x5ba3ec3383dd33ec,0xdfeb5ba363971df8,0xb0383a2febaa3091,0xfd0f01f01f039be,0x1fee11efa2f7b7bd,0x31b31b8331e901f0,0xa2fa3dd31b338383,0x85ba350f33135dfa,0xdf50f5ba363d71df,0x383a2f50faa3691,0xd0f01f01f039b50f,0x5f11efa2f7b7bd0f,0x1071df21e9d0fd0f,0xdf0e1b31df12bbb1,0x1df12bb1162b19b9,0xd4ddfbb11621e145,0xfa0f2e1614bb0e1,0xb71f47b7b70f70fa,0x6171df721df991e7,0x65b413e613b65b41,0x16d4ddfa642e61dd,0x6134df464117bf66,0x601972df6972df0e,0xfd0f01f01f2c0116,0x97b7b71f5b7b7bd0,0x31df271df821df1e,0xdf19b9df2cbcbb12,0x2cbcbb1b41df0c31,0xbb161bcbb0551df1,0xf70fa0fa0f2c100,0x3e11ef71fbc7b7b7,0x993e11ef]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_10 : List EntM := [([w2,w3,w0,w1,w4,w12,w56],8,2),([w2,w3,w0,w1,w4,w12,w57],8,2),([w2,w3,w0,w1,w4,w12,w10],8,2),([w2,w3,w0,w1,w4,w12,w9],8,2),([w2,w3,w0,w1,w4,w10,w16],8,2),([w2,w3,w0,w1,w4,w16],8,2),([w2,w3,w0,w1,w4,w9,w18],8,2),([w2,w3,w0,w1,w4,w18],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_10 : LevelM cap_T cap_d_10_10 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_10 (decHints cap_H 382 [0xb73df08331b31b33,0xdd3300e3ec3ec300,0xa2e030362e036603,0xd0f01f01f03dc003,0x333e924fa7b7bd0f,0xab0383300e31b31b,0x300973df0dd33ab3,0x3a2e030362e0366,0xfd0f01f01f03dc0,0xb6883e924fa7b7bd,0x1441df03b2e0a413,0x1df0dd2e0a419b60,0xe0110e06061401d5,0xf01f2c101dc001a4,0x24fa7b7bd0fd0f01,0x3b2e0aa8c66883e9,0xf0aa8c6600841df0,0x161df0dd1e0986d,0x6df0a0e064e00e60,0xf01f2c0e0dc2e097,0xdfa7b7bd0fd0f01,0x1371df921df3e95d,0x141df100441731df,0x41051df3e1541df1,0x1e51df1a51df1004,0x1f01f2e1411e07e,0xe924f47b7bd0fd0f,0x331df471dfa21df3,0xc2c0d31df091df41,0xdf691df41c41df12,0x404161412c2c0651,0xbd0fd0f01f01f2c1,0x21df1e924f39f7b7,0xf0e0aa8c66571dfb,0xc662e0941df0641d,0x61df0f51df0e0aa8,0xa3e061e00e62e02,0xbd0fd0f01f01fb9f,0xfc21df3e91bfa7b7,0xdfa2fa6431df671d,0xa6d41df02c2c0e31,0xfa02c2c0751dfa2f,0x1f01f0a2c06066a2,0xefa2f7b7bd0fd0f0,0x1e99a11]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := (((cap_d_10_0 ++ cap_d_10_1) ++ (cap_d_10_2 ++ (cap_d_10_3 ++ cap_d_10_4))) ++ ((cap_d_10_5 ++ (cap_d_10_6 ++ cap_d_10_7)) ++ (cap_d_10_8 ++ (cap_d_10_9 ++ cap_d_10_10))))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append (LevelM_append cap_l_10_0 cap_l_10_1) (LevelM_append cap_l_10_2 (LevelM_append cap_l_10_3 cap_l_10_4))) (LevelM_append (LevelM_append cap_l_10_5 (LevelM_append cap_l_10_6 cap_l_10_7)) (LevelM_append cap_l_10_8 (LevelM_append cap_l_10_9 cap_l_10_10))))
set_option maxRecDepth 16384 in
def cap_d_11_0 : List EntM := [([w8,w5,w2,w3,w0,w1,w4],10,1),([w5,w11,w2,w3,w0,w1,w4],9,2),([w5,w17,w2,w3,w0,w1,w4],9,2),([w5,w23,w2,w3,w0,w1,w4],9,2),([w5,w2,w19,w3,w0,w1,w4],9,2),([w5,w2,w24,w3,w0,w1,w4],9,2),([w5,w2,w3,w6,w0,w1,w4],9,2),([w5,w2,w3,w46,w0,w1,w4],9,2),([w5,w2,w3,w0,w47,w1,w4],9,2),([w5,w2,w3,w0,w55,w1,w4],9,2),([w5,w2,w3,w0,w1,w67,w4],9,2),([w5,w2,w3,w0,w1,w68,w4],9,2),([w5,w2,w3,w0,w1,w15,w4],9,2),([w5,w2,w3,w0,w1,w4,w56],9,2),([w5,w2,w3,w0,w1,w4,w57],9,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_11_0 : LevelM cap_T cap_d_11_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_10) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_10 cap_d_11_0 (decHints cap_H 981 [0x6ffd0ddcadaddcdc,0xadbc570dffdadbc6,0xbcd9ffdadbc88ffd,0xdc55fdcc7f3edcad,0xdc0211effd0211ef,0x7f77ff6f98f17fdc,0x8f6611effd55fbca,0xd55fbcabf07ff9fa,0xd55fbc86f97fc5ff,0xfbcb7f87ff111eff,0x80b2c8dc727ffd55,0xf63f39f950df9b87,0x71bf9b85d0df950d,0x7caf8bc7eb0df88d,0xcf8d40f8ec0df88d,0x87878780b80b80b2,0xf63fa80df84af63f,0x1f3ed911efadad5a,0xbadad55f98f11f1,0xbfd0df40f2c52fdc,0xf6bf52f3b52f52f0,0xb8d0df6bf25f7d0d,0xf3b8d0b9d0df52f3,0xf0bbaf40fbc0b12,0xf290df3b0b0bf3b4,0xb413df390df40f40,0xd80df3b40f0b40f0,0xb0cf25f0e3b25f3b,0xd090df25f1cffbf3,0x1f61f1e2411efada,0xdad55f77f11f11f6,0xe0df40f2c9bdc0ba,0xbf9b89bd67df80b0,0x84bf6bf51fbd0df6,0xb12f88d0bdd0df9b,0xfbc0beaf40f40f0,0xf0b890df80bccf4,0x90df40f8851f0b84,0xf0e851f89b7f2df9,0x51f690df8590df51,0x80df40fadad790df,0x11f61f61f22f22f8,0xc9badad55fa8f11f,0x79e0df8d2c9bdc79,0x5f1e0dff60df9b9b,0xf9b9b2e0dff60df3,0xf9c7d4f9c8d73e0d,0x9b9c35f9cd80dfaa,0xf9b8d7dcf8dbc79c,0xd7613df4cf8d8d29,0x9b0a0df35f9b8d78,0xad6af35ff8f1a0df,0x7f3e57f22f22fad,0xc9bdc789badad55f,0x60df9b87ae0df8d2,0xdff60df41f5e0dff,0xf88d77e0df9b86e0,0xe841f83b09f87d4,0xdf8dbc7bcf8d8d7,0xaf8d8841f788d7ac,0xe8f847f41f5f2df9,0x22f22fadad8af41f,0x1f11f61f61fb8f8d,0xc1d3badad55f97f1,0xf52f2cfbdc52ffb9,0x60df20fbe0df160d,0x8de0df52f8ce0df1,0xd290df3b2cf8d40f,0xd890df8d4f1d20f1,0x12ffb20ffbaaf9c1,0xfb2b0df12ffb09f8,0xdf812ffbbc20f12f,0x4b0df20f12ffb3b0,0xad6b0df20f5b0df8,0x11f1e61f22f22fad,0x686adad55ff6f11f,0xf0dfee0df2c6dc68,0xf0df5b6fe0df664,0x4f640f0e81f0df66,0x12f68d86885b63bd,0xdf6bc5b6885b69b,0xab0df9b0df665bdc,0x61f22f22fadad65b,0x5f87f1ecf11ef61f,0xf0df11811d1adad5,0x61ef0df412c1dc15,0xdf40f40f1d8ff0df,0x9c1d81d4413df390,0x1614688412f18d81,0x4d4f1daf6d4f1bc4,0x1f61f22f22fadad6,0xadad55fa7f1e11f6,0x1dc16f0df11fb181,0x101df61001df412c,0x8412f140f813bfb8,0xb4613df4cf8d8d68,0x612f1bc41614fb8f,0x22fadad6412f1faf,0xbf1e11f61f61f22f,0x7df1d15fadad55fa,0xdfd60df15f815fd6,0x1ddc15ffdfdbc7f0,0x8501dfd60df15f2c,0xbcfdbc1d40fd4f1d,0x8fdbc89c1d8ea4df,0xd4ffdbc8812f1d8d,0x7c0df8d4f1d7b0df,0xdd4f1d5c0df8fdbc,0xf61f61f22f22fada,0x22f6611effd11f11,0xfb15f815fadad22f,0xdbc8f0df070df15f,0xf15f2cfbdc15ffdf,0x83b12ffb8601df52,0xd8812ffb40f8fdbc,0xb8ca4dfbcfdbcfb8,0xffb8b0df12ffdbcf,0x9c0df8fdbcecf812,0xf22f22fadad12ffb,0xc5ffd11f11f61f61,0xf1c9f1adad61f61f,0x419f0df1ca5df1c9,0x1df701df2c1dc1fd,0xb0df4af801df6190,0x40f490dffd410cf4,0x10a0df6590dfd4f1,0x647f12f18d7affd4,0x43bf168ccdfbcfd4,0x22fadad18f119f66,0xd11f11f61f61f22f,0xdad11f11ff111eff,0xdf06af0df060606a,0x2c0dc0a01df00201,0xdf40f81da1d3b1d8,0x8088a69c7f2df990,0xbb0df6066a12f08d,0xdadd4f0bca0ad4f0,0x11f61f61f22f22fa,0x6061ead55ff9f11f,0x301df06bf0df060,0xbfb82c0dc0b01df0,0x9b12f040f8088a63,0x5f2df9af8d8fbafb,0xa12f0cb0df6066a,0x2f22fadad12f0bca,0x86f11f11f61f61f2,0x1ead55f]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_11_1 : List EntM := [([w5,w2,w3,w0,w1,w4,w10],9,2),([w5,w2,w3,w0,w1,w4,w9],9,2),([w2,w3,w0,w7,w1,w4],9,2),([w2,w3,w0,w1,w20,w4],9,2),([w2,w3,w0,w1,w4,w12],9,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_11_1 : LevelM cap_T cap_d_11_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_10) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_10 cap_d_11_1 (decHints cap_H 268 [0x1df01cf0df110101,0xf2c1dc1c01df0140,0xdfa80dff01dfe01d,0x7c0df411cffbf5b0,0xdf40fa90df0690df,0xa0dfd4f1b90dfc90,0x3cf0e8fecf41f8f1,0x1412f1da0df5cf8d,0x4ab0df9b0df63bf,0x2fadad18f1bc42bf,0x11f11f61f61f22f2,0x606061ead55fb7f,0xd01df00fd06df0df,0x111df011df2c0dc0,0xbc6090df6b0df5af,0xfd90df0790dffdfd,0xd4f0e90dff90df40,0xcf08affdfdbc66af,0xc12f00b0df7cf8d6,0xdb0df62bf066fdb,0xad4b5dffdbcbc18f,0x1f61f61f22f22fad,0x39f1ead27ffd11f1,0xf5f0df7d0dfbe0df,0xdf7f0dfbc2cad0d,0xf0df1e0dfaf0dfbd,0xf8f0dfbc2c4e0df6,0x9f0dfbcbf0df5e0d,0xdf2cbccf0dffe0df,0xcf01df2c3f0df901,0x11efc0fc0fdf0dfb,0xc7f1e11ffb11effb,0xe0df5d0dfadad55f,0xffdbcef0df8d0dfc,0xe0df201df4bf2c15,0xf2c15ffdbc001df2,0xffdfdbc301df6e0d,0xdf0f0df901df2c15,0x11df2c15ffdbc401,0xd5d7b11ef7b11ef1,0xf0211effd11f11f5,0xfadad8811ef8811e,0xf0df9d0dfde0df1b,0xdfdd0df501dfa2ff,0xf3e0df2ced0dfa01,0xe0df601dfa2f101d,0xa2f2c8e0dfb01df7,0xfc01df1f0df801df,0xdfa2ff01df2c2f0d,0x26f111df2ca2fd01,0xf11f11f58f58f26f,0x1ead4411ef17]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_11 : List EntM := (cap_d_11_0 ++ cap_d_11_1)
set_option maxRecDepth 16384 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := (LevelM_append cap_l_11_0 cap_l_11_1)
set_option maxRecDepth 16384 in
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := loopM_ok (cuts := cap_cuts) (D := cap_d_11) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_11 cap_d_12 (decHints cap_H 41 [0xdc17fdcdcc7f3edc,0x88fa8f570dfb8fdc,0x8ff9fd9f87ffd97f,0xd86f77fa7ffdf6f9,0xf27ffdb7f07fabff,0x111efd801efd801e,0x1eff611ef4111ef4,0x1ef66f9bf9bff61,0xd801efd801ef89]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 217231624763342762
def wit : Circuit := ⟨[⟨.and, [1,3]⟩, ⟨.or, [4,0]⟩, ⟨.and, [2,6]⟩, ⟨.or, [1,2]⟩, ⟨.and, [4,3]⟩, ⟨.not, [8]⟩, ⟨.and, [5,11]⟩, ⟨.or, [7,3]⟩, ⟨.or, [12,10]⟩, ⟨.and, [9,14]⟩, ⟨.not, [15]⟩, ⟨.or, [5,13]⟩, ⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 1) (p1 := 35) (p2 := 47) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_127227__k13_aux

theorem PEqualNP.Outside.V_meta_127227__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217231624763342762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217231624763342762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127227__k13_aux.upper, PEqualNP.Outside.V_meta_127227__k13_aux.lower⟩
