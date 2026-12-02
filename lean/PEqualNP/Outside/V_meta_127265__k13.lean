import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127265__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffccccffffccccffffccccffffcccc
def w7:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w8:=0xaaaa0000aaaa0000aaaa0000aaaa
def w9:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w10:=0x22222222222222222222222222222222
def w11:=0xff000000ff000000ff000000ff0000
def w12:=0xf0f00000f0f00000f0f00000f0f0
def w13:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w14:=0x33333333000000003333333300000000
def w15:=0xff000000ff000000ff000000ff000000
def w16:=0xffccffccffccffccffccffccffccffcc
def w17:=0x33330000333300003333000033330000
def w18:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w19:=0x2222000022220000222200002222
def w20:=0xcccceeeecccceeeecccceeeecccceeee
def w21:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w22:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w23:=0x30303030303030303030303030303030
def w24:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w25:=0x33333030333330303333303033333030
def w26:=0x55550000555500005555000055550000
def w27:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w28:=0xfcfc0000fcfc0000fcfc0000fcfc
def w29:=0xeeeecccceeeecccceeeecccceeeecccc
def w30:=0xcccc0000cccc0000cccc0000cccc0000
def w31:=0xffffff00ffffff00ffffff00ffffff00
def w32:=0x33003300330033003300330033003300
def w33:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w34:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w35:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w36:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w37:=0xf000f000f000f000f000f000f000f000
def w38:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w39:=0xddddccccddddccccddddccccddddcccc
def w40:=0xaaaa0202aaaa0202aaaa0202aaaa0202
def w41:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w42:=0xfafafafafafafafafafafafafafafafa
def w43:=0xf000f000f000f000f000f000f000f0
def w44:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w45:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w46:=0xff00fc00cc00cc00ff00fc00cc00cc00
def w47:=0x3030000030300000303000003030
def w48:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w49:=0xf000f000f000f000f000f000f000f00
def w50:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w51:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w52:=0xfcecfcecfcecfcecfcecfcecfcecfcec
def w53:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w54:=0xfffff0f000000000fffff0f000000000
def w55:=0xfafa0000fafa0000fafa0000fafa
def w56:=0xff000000ff000000ff000000ff00
def w57:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w58:=0xccccffccccccffccccccffccccccffcc
def w59:=0xffccff00ffccff00ffccff00ffccff00
def w60:=0xffff0a0affff0a0affff0a0affff0a0a
def w61:=0xf0f00000f0f00000f0f00000f0f0000
def w62:=0x33ff000033ff000033ff000033ff0000
def w63:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w64:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w65:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w66:=0xfffffcfcccccccccfffffcfccccccccc
def w67:=0x5050f0f05050f0f05050f0f05050f0f0
def w68:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w69:=0xcc00cccccc00cccccc00cccccc00cccc
def w70:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w71:=0xfffffcfc00000000fffffcfc00000000
def w72:=0xcccccc00cccccc00cccccc00cccccc
def w73:=0x32323232323232323232323232323232
def w74:=0x3300ff003300ff003300ff003300ff00
def w75:=0x55552222555522225555222255552222
def w76:=0x55554444555544445555444455554444
def w77:=0xdcdcfcfcdcdcfcfcdcdcfcfcdcdcfcfc
def w78:=0xfefefafafefefafafefefafafefefafa
def w79:=0xff330000ff330000ff330000ff330000
def w80:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w81:=0xfff00000fff00000fff00000fff00000
def w82:=0xcc000000cc000000cc000000cc0000
def w83:=0xffff0000ffff0000ffff0000ffff00
def w84:=0x22220202222202022222020222220202
def w85:=0x32323030323230303232303032323030
def w86:=0x33332222333322223333222233332222
def w87:=0x5555f0f05555f0f05555f0f05555f0f0
def w88:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w89:=0xcececececececececececececececece
def w90:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w91:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w92:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w93:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w94:=0xffff0202ffff0202ffff0202ffff0202
def w95:=0xffff2222ffff2222ffff2222ffff2222
def w96:=0xffff3030ffff3030ffff3030ffff3030
def w97:=0x3232000032320000323200003232
def w98:=0xeeee0000eeee0000eeee0000eeee
def w99:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w100:=0x3322ffaa3322ffaa3322ffaa3322ffaa
def w101:=0x33330202333302023333020233330202
def w102:=0x33333030000000003333303000000000
def w103:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w104:=0x44444444444444444444444444444444
def w105:=0x5454fcfc5454fcfc5454fcfc5454fcfc
def w106:=0xaa00ff0000000000aa00ff0000000000
def w107:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w108:=0xcccc00cccccc00cccccc00cccccc00cc
def w109:=0xccccf0f0ccccf0f0ccccf0f0ccccf0f0
def w110:=0xccccfefeccccfefeccccfefeccccfefe
def w111:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w112:=0xccff0000ccff0000ccff0000ccff0000
def w113:=0xddddfcfcddddfcfcddddfcfcddddfcfc
def w114:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w115:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w116:=0xfafafafa00000000fafafafa00000000
def w117:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w118:=0xfe00fe00cc00cc00fe00fe00cc00cc00
def w119:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w120:=0xffffceceffffceceffffceceffffcece
def w121:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w122:=0x330000003300000033000000330000
def w123:=0xff000033ff000000ff000033ff0000
def w124:=0xff00aa00ff00aa00ff00aa00ff00aa
def w125:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w126:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w127:=0x2200ff002200ff002200ff002200ff00
def w128:=0x22220000222200002222000022220000
def w129:=0x22223333000000002222333300000000
def w130:=0x50505050505050505050505050505050
def w131:=0x88888888888888888888888888888888
def w132:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w133:=0xaaaaffff00000000aaaaffff00000000
def w134:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w135:=0xbaba3030baba3030baba3030baba3030
def w136:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w137:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w138:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w139:=0xcccccc00cccccc00cccccc00cccccc00
def w140:=0xccffccccccffccccccffccccccffcccc
def w141:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w142:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w143:=0xddddeeeeddddeeeeddddeeeeddddeeee
def w144:=0xee00ff00cc00cc00ee00ff00cc00cc00
def w145:=0xeeeefefeeeeefefeeeeefefeeeeefefe
def w146:=0xf000ff00f000ff00f000ff00f000ff00
def w147:=0xf030f030f030f030f030f030f030f030
def w148:=0xf0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0
def w149:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w150:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w151:=0xf3f3f0f000000000f3f3f0f000000000
def w152:=0xf500f500f500f500f500f500f500f500
def w153:=0xf5f50000f5f50000f5f50000f5f50000
def w154:=0xfafa0000fafa0000fafa0000fafa0000
def w155:=0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w156:=0xfc00f000fc00f000fc00f000fc00f000
def w157:=0xfcccffccfcccffccfcccffccfcccffcc
def w158:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w159:=0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w160:=0xfcfcfffcfcfcfffcfcfcfffcfcfcfffc
def w161:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w162:=0xffccccccffccccccffccccccffcccccc
def w163:=0xffecffecffecffecffecffecffecffec
def w164:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w165:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w166:=0xfffffc00ffffcc00fffffc00ffffcc00
def w167:=0xcccc0000cccc0000cccc0000cccc
def w168:=0xfc000000cc000000fc000000cc00
def w169:=0xfefe0000fefe0000fefe0000fefe
def w170:=0xf0000000f0000000f0000000f0000
def w171:=0x300030003000300030003000300030
def w172:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w173:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w174:=0xccffcc00ccffcc00ccffcc00ccffcc
def w175:=0xec00ec00ec00ec00ec00ec00ec00ec
def w176:=0xee00aa00ee00aa00ee00aa00ee00aa
def w177:=0xfc00f000fc00f000fc00f000fc00f0
def w178:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w179:=0xfe00fa00fe00fa00fe00fa00fe00fa
def w180:=0xff00cc00ff00cc00ff00cc00ff00cc
def w181:=0xff00f000ff00f000ff00f000ff00f0
def w182:=0xff00f033ff30f000ff00f033ff30f0
def w183:=0xffaaaa00ffaaaa00ffaaaa00ffaaaa
def w184:=0xfff0f033fff0f000fff0f033fff0f0
def w185:=0x1ff000033ff000001ff000033ff0000
def w186:=0x3000300030003000300030003000300
def w187:=0x3020302030203020302030203020302
def w188:=0x30f000c030f000c030f000c030f000c
def w189:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w190:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w191:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w192:=0xf0f000c0f0f000c0f0f000c0f0f000c
def w193:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w194:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w195:=0x10103030101030301010303010103030
def w196:=0x10103232101032321010323210103232
def w197:=0x11112222111122221111222211112222
def w198:=0x11113030111130301111303011113030
def w199:=0x20203030202030302020303020203030
def w200:=0x22003300220033002200330022003300
def w201:=0x2200ff00000000002200ff0000000000
def w202:=0x22220022222200222222002222220022
def w203:=0x30003000300030003000300030003000
def w204:=0x30300030303000303030003030300030
def w205:=0x30f030f030f030f030f030f030f030f0
def w206:=0x31313030313130303131303031313030
def w207:=0x3300ffcc3300ffcc3300ffcc3300ffcc
def w208:=0x33223322332233223322332233223322
def w209:=0x33ff00cc33ff00cc33ff00cc33ff00cc
def w210:=0x33ff330033ff330033ff330033ff3300
def w211:=0x3b3b0a0a3b3b0a0a3b3b0a0a3b3b0a0a
def w212:=0x3f003f003f003f003f003f003f003f00
def w213:=0x4444eeee4444eeee4444eeee4444eeee
def w214:=0x50507070505070705050707050507070
def w215:=0x5050fafa5050fafa5050fafa5050fafa
def w216:=0x55005500550055005500550055005500
def w217:=0x55550044555500445555004455550044
def w218:=0x55555050555550505555505055555050
def w219:=0x55556666555566665555666655556666
def w220:=0x55557474555574745555747455557474
def w221:=0x5f005f005f005f005f005f005f005f00
def w222:=0x75753030757530307575303075753030
def w223:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w224:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w225:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w226:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w227:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w228:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w229:=0xaaaa02aaaaaa22aaaaaa02aaaaaa22aa
def w230:=0xaaaabbbb00000000aaaabbbb00000000
def w231:=0xaaaafefeaaaafefeaaaafefeaaaafefe
def w232:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w233:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w234:=0xbabababababababababababababababa
def w235:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w236:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w237:=0xc8c8fafac8c8fafac8c8fafac8c8fafa
def w238:=0xcc000000cc000000cc000000cc000000
def w239:=0xcc33cccccc33cccccc33cccccc33cccc
def w240:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w241:=0xccffcc00ccffcc00ccffcc00ccffcc00
def w242:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w243:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w244:=0xdcdcfefedcdcfefedcdcfefedcdcfefe
def w245:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w246:=0xdddd0000dddd0000dddd0000dddd0000
def w247:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w248:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w249:=0xecececececececececececececececec
def w250:=0xee00fe00ee00fe00ee00fe00ee00fe00
def w251:=0xeecceecceecceecceecceecceecceecc
def w252:=0xeeccffcccccccccceeccffcccccccccc
def w253:=0xeeee0000eeee0000eeee0000eeee0000
def w254:=0xeeeeffffcccccccceeeeffffcccccccc
def w255:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w256:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w257:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w258:=0xf0fef0faf0fef0faf0fef0faf0fef0fa
def w259:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w260:=0xf222f222f222f222f222f222f222f222
def w261:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w262:=0xf5f5c4c4f5f5c4c4f5f5c4c4f5f5c4c4
def w263:=0xf5f5f4f4f5f5f4f4f5f5f4f4f5f5f4f4
def w264:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w265:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w266:=0xfafac8c8fafac8c8fafac8c8fafac8c8
def w267:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w268:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w269:=0xfcf0fff0fcf0fff0fcf0fff0fcf0fff0
def w270:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w271:=0xfcfd0000fcfd0000fcfd0000fcfd0000
def w272:=0xfcff0000fcff0000fcff0000fcff0000
def w273:=0xfdfdccccfdfdccccfdfdccccfdfdcccc
def w274:=0xfefafefafefafefafefafefafefafefa
def w275:=0xfefeccccfefeccccfefeccccfefecccc
def w276:=0xfefefcfcfefefcfcfefefcfcfefefcfc
def w277:=0xfefefefeccccccccfefefefecccccccc
def w278:=0xfefefefefefefefefefefefefefefefe
def w279:=0xff000000cc000000ff000000cc000000
def w280:=0xff003300ff003300ff003300ff003300
def w281:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w282:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w283:=0xff00f000ff00f000ff00f000ff00f000
def w284:=0xff00ffccff00ffccff00ffccff00ffcc
def w285:=0xff030000ff030000ff030000ff030000
def w286:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w287:=0xff130000ff130000ff130000ff130000
def w288:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w289:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w290:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w291:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w292:=0xffeeaaaaffeeaaaaffeeaaaaffeeaaaa
def w293:=0xffeeffaaffeeffaaffeeffaaffeeffaa
def w294:=0xfffaaaaafffaaaaafffaaaaafffaaaaa
def w295:=0xffff00ccffff00ccffff00ccffff00cc
def w296:=0xffff303000000000ffff303000000000
def w297:=0xfffffe00ffffcc00fffffe00ffffcc00
def w298:=0xffffff00ffffcc00ffffff00ffffcc00
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w3,w137],[1,2]),([w132,w1],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w99,w3,w1],[1,2,5,3,0]),([w3,w51,w1],[1,2,4]),([w68,w3,w1],[3,4,2]),([w36,w3,w1],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w3,w1,w4],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w89,w4],[1,3]),([w1,w114],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w36,w1,w4],[2,3,1,5,0]),([w1,w4,w42],[2,3,4]),([w1,w27,w4],[4,5,2]),([w10,w1,w4],[4,5,3,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w1,w4],[1,2,6,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w3,w1,w4],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x3dec3dec3dec3dec3dec3dec3dec3dec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0x33333333333333333333333333333333,3,[2,3,0])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=4) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (1,[])) (RL (1,[(0,1,2)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RL (0,[(0,0,2)])))))
def s4_t : Tabs := (13,23,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (8,9)) (RL (8,4))) (RL (12,4))) (RN (RN (RL (8,0)) (RL (6,14))) (RL (10,14)))) (RN (RN (RN (RL (2,0)) (RL (12,0))) (RL (6,4))) (RN (RN (RL (2,1)) (RL (11,15))) (RL (3,9))))) (RN (RN (RN (RN (RL (5,4)) (RL (3,1))) (RL (11,14))) (RN (RN (RL (12,14)) (RL (10,0))) (RL (13,14)))) (RN (RN (RN (RL (5,1)) (RL (11,9))) (RL (7,15))) (RN (RL (13,9)) (RL (7,14)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w190,w1,w4,w0],[4,14,7,9,10,5,27,25]),([w1,w4,w260,w0],[3,14,1,4,8,25]),([w111,w27,w4,w0],[7,1,2,14,5,16]),([w103,w3,w4,w0],[3,2,1,4,8,24])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w43,w3,w1,w4,w16],[1,2,6,5,15,12,4,3,25,24]),([w43,w32,w3,w1,w4],[1,2,11,3,5,9,4,15,7,25]),([w3,w236,w1,w4,w0],[3,2,1,5,11,7,4,15,8,19,24,25]),([w10,w23,w1,w4,w0],[5,1,2,9,16,7,10,6,24]),([w3,w1,w147,w4,w0],[3,1,2,6,9,5,7,24]),([w3,w1,w111,w4,w0],[2,8,12,5,13,1,11,3,0]),([w23,w1,w27,w4,w0],[5,1,2,9,7,14,3,10,15,24]),([w171,w3,w1,w4,w0],[2,1,3,6,5,11,4,9,7,8,19]),([w3,w1,w4,w0,w161],[3,2,6,8,1,7,17,9,5,26,27,24,25]),([w43,w1,w27,w4,w0],[7,1,2,14,4,9,3,5,10,19,24,0]),([w43,w10,w1,w4,w0],[2,1,11,3,6,4,9,7,5,10,19]),([w205,w3,w1,w4,w0],[5,3,2,1,9,11,7,15,24])]
noncomputable def s4_G4x1:=[([w3,w1,w4,w0,w290],[3,2,4,1,6,8,7,24]),([w23,w3,w1,w37,w0],[1,4,3,2,13,5,17,7,10,15,25,24])]
noncomputable def s4_G4x2:=[([w1,w27,w37,w4,w0],[14,7,2,1,3,10,9,17,5,4,27,0]),([w10,w1,w37,w4,w0],[2,6,3,1,7,10,9,17,5,4,26,0]),([w203,w3,w1,w4,w0],[2,3,4,1,5,6,8,9,7,11,15,17,26,27]),([w189,w1,w37,w4,w0],[3,14,2,1,7,13,9,17,5,4,27]),([w10,w32,w1,w4,w0],[10,4,2,1,8,7,6,24,16]),([w32,w1,w27,w4,w0],[4,1,2,8,10,14,24,3,16]),([w32,w3,w1,w4,w0],[4,2,1,8,3,6,7,11,12,24]),([w3,w1,w37,w4,w16],[2,6,15,1,4,16,21,3,8,9,5,25]),([w18,w32,w3,w4,w0],[2,4,1,8,3,7,11,12,24,0]),([w212,w3,w1,w4,w0],[3,4,1,2,8,6,24,7,11,12]),([w3,w1,w141,w4,w0],[3,2,4,1,20,11,5,9,19,25,24])]
noncomputable def s4_G4x3:=[([w1,w37,w4,w264,w0],[3,14,1,5,4,10,16,17,25,26]),([w3,w1,w4,w267,w0],[2,4,13,5,12,14,6,3,27,26]),([w1,w27,w4,w0,w16],[10,4,1,2,6,24,16,7]),([w10,w1,w4,w0,w16],[10,4,2,1,14,24,16,3]),([w3,w1,w4,w0,w16],[2,4,13,1,6,14,12,3,24]),([w43,w3,w1,w37,w0],[1,3,2,6,11,25,7,10,13]),([w3,w1,w256,w4,w0],[3,2,6,5,1,7,8,4,17,27,26,25,24]),([w32,w3,w1,w37,w4],[2,5,3,1,21,11,15,25,7,16,8,24]),([w3,w1,w147,w0],[18,6,1,5,8,2,9,24,26,32,25]),([w3,w41,w4,w0,w16],[2,4,13,1,14,6,12,24,0]),([w32,w3,w4,w0,w16],[2,1,4,8,24])]
noncomputable def s4_D4:=(BN (BL s4_G4x0) (BN (BN (BL s4_G4x1) (BL s4_G4x2)) (BL s4_G4x3)))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x1) (LL s4_B s4_W s4_I3 s4_C4x2)) (LL s4_B s4_W s4_I3 s4_C4x3)))
noncomputable def s4_G5x0:=[([w3,w51,w1,w4,w0],[1,12,5,18,4,24,2,3,25,13,20,8,26,27,30,0]),([w1,w27,w4,w0],[4,16,5,10,27,7,14,1,2,24,28,26,0]),([w10,w1,w4,w0],[4,10,16,5,26,3,6,1,2,24,29,27,0]),([w3,w1,w37,w4,w0],[2,3,6,1,4,5,25,18,35,26,8,24,27,34,0]),([w3,w1,w4,w0,w16],[2,13,4,1,6,21,20,12,24,15,3,26,27,25,0]),([w32,w3,w1,w4,w0],[2,4,1,13,3,21,8,18,12,11,24,6,22,26,27,25,0]),([w3,w41,w1,w4,w0],[1,13,4,18,5,24,2,11,9,31,6,12,15,26,27,25,0]),([w18,w3,w1,w4,w0],[1,13,4,24,2,20,5,6,9,3,12,33,22,26,25,27,0]),([w23,w3,w1,w4,w0],[1,5,2,12,3,13,20,9,25,24,23,26,27,0]),([w43,w3,w1,w4,w0],[1,3,2,11,5,13,8,18,6,25,36,4,26,24,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w3,w1,w4,w0],[2,3,4,13,5,12,1,6,27,26,25,7,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,9,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w3,w89,w4],[2,3,5,6,1]),([w223,w1,w4],[1,3,2,6,5]),([w3,w1,w114],[2,4,3,5,1]),([w3,w1,w243],[1,3,2,6,4])]
noncomputable def s5_G2x1:=[([w224,w3,w4],[1,4,2,6,5]),([w232,w1,w4],[1,3,5,6]),([w3,w134,w1],[1,6,4,2,3]),([w68,w1,w42],[2,4,8]),([w132,w1,w4],[1,3,2,4]),([w3,w1,w261],[1,3,5,4,2]),([w3,w142,w4],[1,3,2,4]),([w3,w51,w45],[1,3,9]),([w3,w137,w4],[1,3,2,4]),([w234,w1,w4],[1,3,2,4]),([w131,w27,w4],[5,6,7])]
noncomputable def s5_D2:=(BN (BL s5_G2x0) (BL s5_G2x1))
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x1 : K true s5_T s5_t 1 s5_D1 s5_G2x1 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LN (LL s5_B s5_W s5_I1 s5_C2x0) (LL s5_B s5_W s5_I1 s5_C2x1))
noncomputable def s5_G3x0:=[([w68,w3,w1,w4],[2,4,3,6,5,1,0]),([w36,w3,w1,w4],[2,4,1,6,3,5,8,0]),([w130,w3,w1,w4],[2,4,3,5,1,6,8,0]),([w3,w1,w4,w42],[2,4,3,6,1,5,0]),([w23,w3,w1,w4],[1,3,4,5,2,6,9,0]),([w3,w1,w4,w45],[1,3,4,6,2,5,0]),([w3,w51,w1,w4],[1,3,4,6,5,2,0]),([w99,w3,w1,w4],[1,3,2,6,5,4,9,0]),([w131,w3,w1,w4],[5,6,3,4,2,1,0]),([w3,w1,w27,w4],[5,6,3,4,1,2,0]),([w10,w3,w1,w4],[5,6,1,4,2,3,7,0]),([w104,w3,w1,w4],[5,6,3,2,1,4,7,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w3,w1,w4],[1,3,2,4,5,6,0])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 63 (rfl)
def s6_T : Nat := 0x1ffa1ffa1ffa1ffa1ffa1ffa1ffa1ffa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,9,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w27,w4],[1,3])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w27,w4],[1,3,2,5]),([w1,w27,w4],[2,6,4]),([w3,w27,w4],[2,5,1]),([w10,w1,w4],[6,2,1,3,0]),([w104,w3,w4],[4,7,1,3,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w3,w1,w4],[1,4,2,3,7,8,9,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0xeefaeefaeefaeefaeefaeefaeefaeefa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,10,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RL (1,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RN (RL (1,2)) (RL (4,8))) (RL (4,2))) (RN (RL (4,0)) (RL (10,8))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w3,w1,w4,w0],[1,4,8,9,2,3,5,6,7,10])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0x3fdffec03fdffec03fdffec03fdffec
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,3,2,4]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0x5050505050505050505050505050505,5,[1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,2,4,0]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0x330033003300330033003300330033,3,[2,4,0]),(0x50505050505050505050505050505050,4,[1,3,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s4_B s4_L rfl,mkSlice (w:=0) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s5_B s5_L rfl,mkSlice (w:=4) s10_B s7_B s7_L rfl,mkSlice (w:=17) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=1) s10_B s1_B s1_L rfl,mkSlice (w:=0) s10_B s3_B s3_L rfl,mkSlice (w:=4) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,3)]))) (RL (0,[(2,1,2),(3,4,3)]))) (RN (RL (1,[(2,2,3)])) (RL (0,[(0,1,3),(1,1,3),(2,0,1)])))) (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(3,2,3),(1,4,1)]))) (RN (RL (0,[(1,0,1),(1,1,2)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(1,0,1),(3,2,3)])))) (RN (RN (RL (0,[(3,1,3),(2,0,1)])) (RL (0,[(2,1,3),(1,4,0)]))) (RN (RL (0,[(1,0,1),(0,4,2)])) (RL (0,[(3,0,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,3),(1,4,1),(0,1,3)]))) (RL (0,[(1,1,2),(0,4,3)]))) (RN (RL (1,[(1,2,3)])) (RL (2,[(3,0,1)])))) (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(0,1,3),(1,4,0)]))) (RN (RL (3,[(2,0,2)])) (RL (0,[(1,1,2)]))))) (RN (RN (RN (RL (8,[])) (RL (0,[(1,2,3),(2,4,1)]))) (RN (RL (3,[(1,0,1),(2,4,2)])) (RL (0,[(1,0,1),(0,1,3),(2,4,5)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(2,1,3)]))) (RN (RL (2,[(2,1,2)])) (RL (0,[(1,0,3),(0,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,3),(1,4,1)]))) (RL (0,[(2,1,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,1),(2,1,2)])))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(1,0,3),(2,4,2)]))) (RN (RL (0,[(1,0,1),(3,2,4)])) (RL (0,[(0,1,3),(2,0,1)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(3,1,3),(3,4,2),(1,0,5)]))) (RN (RL (0,[(3,1,3)])) (RL (0,[(1,0,1),(0,1,3)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (4,[(3,0,1)]))) (RN (RL (1,[(2,2,3),(1,4,0)])) (RL (0,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,1,3),(3,0,3)]))) (RL (0,[(1,2,3),(2,4,0)]))) (RN (RL (1,[(0,2,3),(1,2,3)])) (RL (2,[(0,0,1)])))) (RN (RN (RL (2,[(3,1,2)])) (RL (0,[(1,1,3)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(1,1,3),(2,0,1)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,2,3)]))) (RN (RL (3,[(1,1,2),(1,4,0)])) (RL (0,[(1,0,1),(3,1,3)])))) (RN (RN (RL (2,[(2,1,2),(1,3,0)])) (RL (0,[(2,1,3),(1,4,2)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(1,0,3),(2,4,1)]))))))))
def s10_t : Tabs := (68,41,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RL (16,17)) (RL (10,1))) (RL (21,28))) (RN (RN (RL (20,4)) (RL (24,1))) (RL (3,1)))) (RN (RN (RN (RL (5,1)) (RL (16,28))) (RL (12,4))) (RN (RL (8,1)) (RL (24,17))))) (RN (RN (RN (RN (RL (2,0)) (RL (8,4))) (RL (19,17))) (RN (RL (6,4)) (RL (13,28)))) (RN (RN (RN (RL (16,0)) (RL (9,1))) (RL (12,28))) (RN (RL (2,4)) (RL (5,29)))))) (RN (RN (RN (RN (RN (RL (5,4)) (RL (25,27))) (RL (18,26))) (RN (RL (20,28)) (RL (11,27)))) (RN (RN (RN (RL (24,26)) (RL (12,0))) (RL (21,17))) (RN (RL (11,26)) (RL (9,17))))) (RN (RN (RN (RN (RL (24,28)) (RL (19,26))) (RL (2,1))) (RN (RL (10,26)) (RL (22,26)))) (RN (RN (RN (RL (8,0)) (RL (22,28))) (RL (24,0))) (RN (RL (25,26)) (RL (25,17))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w52,w271,w0],[20,1,14,13,17,50,65,64]),([w117,w9,w163,w2],[7,14,20,2,28,33]),([w52,w0,w287,w9],[3,4,7,14,8]),([w52,w272,w0,w9],[3,14,7,17,13,20,2,8])]
noncomputable def s10_D3:=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w117,w52,w0,w9,w2],[7,14,20,2,4,17,13,8,92,44,0]),([w52,w0,w9,w163,w2],[7,14,1,4,17,28,13,65,44,70,0]),([w175,w52,w0,w9,w2],[7,14,1,4,17,13,33,8,50,44,43,64,0]),([w187,w52,w0,w2],[13,7,14,65,50,1,43,64,0]),([w186,w52,w0,w9,w2],[7,14,20,2,4,13,17,33,28,93,50,44,0]),([w11,w3,w4,w157,w2],[2,5,3,1,22,10,45,15,42])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w11,w1,w4,w9,w33,w2],[3,1,2,19,4,13,17,11,14,7,5,27,41,43]),([w3,w4,w157,w0,w2],[45,26,9,32,1,2,40,3,5,22,42,79,46,0]),([w1,w4,w0,w92,w9,w2],[3,4,16,9,14,5,1,15,46,13,18]),([w3,w1,w4,w15,w92,w2],[3,2,4,5,6,1,9,20,29,15,18,10,12,7,44]),([w173,w1,w4,w0,w2],[3,4,7,10,5,13,16,96,42,25,11,43,9,46,44,58]),([w57,w1,w4,w15,w31],[3,4,5,2,7,16,1,90,25,42,11,10,14,9,24,61,44]),([w57,w58,w4,w0,w2],[45,14,4,25,5,2,1,16,42,11,10,18,9,71]),([w52,w0,w9,w2],[50,3,13,7,14,4,17,1,43,0]),([w3,w58,w160,w0,w2],[50,10,45,12,1,2,28,32,7,15,57]),([w204,w3,w58,w0,w2],[87,28,45,12,10,1,2,57,5,46]),([w202,w58,w4,w0,w2],[45,14,4,5,32,1,2,18,3,42,10,9,48,71]),([w83,w3,w1,w4,w0],[45,4,42,3,22,2,1,24,19,11,6,31,47,46])]
noncomputable def s10_G5x1:=[([w1,w4,w149,w0,w9,w2],[3,5,19,17,13,1,2,22,15,16,7,10]),([w11,w3,w1,w4,w0,w81],[1,3,4,12,7,8,5,19,6,2,10,13,42,15,48]),([w11,w3,w1,w4,w92,w2],[1,3,2,19,4,8,5,18,9,15,42,48]),([w1,w4,w0,w81,w294,w2],[3,5,16,8,17,4,1,48]),([w1,w4,w0,w9,w81,w2],[3,4,16,5,1,13,17,2,15,10,9,43,58]),([w183,w3,w1,w4,w15,w0],[25,4,5,6,1,42,12,8,15,44]),([w124,w3,w1,w4,w15,w0],[25,4,5,6,1,42,12,8,15,44]),([w1,w4,w15,w9,w33,w2],[3,16,4,1,2,7,9,11,17,5,10,29,14,43]),([w1,w4,w0,w53,w164,w2],[11,1,7,17,27,16,3,4,48,45,47]),([w3,w1,w4,w15,w119],[2,3,4,5,18,7,6,42,10,11,9,108,61]),([w11,w49,w1,w4,w9,w2],[3,5,19,1,2,13,27,14,29,17,16,4,8,15,43,44])]
noncomputable def s10_G5x2:=[([w3,w58,w4,w160,w0,w2],[1,10,9,2,32,12,11,7,57,18,50,45]),([w3,w1,w4,w15,w0,w119],[3,4,2,5,6,42,12,15,61]),([w3,w1,w4,w15,w33,w31],[3,1,2,6,4,7,9,10,20,17,11,18,31,45]),([w3,w58,w4,w0,w33,w2],[1,6,7,2,3,9,10,4,17,18,12,44,47,46]),([w11,w3,w1,w146,w4,w2],[1,19,5,2,3,8,22,42,10,15,45,0]),([w3,w1,w4,w0,w81,w31],[3,2,4,5,6,10,1,12,20,17,15,8,9,42]),([w11,w83,w3,w1,w4,w0],[2,19,4,22,6,1,42,24,15])]
noncomputable def s10_D5:=(BN (BL s10_G5x0) (BN (BL s10_G5x1) (BL s10_G5x2)))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LN (LL s10_B s10_W s10_I4 s10_C5x1) (LL s10_B s10_W s10_I4 s10_C5x2)))
noncomputable def s10_G6x0:=[([w38,w3,w1,w4,w0,w2],[45,47,3,34,42,1,2,10,15,5,24,49,46]),([w1,w255,w0,w9,w2],[42,3,5,13,43,70,7,14,16,49,46,0]),([w11,w3,w1,w4,w0,w33,w2],[3,1,2,6,4,12,19,21,43,46,10,11,35,23,8,31,44,42,0]),([w233,w1,w4,w0,w2],[48,42,3,13,14,16,45,36,47,49,46]),([w1,w4,w15,w0,w9,w2],[3,4,16,5,42,95,1,2,13,44,11,7,9,14,8,43,52,0]),([w1,w4,w15,w0,w53,w2],[45,42,11,16,4,1,2,21,5,8,7,9,14,47,49,0]),([w56,w57,w1,w4,w0,w2],[45,11,4,5,42,2,16,1,7,58,8,14,20,10,18,9,24,48,43,54,0]),([w3,w1,w4,w0,w119,w2],[47,3,12,6,4,5,18,2,42,107,60,15,0]),([w3,w1,w146,w4,w0,w2],[45,48,3,1,2,18,6,5,22,47,20,29,24,42,59,0]),([w88,w1,w4,w0,w2],[47,86,2,26,4,5,3,18,13,1,6,15,42,43,44]),([w3,w58,w4,w0,w2],[42,10,4,12,18,9,1,45,2,57,46,44,59,49,47,0]),([w3,w1,w91,w0,w2],[48,42,3,18,21,89,1,2,7,6,23,44,43])]
noncomputable def s10_G6x1:=[([w125,w1,w0,w9,w2],[47,3,7,42,67,4,5,16,14,43]),([w218,w1,w4,w0,w2],[48,42,20,13,26,77,6,9,47,49,46]),([w11,w3,w1,w4,w15,w0],[45,4,19,22,6,2,1,7,42,12,8,9,11,14,13,23,21]),([w61,w3,w1,w4,w15,w0,w2],[2,19,8,1,3,5,6,42,43,46,7,15,21,23,45,0]),([w49,w1,w4,w0,w9,w2],[3,14,16,7,43,52,17,2,91,1,4,42,44,0]),([w61,w1,w4,w0,w9,w2],[3,42,13,52,16,1,94,29,43,9,27,44,0])]
noncomputable def s10_G6x2:=[([w57,w1,w4,w15,w0,w2],[3,4,5,16,7,2,21,1,99,42,25,11,44,9,8,14,56,43,68,54,0]),([w3,w1,w4,w0,w33,w2,w31],[3,2,1,6,4,12,10,20,17,11,28,23,43,46,18,21,44,42,0]),([w1,w4,w0,w53,w2],[47,84,42,3,2,5,16,4,14,43,15]),([w172,w1,w4,w15,w0,w2],[45,4,25,5,16,1,2,8,7,42,11,9,21,12,30,56,48,43,51]),([w3,w1,w4,w281,w0,w2],[45,47,3,6,4,5,8,42,1,2,15,12,49]),([w3,w1,w4,w283,w0,w2],[45,48,3,42,6,4,1,2,5,12,8]),([w3,w1,w4,w0,w92,w2],[48,3,12,6,1,9,5,4,2,18,82,20,29,47,42,0]),([w3,w1,w4,w15,w0,w31],[45,42,3,4,6,7,1,2,12,11,9,23,30,8,0]),([w125,w3,w1,w0,w2],[42,3,47,10,7,67,43,6,12]),([w193,w3,w1,w0,w2],[42,3,8,47,9,83,6,43,26,46])]
noncomputable def s10_G6x3:=[([w11,w3,w1,w4,w259,w0,w2],[1,3,19,21,2,22,23,53,10,9,13,11,6,4,24,48,42]),([w124,w3,w1,w4,w0,w2],[47,3,5,51,6,4,105,42,25,15,8,44,0]),([w56,w11,w3,w1,w4,w0],[45,19,4,22,42,11,26,23,7,24,2,1,9,8,6,31,0])]
noncomputable def s10_G6x4:=[([w170,w11,w3,w1,w4,w0,w2],[2,3,1,19,4,5,8,22,10,9,13,15,6,12,24,53,46,0]),([w26,w3,w1,w4,w15,w0],[42,6,4,11,5,9,8,56,109,21,1,7,43,48,0]),([w3,w1,w4,w15,w0,w33,w2],[3,1,6,4,2,7,21,9,45,20,11,10,12,8,72,47,0]),([w3,w1,w4,w15,w0,w164,w2],[3,1,6,4,2,8,7,9,21,45,20,13,11,10,23,30,48,43,0]),([w181,w3,w1,w4,w0,w2],[48,42,3,4,12,9,80,22,11,6,1,2]),([w1,w4,w0,w9,w33,w2],[11,7,16,52,14,1,43,17,66,2,3,5,42,0]),([w11,w3,w1,w4,w15,w0,w2],[2,19,4,22,6,1,42,3,5,8,15,51]),([w3,w1,w4,w149,w0,w2],[53,19,10,1,3,5,2,74,22,6,8,48,13,12,44,42,0])]
noncomputable def s10_G6x5:=[([w3,w1,w4,w15,w0,w34],[42,3,4,8,6,5,1,104,7,11,21,9,56,2,12,43,48,0]),([w11,w49,w3,w1,w4,w0,w2],[19,1,6,12,22,2,21,5,45,4,8,15,38,69,42,51,0]),([w11,w61,w3,w1,w4,w0,w2],[3,2,1,19,8,5,42,46,43,9,12,15,6,21,0]),([w57,w1,w4,w0,w2,w31],[3,4,5,42,2,101,14,18,25,1,11,10,60,16,27,8,44,43,68,54,0]),([w57,w11,w1,w4,w0,w2],[19,4,11,2,1,22,14,8,27,54,42,16,21,5,44,51,24,43,48]),([w56,w3,w1,w4,w0,w33,w2],[3,1,4,6,2,7,10,9,73,12,20,17,11,18,31,44,47,66,46,0]),([w49,w3,w1,w4,w0,w2,w31],[6,1,3,22,12,2,10,5,44,4,18,20,17,15,37,53,42,60]),([w3,w1,w4,w0,w81,w2],[48,3,8,6,1,10,5,4,76,2,7,20,13,47,42,0]),([w11,w1,w4,w0,w9,w2],[3,4,42,22,2,97,1,13,19,11,16,5,44,14,27,8,43,52,54,0])]
noncomputable def s10_D6:=(BN (BN (BL s10_G6x0) (BN (BN (BL s10_G6x1) (BL s10_G6x2)) (BL s10_G6x3))) (BN (BL s10_G6x4) (BL s10_G6x5)))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x1) (LL s10_B s10_W s10_I5 s10_C6x2)) (LL s10_B s10_W s10_I5 s10_C6x3))) (LN (LL s10_B s10_W s10_I5 s10_C6x4) (LL s10_B s10_W s10_I5 s10_C6x5)))
noncomputable def s10_G7x0:=[([w49,w3,w1,w4,w0,w2],[43,75,12,46,1,6,7,3,2,21,10,4,20,17,44,42,0]),([w61,w3,w1,w4,w0,w2],[43,19,46,18,1,81,8,2,3,9,23,42,13,6,0]),([w1,w4,w0,w9,w2],[3,4,9,14,55,5,16,1,2,43,17,42,11,13,47,0]),([w3,w1,w4,w0,w9,w2],[47,3,42,7,55,4,5,43,6,12,2,15,0]),([w3,w1,w4,w15,w0,w2],[3,1,4,5,62,73,42,2,6,21,9,11,20,13,12,30,45,46,49,63,0]),([w26,w3,w1,w4,w0,w2],[42,43,10,4,6,3,26,106,5,1,15,8,0]),([w57,w1,w4,w0,w2],[43,98,4,5,14,7,16,3,2,1,8,10,20,13,15,55,0]),([w56,w3,w1,w4,w0,w2],[42,3,2,5,88,18,1,10,9,11,4,72,8,12,6,24,43,44,46,62,0]),([w216,w3,w1,w4,w0,w2],[47,6,12,4,42,102,5,43,3,7,15,55]),([w3,w1,w4,w0,w2,w34],[42,43,3,8,4,103,5,6,26,2,15,0])]
noncomputable def s10_G7x1:=[([w11,w3,w1,w4,w0,w2],[2,3,4,63,1,22,53,42,26,21,19,5,11,6,23,7,13,24,46,62,0]),([w3,w1,w4,w0,w2,w13],[42,43,3,8,78,1,46,6,2,5,9,23,0]),([w3,w1,w4,w0,w33,w2],[43,100,12,1,7,46,3,6,2,21,10,20,17,5,42,0]),([w3,w1,w4,w0,w2,w31],[42,3,5,2,85,1,18,10,23,11,4,69,6,30,8,7,46,63,0])]
noncomputable def s10_D7:=(BN (BL s10_G7x0) (BL s10_G7x1))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LL s10_B s10_W s10_I6 s10_C7x1))
noncomputable def s10_G8x0:=[([w3,w1,w4,w0,w2],[2,3,4,39,26,9,59,5,10,1,43,6,25,11,0])]
noncomputable def s10_D8:=(BL s10_G8x0)
theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := rfl
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LL s10_B s10_W s10_I7 s10_C8x0)
theorem s10_L : LowN true s10_R s10_T 9 := lowSearchT s10_B s10_I8 48 (rfl)
def s11_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,4,s11_C.map (mkCut true s11_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0:=[([w3,w1,w4],[1,2,4,3])]
noncomputable def s11_D2:=(BL s11_G2x0)
theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 63 (rfl)
def s12_T : Nat := 0x1bf81bf81bf81bf81bf81bf81bf81bf8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,3,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,3,[2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=1) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s3_B s3_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(0,0,2)])))) (RN (RN (RL (2,[])) (RL (1,[(1,0,2)]))) (RN (RL (4,[])) (RL (0,[(0,1,2)])))))
def s12_t : Tabs := (8,21,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (12,13)) (RL (12,0))) (RL (8,0))) (RN (RN (RL (12,14)) (RL (11,1))) (RL (5,13)))) (RN (RN (RN (RL (3,1)) (RL (8,2))) (RL (9,1))) (RN (RL (4,0)) (RL (11,10))))) (RN (RN (RN (RN (RL (3,2)) (RL (6,10))) (RL (11,15))) (RN (RL (6,14)) (RL (5,1)))) (RN (RN (RN (RL (8,10)) (RL (9,10))) (RL (6,2))) (RN (RL (9,13)) (RL (7,15)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w194,w3,w1,w0],[4,3,1,2,22,23,24]),([w3,w1,w37,w150],[1,2,3,5,10]),([w3,w1,w152,w33],[1,2,3,4,9])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w43,w36,w3,w1,w0],[4,3,9,11,12,14,7,6,24,22]),([w3,w1,w4,w0,w33],[4,1,2,3,5,22,6,7]),([w178,w3,w1,w4,w0],[1,2,4,8,12,25,9,26]),([w43,w32,w3,w1,w4],[1,2,8,10,16,13,6,7,4,26]),([w3,w249,w4,w0],[10,7,11,15,3,4,2,22,25,23]),([w3,w111,w4,w0],[1,2,8,12,6,11,4,26,24])]
noncomputable def s12_G4x1:=[([w225,w1,w4,w0],[1,2,20,7,10,9,6,5,23,25,28]),([w3,w1,w4,w265,w0],[2,1,4,9,6,5,23]),([w43,w3,w1,w4,w16],[1,16,8,4,9,2,6,7,11,5,3,17,26]),([w3,w1,w4,w0,w289],[1,2,5,3,8,7,23]),([w68,w3,w1,w0,w33],[4,3,13,6,2,1,10,8,14,22,24,23]),([w36,w3,w1,w0,w33],[4,3,6,8,1,13,22,23,24,0]),([w3,w1,w4,w0,w161],[1,2,5,3,8,22,13,7]),([w3,w1,w4,w0,w286],[1,8,5,7,3,23,11,24,26,25]),([w3,w1,w4,w150,w0],[1,2,3,5,6,8,25,26,22,0]),([w227,w1,w4,w0],[1,5,3,10,7,9,6,23,24,25,22])]
noncomputable def s12_G4x2:=[([w3,w1,w4,w114,w0],[2,1,4,6,9,5,23]),([w3,w251,w4,w0],[14,5,9,27,8,23,6,22]),([w3,w1,w37,w4,w16],[1,2,4,5,9,11,3,8,13,12,7]),([w3,w1,w245,w4,w0],[2,3,5,14,10,23,11,24]),([w3,w1,w4,w257,w0],[1,13,5,9,4,3,23,14,24]),([w228,w1,w4,w0],[1,4,7,9,6,8,25,23,5,24,22,29]),([w221,w3,w1,w4,w0],[7,3,5,15,2,8,14,13,22]),([w3,w1,w141,w4,w0],[1,7,10,3,4,2,25,24,23]),([w49,w3,w1,w4,w0],[4,1,2,5,3,8,22,6,23,24])]
noncomputable def s12_G4x3:=[([w3,w1,w4,w152,w0],[2,1,4,7,3,5,11,23,22,24,0]),([w3,w1,w4,w0,w288],[1,2,4,8,7,5,11,21,23,26,24]),([w191,w3,w1,w4,w0],[1,2,4,6,7,25,19,17,26,22]),([w32,w3,w1,w37,w4],[2,1,7,12,25,26,4,8,22,0]),([w3,w1,w4,w117,w0],[1,2,3,5,7,10,25]),([w3,w1,w37,w0,w33],[4,1,2,3,5,6,22,0]),([w49,w3,w1,w0,w33],[1,4,3,2,15,22]),([w43,w49,w3,w1,w0],[1,4,3,14,12,15,2,6,22,0])]
noncomputable def s12_D4:=(BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BN (BL s12_G4x2) (BL s12_G4x3)))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x3 : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LN (LL s12_B s12_W s12_I3 s12_C4x2) (LL s12_B s12_W s12_I3 s12_C4x3)))
noncomputable def s12_G5x0:=[([w3,w1,w4,w0,w33],[1,2,4,3,8,6,13,5,10,22,18,7,23,24,26,25,0]),([w3,w1,w4,w45,w0],[2,6,11,1,25,12,10,26,24,23,22,0]),([w68,w3,w1,w4,w0],[13,5,3,6,22,12,24,23,1,7,26,25,0]),([w36,w3,w1,w4,w0],[3,5,11,6,7,23,24,12,22,26,25,0]),([w23,w3,w1,w4,w0],[1,2,13,6,10,22,26,12,25,5,24,23,0]),([w43,w3,w1,w4,w0],[1,4,2,22,3,8,9,11,10,7,6,17,24,26,23,25,0])]
noncomputable def s12_G5x1:=[([w10,w3,w1,w4,w0],[7,11,6,8,5,25,24,23,26,22,0]),([w3,w1,w37,w4,w0],[1,2,4,5,9,14,3,22,11,12,8,6,18,23,24,25,26,0]),([w226,w3,w1,w4,w0],[8,4,7,3,23,9,6,24,5,10,1,26,25,22,0]),([w57,w3,w1,w4,w0],[3,5,14,10,23,9,6,24,2,25,26,22,0]),([w3,w1,w4,w0,w16],[2,7,1,8,25,6,26,16,3,24,23,22,0]),([w32,w3,w1,w4,w0],[1,2,8,7,25,6,26,16,4,24,23,22,0]),([w49,w3,w1,w4,w0],[1,3,15,4,7,6,13,5,14,2,12,22,8,17,23,24,26,25,0])]
noncomputable def s12_D5:=(BN (BL s12_G5x0) (BL s12_G5x1))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1))
noncomputable def s12_G6x0:=[([w3,w1,w4,w0],[1,2,4,7,10,6,3,9,24,5,26,0])]
noncomputable def s12_D6:=(BL s12_G6x0)
theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
theorem s12_L : LowN true s12_R s12_T 7 := lowSearchT s12_B s12_I6 5 (rfl)
def s13_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,8,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0:=[([w248,w4],[1,2]),([w3,w134],[1,3,2])]
noncomputable def s13_D1:=(BL s13_G1x0)
theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := rfl
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0:=[([w3,w51,w4],[1,2,3,4,6,0]),([w23,w3,w4],[1,5,3]),([w3,w27,w4],[3,4,1]),([w104,w3,w4],[3,4,7,2,0])]
noncomputable def s13_D2:=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w3,w1,w4],[1,2,4,6,8,5,0])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0xaaacaaacaaacaaacaaacaaacaaacaaac
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0xaba0aba0aba0aba0aba0aba0aba0aba
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,8,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (1,0)) (RL (11,15))) (RN (RL (4,0)) (RL (7,13)))) (RN (RN (RL (1,2)) (RL (4,6))) (RN (RL (9,8)) (RL (4,12))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w3,w1,w4,w0],[1,3,5,6,4,2,7,8])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x3cdffc803cdffc803cdffc803cdffc8
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,3,1,4]),(0x55555555555555555555555555555555,7,[1,2,3,4]),(0x44444444444444444444444444444444,4,[2,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,4,0,2]),(0x550055005500550055005500550055,3,[1,4,2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,3,4]),(0x33333333333333333333333333333333,4,[3,0,4,2]),(0xf000f000f000f000f000f000f000f,3,[1,4,0]),(0x11111111111111111111111111111111,3,[3,4,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s4_B s4_L rfl,mkSlice (w:=0) s16_B s12_B s12_L rfl,mkSlice (w:=2) s16_B s2_B s2_L rfl,mkSlice (w:=17) s16_B s13_B s13_L rfl,mkSlice (w:=0) s16_B s14_B s14_L rfl,mkSlice (w:=0) s16_B s3_B s3_L rfl,mkSlice (w:=5) s16_B s11_B s11_L rfl,mkSlice (w:=0) s16_B s15_B s15_L rfl,mkSlice (w:=0) s16_B s3_B s3_L rfl,mkSlice (w:=0) s16_B s11_B s11_L rfl,mkSlice (w:=2) s16_B s2_B s2_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RL (0,[(0,1,2),(3,4,3)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(3,1,2),(3,2,3)]))) (RL (1,[(2,2,3),(3,4,0)])))) (RN (RN (RN (RL (10,[])) (RL (1,[(2,0,2),(0,4,3),(1,1,5)]))) (RL (3,[(1,0,1)]))) (RN (RL (2,[(1,0,2)])) (RL (0,[(0,1,3),(3,4,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(0,0,2),(1,2,3)]))) (RL (0,[(2,1,3),(3,4,2)]))) (RN (RL (1,[(0,0,2)])) (RL (1,[(2,0,3)])))) (RN (RN (RN (RL (1,[(0,0,3),(1,4,2)])) (RL (1,[(2,0,2),(3,4,3),(1,2,3)]))) (RL (1,[(2,2,3),(1,4,1)]))) (RN (RL (1,[(0,0,2),(1,4,1)])) (RL (0,[(1,0,1),(3,2,4)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,2),(1,4,3)]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (0,[(1,1,2),(0,2,3)])) (RL (1,[(2,0,2),(2,2,3)]))) (RL (1,[(2,0,3),(1,4,2)])))) (RN (RN (RN (RL (1,[(3,2,3)])) (RL (1,[(2,0,2),(0,4,3)]))) (RL (0,[(2,2,3),(1,4,1)]))) (RN (RL (0,[(1,0,1),(3,1,2)])) (RL (0,[(2,1,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(0,4,3)]))) (RL (1,[(1,0,2),(0,0,3),(1,5,1)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,1,3),(1,4,0)])))) (RN (RN (RN (RL (1,[(2,0,2),(3,4,3)])) (RL (1,[(2,0,2),(0,0,3)]))) (RL (0,[(3,1,3)]))) (RN (RL (0,[(0,1,2),(1,0,1)])) (RL (0,[(3,2,3),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2),(3,1,2)]))) (RL (1,[(1,2,3)]))) (RN (RN (RL (0,[(1,0,1),(0,2,3)])) (RL (1,[(2,0,2),(1,2,3)]))) (RL (0,[(2,2,3)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,2,3),(2,4,1)]))) (RL (0,[(1,2,3),(2,4,0)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(3,1,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2)]))) (RL (1,[(2,2,3)]))) (RN (RL (1,[(0,0,3),(1,4,1)])) (RL (0,[(3,1,3),(3,4,2)])))) (RN (RN (RN (RL (1,[(0,0,2),(3,4,3)])) (RL (0,[(3,1,2),(0,2,3)]))) (RL (0,[(2,1,3)]))) (RN (RL (0,[(1,0,1),(1,1,2)])) (RL (0,[(1,0,1),(0,2,3),(2,4,5)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,2),(1,4,3)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (0,[(3,1,3),(1,0,1)])) (RL (0,[(2,1,2)]))) (RL (0,[(2,1,3),(1,4,0)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,2),(3,4,3)]))) (RL (0,[(0,2,3),(2,0,4)]))) (RN (RL (0,[(0,1,2),(1,4,0)])) (RL (0,[(1,0,1),(0,2,4)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,1,2),(3,4,3)]))) (RL (2,[(1,0,1)]))) (RN (RL (1,[(0,0,3)])) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,4,0)])) (RL (1,[(2,0,2),(0,0,3),(1,5,1)]))) (RL (0,[(1,2,3)]))) (RN (RL (0,[(0,2,3),(1,4,1)])) (RL (0,[(1,0,1),(0,1,3)]))))))))
def s16_t : Tabs := (84,53,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (6,2)) (RL (14,26))) (RN (RL (8,2)) (RL (18,0)))) (RN (RN (RL (24,26)) (RL (10,1))) (RL (23,26)))) (RN (RN (RN (RL (6,4)) (RL (25,29))) (RN (RL (10,2)) (RL (13,20)))) (RN (RN (RL (18,2)) (RL (25,27))) (RL (16,26))))) (RN (RN (RN (RN (RL (3,2)) (RL (13,28))) (RN (RL (3,1)) (RL (19,27)))) (RN (RN (RL (8,1)) (RL (23,30))) (RL (3,27)))) (RN (RN (RN (RL (8,0)) (RL (24,0))) (RL (12,28))) (RN (RN (RL (25,17)) (RL (12,5))) (RL (23,28)))))) (RN (RN (RN (RN (RN (RL (16,17)) (RL (9,17))) (RN (RL (25,26)) (RL (15,29)))) (RN (RN (RL (19,17)) (RL (22,28))) (RL (19,21)))) (RN (RN (RN (RL (24,28)) (RL (22,26))) (RL (11,26))) (RN (RN (RL (18,26)) (RL (11,27))) (RL (24,17))))) (RN (RN (RN (RN (RL (25,28)) (RL (6,5))) (RN (RL (19,26)) (RL (22,20)))) (RN (RN (RL (10,26)) (RL (10,0))) (RL (15,26)))) (RN (RN (RN (RL (16,0)) (RL (12,4))) (RL (16,2))) (RN (RN (RL (16,20)) (RL (15,28))) (RL (14,28))))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w18,w21,w0,w9,w2],[4,8,28,19,5,57,25,24,7]),([w21,w0,w9,w16,w2],[4,8,28,19,5,57,17,11]),([w3,w159,w0,w16,w2],[2,8,17,5,14,19,4,25,3,24,55,58,56]),([w100,w1,w21,w0,w2],[2,11,25,5,8,19,1,3,24,54]),([w63,w21,w0,w16,w2],[2,18,8,25,17,5,3,19,24,55,56]),([w18,w21,w78,w0,w2],[8,28,19,7,47,4,3,25,24,60,56,55]),([w179,w1,w21,w0,w2],[36,8,28,3,7,2,19,60,17]),([w21,w78,w0,w16,w2],[8,28,17,25,19,4,2,3,7,55,60])]
noncomputable def s16_G4x1:=[([w3,w1,w21,w0,w285],[5,2,1,7,6,8,36,4,11,17,24,60]),([w1,w156,w78,w0,w2],[36,8,28,2,7,3,17,6,60,61,69]),([w3,w239,w4,w0,w2],[2,1,7,5,6,12,4,11,3,17,24,54]),([w18,w188,w3,w0,w2],[2,6,5,10,7,15,3,38,4,58]),([w1,w258,w0,w2],[36,18,7,43,8,3,22,60,54,56])]
noncomputable def s16_D4:=(BN (BL s16_G4x0) (BL s16_G4x1))
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x1 : K true s16_T s16_t 3 s16_D3 s16_G4x1 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LN (LL s16_B s16_W s16_I3 s16_C4x0) (LL s16_B s16_W s16_I3 s16_C4x1))
noncomputable def s16_G5x0:=[([w18,w30,w4,w0,w9,w2],[4,1,18,5,3,11,2,30,54,55,57,0])]
noncomputable def s16_G5x1:=[([w3,w1,w268,w0,w2],[60,7,10,57,5,56,15,58,17,54]),([w3,w30,w21,w0,w16,w2],[2,14,1,17,3,16,19,4,25,26,33,24,8,56,92,58,0]),([w174,w3,w1,w4,w0,w2],[3,21,1,15,6,2,8,13,57,4]),([w3,w69,w4,w0,w16,w2],[3,1,12,8,2,6,21,16,56,4,31,5]),([w18,w88,w1,w4,w0,w2],[8,2,1,16,13,47,9,15,57,14,55,4,54]),([w18,w3,w1,w91,w0,w2],[8,3,16,2,1,13,40,15,14,4,9,57]),([w3,w1,w269,w0,w2],[57,60,38,8,10,12,15,5,58,40,54]),([w3,w1,w159,w0,w2],[60,7,8,5,6,14,12,61,26,62,54,0])]
noncomputable def s16_G5x2:=[([w1,w90,w44,w0,w2],[60,7,10,57,25,5,1,56,54]),([w18,w3,w44,w0,w2],[57,19,6,2,1,10,7,3,15,58,56,17,4]),([w3,w139,w4,w0,w16,w2],[2,1,17,5,14,3,6,56,18,4,20,10,19,55,54,58,0]),([w3,w1,w148,w0,w2],[60,7,9,8,5,2,12,6,1,15,56,126,54]),([w18,w3,w21,w0,w2],[2,37,8,5,7,19,33,3,15,26,40,133,56,17,58,55,72,0]),([w3,w1,w156,w21,w0,w2],[5,2,8,33,7,19,60,17,6,61,57,71,0])]
noncomputable def s16_G5x3:=[([w1,w44,w274,w0,w2],[60,7,8,10,25,58,3,36,2,13,63]),([w18,w217,w1,w4,w0,w2],[3,16,46,1,13,11,9,56,19,14,4,41,50,47,55]),([w1,w21,w78,w0,w2],[60,7,8,19,25,28,3,4,2,26,69,61,0]),([w74,w3,w1,w21,w0,w2],[5,8,2,6,23,14,3,61,58,4,25,24,60,72]),([w207,w3,w30,w4,w0,w2],[2,14,6,17,19,3,1,10,55,5,4,20,26]),([w18,w103,w3,w4,w0,w2],[3,1,13,12,2,16,55,6,4,41]),([w1,w4,w15,w9,w16,w2],[4,1,18,8,11,2,3,13,59,16,14,30,22]),([w103,w3,w4,w0,w2],[58,5,12,1,3,2,29,16,13,17,55,4,31,6,54]),([w1,w4,w0,w53,w16,w2],[1,8,22,4,18,57,58,55,7,60]),([w1,w4,w0,w53,w162,w2],[1,8,20,7,4,3,13,18,57,60,58,55])]
noncomputable def s16_G5x4:=[([w11,w3,w1,w4,w0,w80],[2,5,16,12,6,3,7,8,54,1,14,4,11,17,55]),([w3,w1,w21,w0,w59,w2],[5,2,1,6,8,33,3,14,61,4,25,60,72]),([w1,w4,w0,w80,w292,w2],[4,1,5,18,20,7,55]),([w1,w4,w0,w59,w293,w2],[4,1,5,18,8,22,61]),([w3,w1,w4,w0,w80,w31],[5,2,1,9,6,14,3,4,20,15,7,13,54,57]),([w3,w1,w4,w15,w59,w2],[5,2,1,6,8,3,14,4,20,54,24,15,12,13,57,61]),([w82,w1,w4,w0,w9,w2],[4,1,5,18,22,8,10,60,20,13,7,63,76]),([w30,w1,w21,w0,w9,w2],[11,25,2,1,3,5,8,26,28,54,24,7,76,60,0]),([w100,w1,w4,w0,w2],[57,4,35,19,1,20,11,13,54,5,43,65,60]),([w69,w1,w4,w0,w9,w2],[4,1,8,22,11,2,3,5,31,10,7,59,54])]
noncomputable def s16_G5x5:=[([w100,w30,w1,w4,w0,w2],[4,20,11,1,2,54,13,5,55,115,0]),([w11,w3,w1,w4,w93,w2],[2,5,16,3,1,7,9,15,13,4,54,55]),([w176,w1,w4,w0,w2],[61,1,22,4,5,3,7,18,8,60,54,19,0])]
noncomputable def s16_G5x6:=[([w30,w63,w4,w0,w16,w2],[1,20,2,17,19,16,55,18,10,4,25,56,54,0]),([w1,w63,w4,w0,w59,w2],[5,18,2,1,6,8,22,61,4,20,54]),([w1,w44,w0,w9,w2],[4,1,19,8,28,25,11,2,5,3,10,93,59,84]),([w30,w4,w0,w9,w16,w2],[4,8,48,18,1,19,5,57,10,11,55,0]),([w1,w21,w0,w9,w2],[60,8,5,11,25,4,28,2,3,26,55,7,57,75,0]),([w72,w1,w4,w0,w9,w2],[4,1,8,18,30,2,3,13,59,7,11,55]),([w18,w1,w4,w0,w53,w2],[8,1,4,22,18,57,13,20,55,59,60]),([w72,w1,w4,w0,w53,w2],[7,8,1,4,3,13,18,30,57,20,61])]
noncomputable def s16_G5x7:=[([w3,w44,w0,w16,w2],[58,12,5,10,6,3,2,17,16,8,57,4,25,1,38,56]),([w3,w21,w0,w16,w2],[2,37,8,16,33,3,17,19,14,26,92,25,56,55,0]),([w3,w1,w4,w15,w16,w31],[3,1,2,16,14,8,13,4,22,9,6,15,27,57]),([w88,w1,w4,w0,w16,w2],[2,1,8,16,13,14,55,4,9,6,11,27,58]),([w3,w108,w4,w0,w16,w2],[3,1,13,2,6,32,14,16,8,56,4,20,57]),([w3,w1,w91,w0,w16,w2],[3,8,6,2,1,13,14,4,20,9,58,15,27,60]),([w3,w1,w4,w0,w291,w2],[3,7,1,8,2,16,14,13,57,4,11,6]),([w3,w1,w21,w15,w0,w2],[5,2,6,1,7,3,8,11,17,24,14,33,34,61,54,60,78])]
noncomputable def s16_G5x8:=[([w1,w270,w0,w9,w2],[57,26,60,11,8,25,5,1,13,54,7]),([w1,w63,w21,w0,w2],[60,7,8,5,25,1,28,6,61,26,54,0]),([w1,w4,w0,w9,w80,w2],[4,1,5,18,11,2,20,3,55,54,57]),([w1,w4,w0,w9,w59,w2],[4,1,5,18,8,22,14,11,63,54]),([w74,w1,w63,w4,w0,w2],[1,5,3,6,8,20,61,24,4,27,55,54,56,57]),([w30,w1,w21,w78,w0,w2],[25,7,36,35,3,2,69,26,28,24,97]),([w83,w3,w1,w4,w0],[57,10,6,5,39,54,16,58,27,1,56,62])]
noncomputable def s16_G5x9:=[([w18,w192,w3,w1,w0,w2],[1,2,23,13,6,3,7,5,14,4,11,9,29]),([w18,w209,w3,w4,w0,w2],[3,1,13,6,15,7,2,56,55,18,4,58,0]),([w1,w4,w0,w79,w9,w2],[4,1,5,18,11,30,3,2,7,8]),([w1,w4,w0,w93,w9,w2],[4,1,5,18,13,22,55]),([w1,w112,w4,w0,w9,w2],[4,5,10,11,2,20,16,3,1,55]),([w72,w17,w3,w4,w0,w2],[2,16,15,3,1,7,5,10,55,4,6,56])]
noncomputable def s16_G5x10:=[([w11,w3,w1,w148,w0,w2],[26,1,2,5,6,3,7,15,8,11,17,12,27,60,65,54]),([w122,w3,w69,w4,w0,w2],[2,1,3,16,7,5,42,15,8,4,11,17,12,62,0]),([w11,w3,w1,w44,w0,w2],[10,2,6,5,7,3,1,58,15,11,17,12,60,54]),([w11,w3,w1,w21,w0,w2],[26,1,2,5,6,3,7,14,8,11,17,33,39,60,58,54])]
noncomputable def s16_G5x11:=[([w3,w1,w241,w4,w0,w2],[2,7,5,10,6,14,3,1,58,4,11,60]),([w17,w3,w69,w4,w0,w2],[2,1,15,6,3,7,5,9,4,54,61]),([w11,w32,w1,w4,w9,w2],[4,1,5,10,2,3,16,11,30,18,7,59,54]),([w62,w1,w90,w4,w0,w2],[1,10,2,7,5,6,3,57,17,4,11,22,54]),([w62,w3,w1,w44,w0,w2],[10,15,5,2,6,7,1,3,4,17,57]),([w3,w1,w4,w0,w79,w31],[5,2,1,9,6,3,15,4,14,7,8,130,54]),([w3,w1,w4,w15,w93,w2],[5,2,1,9,6,3,13,4,30,14,12,8,55,57]),([w82,w3,w140,w4,w0,w2],[1,2,19,7,6,12,10,26,14,13,36,4,11,3,17,24,55,61,0]),([w18,w3,w112,w4,w0,w2],[2,16,10,5,7,3,1,29,4,11,6,55]),([w210,w3,w1,w4,w0,w2],[2,21,5,10,15,6,1,3,57,4]),([w177,w3,w1,w21,w0,w2],[5,8,2,19,7,6,60,4,17,24,15,61,59,71,0])]
noncomputable def s16_G5x12:=[([w11,w3,w1,w4,w0,w79],[3,16,5,12,2,1,7,13,15,4,11,17,59,6,56]),([w62,w1,w4,w0,w9,w2],[5,1,4,10,11,3,2,59,31,7,22,54]),([w11,w3,w138,w1,w4,w2],[2,5,16,10,7,3,1,54,14,4,40,59]),([w3,w1,w44,w0,w2,w31],[2,5,1,10,38,3,15,12,54,7,57]),([w3,w1,w44,w0,w2,w165],[7,2,5,10,6,1,15,3,17,56,54]),([w18,w17,w4,w0,w9,w2],[4,1,22,13,18,55,10,8,57]),([w11,w3,w1,w4,w59,w2],[2,16,7,5,3,1,9,14,54,8,4,6,61]),([w11,w1,w4,w9,w16,w2],[4,2,3,18,16,11,1,22,31,54,48,59,55]),([w18,w62,w3,w4,w0,w2],[2,16,5,10,15,7,3,1,17,4,6,56]),([w11,w74,w3,w1,w4,w2],[2,10,16,5,7,3,1,15,54,17,6,4,58]),([w11,w83,w3,w1,w4,w0],[5,16,10,6,54,39,57,9]),([w62,w3,w4,w0,w16,w2],[2,16,3,1,17,5,10,58,14,4,31,6,12,56])]
noncomputable def s16_D5:=(BN (BN (BN (BN (BN (BL s16_G5x0) (BN (BL s16_G5x1) (BL s16_G5x2))) (BL s16_G5x3)) (BL s16_G5x4)) (BN (BN (BL s16_G5x5) (BN (BL s16_G5x6) (BL s16_G5x7))) (BL s16_G5x8))) (BN (BN (BL s16_G5x9) (BN (BL s16_G5x10) (BL s16_G5x11))) (BL s16_G5x12)))
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x1 : K true s16_T s16_t 4 s16_D4 s16_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x2 : K true s16_T s16_t 4 s16_D4 s16_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x3 : K true s16_T s16_t 4 s16_D4 s16_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x4 : K true s16_T s16_t 4 s16_D4 s16_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x5 : K true s16_T s16_t 4 s16_D4 s16_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x6 : K true s16_T s16_t 4 s16_D4 s16_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x7 : K true s16_T s16_t 4 s16_D4 s16_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x8 : K true s16_T s16_t 4 s16_D4 s16_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x9 : K true s16_T s16_t 4 s16_D4 s16_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x10 : K true s16_T s16_t 4 s16_D4 s16_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x11 : K true s16_T s16_t 4 s16_D4 s16_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x12 : K true s16_T s16_t 4 s16_D4 s16_G5x12 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x0) (LN (LL s16_B s16_W s16_I4 s16_C5x1) (LL s16_B s16_W s16_I4 s16_C5x2))) (LL s16_B s16_W s16_I4 s16_C5x3)) (LL s16_B s16_W s16_I4 s16_C5x4)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x5) (LN (LL s16_B s16_W s16_I4 s16_C5x6) (LL s16_B s16_W s16_I4 s16_C5x7))) (LL s16_B s16_W s16_I4 s16_C5x8))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x9) (LN (LL s16_B s16_W s16_I4 s16_C5x10) (LL s16_B s16_W s16_I4 s16_C5x11))) (LL s16_B s16_W s16_I4 s16_C5x12)))
noncomputable def s16_G6x0:=[([w1,w90,w4,w0,w2],[54,5,7,1,81,2,18,3,6,55,22,56,59]),([w3,w1,w44,w0,w2],[82,19,38,7,1,12,3,58,56,5,10,2,54,93,11,60,65,0]),([w3,w238,w1,w4,w0,w2],[57,2,6,10,5,7,1,3,15,58,56,4,9,14,12,17,67,54,65,0]),([w56,w18,w3,w1,w4,w0,w2],[1,3,6,8,2,13,9,15,7,12,14,4,39,59,55,56,80,136,0]),([w3,w1,w21,w0,w2],[75,26,14,7,6,33,3,8,19,78,2,94,56,11,60,59,88,54,0]),([w3,w138,w1,w4,w0,w2],[57,62,2,6,12,1,15,3,5,10,4,9,54,55,67,0]),([w72,w3,w1,w4,w0,w2],[61,1,13,3,21,2,6,23,9,15,110,59,4,62,68,0])]
noncomputable def s16_G6x1:=[([w41,w1,w90,w4,w0,w2],[57,22,10,6,5,2,1,15,81,3,7,56,18,17,4,55,54,0]),([w18,w3,w41,w4,w0,w2],[57,12,2,6,19,1,9,119,10,3,7,15,56,18,4,55,0]),([w3,w41,w1,w44,w0,w2],[58,12,5,10,15,2,3,6,1,7,82,56,4,38,17,65,0]),([w3,w30,w4,w0,w16,w2],[55,1,17,2,14,6,8,9,5,32,3,72,18,4,20,10,59,56,54,0]),([w88,w1,w4,w0,w2],[54,1,5,11,105,2,14,8,6,46,9,59,62,63,0]),([w3,w58,w4,w0,w2],[62,54,5,1,2,9,8,6,17,3,12,55]),([w3,w108,w4,w0,w2],[54,1,5,7,90,3,2,14,6,9,13,32,56,102,59,0]),([w3,w108,w1,w4,w0,w2],[61,54,1,14,13,3,2,6,23,90,59,62,0]),([w3,w1,w91,w0,w2],[54,5,1,14,9,8,2,23,58,3,15,60,13,65,98,56,0])]
noncomputable def s16_G6x2:=[([w3,w1,w4,w15,w0,w16,w2],[3,1,6,2,9,8,21,13,16,57,4,14,12,7,55,0]),([w3,w1,w4,w15,w0,w162,w2],[3,1,6,2,7,8,13,21,16,57,4,11,9,14,12,34,55,56,0]),([w1,w4,w15,w0,w9,w2],[57,4,18,5,1,54,11,8,117,13,22,7,2,3,55,91,0]),([w1,w4,w15,w0,w53,w2],[57,4,18,5,54,21,1,8,58,7,13,22,2,3,63,0]),([w235,w1,w4,w0,w2],[54,55,11,5,1,4,35,58,45,60]),([w74,w3,w1,w4,w0,w2],[57,6,3,1,10,14,5,13,2,58,54,55,56,4,20,29,27,0]),([w76,w1,w4,w0,w2],[54,55,11,16,9,95,19,6,3,1,13,12,56]),([w1,w4,w0,w9,w16,w2],[4,8,55,1,2,22,18,83,20,3,57,31,16,11,70,54,0]),([w18,w32,w3,w4,w0,w2],[58,5,1,12,10,6,3,2,45,55,13,18,32,4,41,29,44,56,0])]
noncomputable def s16_G6x3:=[([w30,w1,w63,w4,w0,w2],[61,20,54,1,5,69,6,8,23,55,2,0]),([w3,w1,w4,w0,w284,w2],[54,1,52,9,21,8,2,16,12,3,6,96,56,62,104]),([w30,w1,w4,w0,w9,w2],[54,1,11,5,20,4,2,71,55,8,35,59,0]),([w11,w17,w3,w1,w4,w0,w2],[16,3,1,2,7,5,54,62,13,23,17,6,67,56,0]),([w3,w1,w4,w0,w80,w2],[55,7,6,1,2,14,5,9,8,124,3,4,11,54,66,56,0]),([w3,w1,w4,w0,w59,w2],[5,3,37,1,12,9,51,8,2,66,85,56,55,54,0]),([w3,w30,w1,w4,w15,w0,w2],[2,1,6,5,7,54,3,57,55,13,17,23,56,58,0]),([w11,w3,w1,w140,w4,w0,w2],[2,16,10,7,23,6,3,12,21,1,14,13,4,11,5,27,55,56,64,54,0]),([w122,w11,w3,w1,w4,w0,w2],[3,1,2,16,5,7,9,10,14,13,4,11,6,12,27,56,62,0])]
noncomputable def s16_G6x4:=[([w208,w1,w4,w0,w9,w2],[57,4,35,54,11,55,114,2]),([w18,w3,w30,w4,w0,w2],[2,37,1,45,8,5,15,56,7,3,32,132,131,55,54,29,59,0]),([w11,w3,w1,w4,w15,w0],[57,9,6,2,8,3,58,13,10,16,1,12,7,54,4,22,11,23,21]),([w32,w1,w4,w0,w9,w2],[57,4,35,19,1,55,112,18,11,41,10,43,2,3,74,54,0]),([w82,w3,w1,w4,w0,w2],[2,1,37,19,7,8,9,56,15,127,3,128,12,10,14,13,54,66,68,0])]
noncomputable def s16_G6x5:=[([w1,w4,w0,w53,w2],[54,5,1,7,108,22,4,18,8,20,58,56,62,63,0]),([w3,w41,w4,w0,w16,w2],[58,55,6,5,12,1,10,2,3,9,18,4,31,42,17,56,0]),([w3,w30,w1,w4,w0,w59,w2],[2,6,1,14,5,8,23,3,56,4,20,9,12,24,66,54,85,59,55,0]),([w3,w1,w4,w282,w0,w2],[57,54,9,6,12,55,58,2,3,5,1]),([w3,w1,w4,w280,w0,w2],[57,54,9,6,21,5,1,2,13,58,3,56,12,63,62]),([w3,w1,w4,w15,w0,w31],[57,9,6,2,5,1,54,12,23,34,8,53,3,13,7,58,0]),([w41,w1,w4,w0,w9,w2],[22,4,8,1,5,10,59,2,11,3,84,55,18,31,30,70,54,0]),([w18,w1,w4,w0,w9,w2],[4,1,8,2,3,22,18,11,80,13,55,57,30,54,41,0]),([w240,w1,w4,w0,w9,w2],[57,22,4,54,11,1,20,113,8,55,0]),([w56,w3,w1,w4,w0,w16,w2],[3,1,9,8,2,14,16,13,21,12,4,20,6,15,27,59,55,83,0]),([w18,w3,w1,w4,w15,w0,w2],[1,3,6,8,2,13,7,9,57,21,4,11,15,12,34,55,0]),([w72,w3,w1,w4,w15,w0,w2],[1,3,6,21,8,2,7,13,57,4,11,9,15,23,34,62,61,0])]
noncomputable def s16_G6x6:=[([w3,w30,w1,w21,w0,w2],[2,14,7,1,5,8,6,56,75,23,3,11,26,71,33,24,54,78,94,0]),([w3,w69,w1,w4,w0,w2],[61,1,12,3,21,2,6,15,107,10,8,4,5,54,62,67,0]),([w74,w3,w30,w1,w4,w0,w2],[1,2,6,5,8,14,23,61,3,4,20,10,13,24,55,54,66,57,58,0]),([w1,w63,w4,w0,w2],[54,5,1,7,69,2,18,3,6,22,55,8,56,0]),([w3,w139,w1,w4,w0,w2],[61,54,14,1,5,40,2,6,8,23,62,3,19,66,60,0]),([w56,w11,w3,w1,w4,w0],[57,10,6,5,46,23,8,39,54,16,13,1,27,7,58,0])]
noncomputable def s16_G6x7:=[([w3,w1,w4,w0,w16,w2,w31],[2,1,3,16,9,14,12,4,20,42,32,55,6,15,21,59,54,66,0]),([w11,w3,w1,w4,w0,w16,w2],[2,1,3,16,9,21,12,55,14,4,17,32,6,7,27,54,59,56,0]),([w11,w3,w30,w1,w4,w0,w2],[1,2,5,7,16,3,54,55,56,8,12,17,6,64,73,0]),([w18,w3,w1,w4,w0,w2,w295],[3,1,6,13,7,2,9,15,56,10,14,4,29,68,55,80,0]),([w126,w3,w1,w0,w2],[55,54,7,5,1,6,62,2,3,9,13,12]),([w18,w17,w3,w4,w0,w2],[55,16,13,3,15,19,1,12,2,134,6,7,10,9,4,54,56,59,0]),([w11,w3,w1,w4,w15,w0,w2],[5,16,2,9,6,3,54,10,1,7,64]),([w11,w3,w69,w1,w4,w0,w2],[2,1,3,16,7,12,21,23,10,15,8,4,11,5,6,27,61,62,0])]
noncomputable def s16_G6x8:=[([w3,w1,w112,w4,w0,w2],[55,7,16,2,1,14,5,10,3,125,6,23,59,4,11,54,0]),([w17,w1,w4,w0,w9,w2],[54,1,11,4,55,2,19,13,116,30,22,8,59,0]),([w3,w1,w4,w0,w79,w2],[5,3,1,37,7,9,15,2,13,129,68,56,21,54,55,0]),([w3,w1,w4,w0,w93,w2],[62,2,13,6,19,12,3,9,1,15,55,4,54,68,56,0]),([w18,w11,w3,w1,w4,w0,w2],[2,16,3,1,12,7,9,56,55,21,15,4,11,44,32,6,39,59,54,0]),([w62,w3,w1,w4,w0,w2],[3,5,1,37,7,10,15,2,12,86,21,56,67,54,59,0]),([w18,w3,w1,w4,w0,w79,w2],[3,1,6,2,7,9,15,13,56,5,21,4,29,54,55])]
noncomputable def s16_G6x9:=[([w32,w3,w1,w4,w0,w2,w31],[6,2,1,23,3,5,14,10,59,9,15,4,20,29,21,54,87,0]),([w17,w3,w1,w4,w15,w0,w2],[16,3,7,1,2,5,54,6,55,8,17,12,57,68,0]),([w3,w41,w1,w4,w0,w2,w165],[2,6,1,3,15,5,7,12,56,4,9,14,17,54,120,121,67,55,0]),([w3,w41,w1,w4,w0,w2,w31],[2,6,1,3,12,5,15,10,59,4,9,14,42,7,122,54,89,0]),([w18,w3,w1,w4,w0,w2,w31],[2,16,3,1,12,15,9,54,14,4,29,32,6,34,7,59,56,55,135,0]),([w82,w11,w3,w1,w4,w0,w2],[2,1,5,3,16,7,9,10,15,8,4,11,6,12,27,62,54,64,73,61,0]),([w180,w3,w1,w4,w0,w2],[55,54,1,6,9,12,10,13,62,2,3,24]),([w62,w3,w41,w1,w4,w0,w2],[2,16,15,3,1,7,12,56,4,21,17,6,55,54,58,67,86,0]),([w11,w32,w3,w1,w4,w0,w2],[2,16,5,10,6,23,3,21,58,14,9,7,4,44,54,64,0]),([w11,w1,w4,w0,w9,w2],[5,4,54,1,10,3,11,2,16,18,73,59,35,22,7,55,64,0]),([w11,w3,w41,w1,w4,w0,w2],[2,16,12,5,10,7,3,1,58,15,4,11,9,21,17,6,54,64,73,0])]
noncomputable def s16_D6:=(BN (BN (BN (BN (BN (BL []) (BN (BL s16_G6x0) (BL s16_G6x1))) (BL s16_G6x2)) (BL s16_G6x3)) (BN (BN (BL s16_G6x4) (BL s16_G6x5)) (BL s16_G6x6))) (BN (BN (BL s16_G6x7) (BL s16_G6x8)) (BL s16_G6x9)))
set_option maxHeartbeats 0 in theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x1 : K true s16_T s16_t 5 s16_D5 s16_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x2 : K true s16_T s16_t 5 s16_D5 s16_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x3 : K true s16_T s16_t 5 s16_D5 s16_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x4 : K true s16_T s16_t 5 s16_D5 s16_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x5 : K true s16_T s16_t 5 s16_D5 s16_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x6 : K true s16_T s16_t 5 s16_D5 s16_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x7 : K true s16_T s16_t 5 s16_D5 s16_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x8 : K true s16_T s16_t 5 s16_D5 s16_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x9 : K true s16_T s16_t 5 s16_D5 s16_G6x9 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LN (LN (LN (LN (LN levelEmpty (LN (LL s16_B s16_W s16_I5 s16_C6x0) (LL s16_B s16_W s16_I5 s16_C6x1))) (LL s16_B s16_W s16_I5 s16_C6x2)) (LL s16_B s16_W s16_I5 s16_C6x3)) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x4) (LL s16_B s16_W s16_I5 s16_C6x5)) (LL s16_B s16_W s16_I5 s16_C6x6))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x7) (LL s16_B s16_W s16_I5 s16_C6x8)) (LL s16_B s16_W s16_I5 s16_C6x9)))
noncomputable def s16_G7x0:=[([w1,w4,w0,w9,w2],[4,1,19,8,22,76,18,2,3,11,20,54,5,63,0]),([w3,w41,w1,w4,w0,w2],[74,118,8,12,2,1,6,10,15,55,3,56,5,7,4,9,17,59,54,70,0]),([w18,w3,w1,w4,w0,w2],[3,1,8,6,70,111,13,2,15,9,55,7,56,12,5,4,29,54,74,0]),([w167,w3,w1,w4,w0,w2],[54,1,21,3,103,2,6,10,9,8,56,62,5,49,23,77,106,0]),([w3,w1,w4,w15,w0,w2],[2,1,5,79,109,9,6,3,7,8,54,21,13,57,4,11,12,34,62,64,0]),([w32,w3,w1,w4,w0,w2],[55,6,23,2,137,5,8,3,1,21,14,9,7,4,20,29,10,59,74,54,0]),([w56,w3,w1,w4,w0,w2],[54,5,1,99,2,14,8,15,6,3,9,7,12,13,27,59,91,62,79,0]),([w3,w30,w1,w4,w0,w2],[77,88,7,14,2,1,6,3,5,8,54,55,23,56,4,11,24,0]),([w3,w1,w4,w0,w16,w2],[55,16,8,2,123,3,12,9,6,1,21,14,4,20,17,5,7,70,54,0])]
noncomputable def s16_G7x1:=[([w11,w3,w1,w4,w0,w2],[3,5,1,100,64,10,2,16,7,23,54,9,21,12,6,8,4,11,27,62,79,0]),([w3,w1,w4,w0,w2,w6],[54,7,55,101,2,16,3,6,10,9,24,5,1,13,12,8,63,0]),([w3,w1,w4,w0,w2,w31],[54,5,1,2,89,3,14,15,23,6,9,12,34,7,8,87,62,64,0]),([w17,w3,w1,w4,w0,w2],[62,2,15,16,55,7,5,3,6,1,13,12,54,8,4,49,77,0])]
noncomputable def s16_D7:=(BN (BL s16_G7x0) (BL s16_G7x1))
set_option maxHeartbeats 0 in theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x1 : K true s16_T s16_t 6 s16_D6 s16_G7x1 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LN (LL s16_B s16_W s16_I6 s16_C7x0) (LL s16_B s16_W s16_I6 s16_C7x1))
noncomputable def s16_G8x0:=[([w3,w1,w4,w0,w2],[2,5,65,63,9,7,14,1,6,3,8,12,4,11,0])]
noncomputable def s16_D8:=(BL s16_G8x0)
theorem s16_C8x0 : K true s16_T s16_t 7 s16_D7 s16_G8x0 = true := rfl
theorem s16_I8 : LevelNT true s16_T 8 s16_D8 := (LL s16_B s16_W s16_I7 s16_C8x0)
theorem s16_L : LowN true s16_R s16_T 9 := lowSearchT s16_B s16_I8 48 (rfl)
def s17_T : Nat := 0x7afffa007afffa007afffa007afffa0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,0,8),(4,0,16)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s17_B s12_B s12_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D6 : BTree StP := BL []
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := levelEmpty
noncomputable def s17_G7x0:=[([w3,w1,w4,w0,w2],[1])]
noncomputable def s17_D7:=(BL s17_G7x0)
theorem s17_C7x0 : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := rfl
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LL s17_B s17_W s17_I6 s17_C7x0)
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchT s17_B s17_I7 48 (rfl)
def s18_T : Nat := 0x3dddeccc3dddeccc3dddeccc3dddeccc
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s18_B s4_B s4_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D6 : BTree StP := BL []
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := levelEmpty
noncomputable def s18_G7x0:=[([w3,w1,w4,w0,w2],[1])]
noncomputable def s18_D7:=(BL s18_G7x0)
theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LL s18_B s18_W s18_I6 s18_C7x0)
theorem s18_L : LowN true s18_R s18_T 8 := lowSearchT s18_B s18_I7 48 (rfl)
def s19_T : Nat := 0x88f088f088f088f088f088f088f088f0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s3_B s3_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0xa8a8afa0a8a8afa0a8a8afa0a8a8afa0
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0x3333000033330000333300003333,3,[0,3,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s14_B s14_L rfl,mkSlice (w:=0) s20_B s19_B s19_L rfl,mkSlice (w:=0) s20_B s3_B s3_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s20_t : Tabs := (3,9,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (19,17)) (RL (21,17))) (RL (13,12))) (RN (RL (8,12)) (RL (8,24)))) (RN (RN (RL (19,18)) (RL (9,1))) (RN (RL (8,0)) (RL (19,3))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w3,w1,w4,w0,w2],[12,2,9,1,3,5,7,4,8,6,10,11])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 48 (rfl)
def s21_T : Nat := 0x6eee6eee6eee6eee6eee6eee6eee6eee
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s21_B s1_B s1_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,8,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D0 : BTree StP := BL []
theorem s22_I0 : LevelNT true s22_T 0 s22_D0 := levelEmpty
noncomputable def s22_G1x0:=[([w142,w4],[1,2]),([w1,w247],[1,6])]
noncomputable def s22_D1:=(BL s22_G1x0)
theorem s22_C1x0 : K true s22_T s22_t 0 s22_D0 s22_G1x0 = true := rfl
theorem s22_I1 : LevelNT true s22_T 1 s22_D1 := (LL s22_B s22_W s22_I0 s22_C1x0)
noncomputable def s22_G2x0:=[([w68,w1,w4],[1,4,3]),([w130,w1,w4],[1,4,2,7,0]),([w1,w27,w4],[3,5,1,6,2,0]),([w10,w1,w4],[7,3,1])]
noncomputable def s22_D2:=(BL s22_G2x0)
set_option maxHeartbeats 0 in theorem s22_C2x0 : K true s22_T s22_t 1 s22_D1 s22_G2x0 = true := rfl
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := (LL s22_B s22_W s22_I1 s22_C2x0)
noncomputable def s22_G3x0:=[([w3,w1,w4],[2,5,4,8,3,0])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 63 (rfl)
def s23_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := []
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  intro s hs; cases hs
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s23_t : Tabs := (0,8,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D0 : BTree StP := BL []
theorem s23_I0 : LevelNT true s23_T 0 s23_D0 := levelEmpty
noncomputable def s23_G1x0:=[([w3,w51],[1,3,2])]
noncomputable def s23_D1:=(BL s23_G1x0)
theorem s23_C1x0 : K true s23_T s23_t 0 s23_D0 s23_G1x0 = true := rfl
theorem s23_I1 : LevelNT true s23_T 1 s23_D1 := (LL s23_B s23_W s23_I0 s23_C1x0)
noncomputable def s23_G2x0:=[([w3,w51,w4],[1,6,3,2,5]),([w99,w3,w1],[1,4,0]),([w23,w3,w4],[1,6,0]),([w3,w51],[1,8,2,3]),([w3,w51,w1],[1,4,7,5,2])]
noncomputable def s23_D2:=(BL s23_G2x0)
set_option maxHeartbeats 0 in theorem s23_C2x0 : K true s23_T s23_t 1 s23_D1 s23_G2x0 = true := rfl
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := (LL s23_B s23_W s23_I1 s23_C2x0)
noncomputable def s23_G3x0:=[([w3,w1,w4],[1,2,5,4,6,3,7,0])]
noncomputable def s23_D3:=(BL s23_G3x0)
theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := rfl
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchT s23_B s23_I3 63 (rfl)
def s24_T : Nat := 0x7a807a807a807a807a807a807a807a8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s8_B s8_L rfl,mkSlice (w:=2) s24_B s13_B s13_L rfl,mkSlice (w:=0) s24_B s22_B s22_L rfl,mkSlice (w:=0) s24_B s23_B s23_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s24_t : Tabs := (4,6,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (10,11))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (3,1)))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D4 : BTree StP := BL []
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := levelEmpty
noncomputable def s24_G5x0:=[([w3,w1,w4,w0],[1,3,2,8,5,6,7,10,4,9])]
noncomputable def s24_D5:=(BL s24_G5x0)
theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 5 (rfl)
def s25_T : Nat := 0x2efc2efc2efc2efc2efc2efc2efc2efc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s25_B s5_B s5_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s25_D5:=(BL s25_G5x0)
theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_C5x0)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchT s25_B s25_I5 5 (rfl)
def s26_T : Nat := 0xaf3faf00af3faf00af3faf00af3faf0
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,0,16)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,4,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s26_B s25_B s25_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s26_t : Tabs := (1,0,s26_C.map (mkCut true s26_Z),RE,RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D5 : BTree StP := BL []
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := levelEmpty
noncomputable def s26_G6x0:=[([w3,w1,w4,w0,w2],[1])]
noncomputable def s26_D6:=(BL s26_G6x0)
theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_C6x0)
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchT s26_B s26_I6 48 (rfl)
def s27_T : Nat := 0x1afa1afa1afa1afa1afa1afa1afa1afa
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s1_B s1_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w3,w1,w4,w0],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def stop_T : Nat := 0x5577fe027777ce025577fe027777ce02
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,0,16),(5,12,44)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[2,1,5,4,0]),(0xffffffff00000000ffffffff00000000,9,[2,3,1,4,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[3,5,1,4,0]),(0x33333333333333333333333333333333,8,[2,4,3,5,0]),(0x33333333000000003333333300000000,7,[2,4,3,0]),(0xffff0000ffff0000ffff0000ffff,6,[3,5,1,0,2]),(0x33003300330033003300330033003300,7,[2,4,5,0]),(0x3030303030303030303030303030303,5,[0,4,3,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,6,[3,5,1,4]),(0xffffffff00000000ffffffff,7,[3,2,4,1,0]),(0xf0f0f0f000000000f0f0f0f,6,[3,4,0,1]),(0x3333000033330000333300003333,4,[3,5,0,2]),(0xf0f0000000000000f0f,3,[3,0,1]),(0x20202020202020202020202020202020,4,[4,3,5]),(0xff00ff0000000000ff00ff,4,[4,2,0,1]),(0xf0f0f0f000000000f0f0f0f000000000,5,[3,1,4,0]),(0xc0c0c0c000000000c0c0c0c,3,[3,4,0]),(0xa000a000a000a000a000a000a000a000,4,[1,5,4]),(0xa0a0a0a000000000a0a0a0a0,4,[3,4,1]),(0x3300000033000000330000003300,3,[5,0,2]),(0xa0a0a0a000000000a0a0a0a000000000,4,[3,1,4]),(0xc0c0c0c000000000c0c0c0c000000000,3,[3,4,0]),(0x30303030000000003030303000000000,4,[3,4,0]),(0x33003300000000003300330000000000,4,[2,0,4]),(0xf000f00000000000f000f00000000,3,[4,0,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) stop_B s10_B s10_L rfl,mkSlice (w:=32) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=32) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=8) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=5) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s3_B s3_L rfl,mkSlice (w:=5) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=36) stop_B s27_B s27_L rfl,mkSlice (w:=2) stop_B s11_B s11_L rfl,mkSlice (w:=13) stop_B s8_B s8_L rfl,mkSlice (w:=5) stop_B s22_B s22_L rfl,mkSlice (w:=8) stop_B s3_B s3_L rfl,mkSlice (w:=37) stop_B s13_B s13_L rfl,mkSlice (w:=38) stop_B s11_B s11_L rfl,mkSlice (w:=36) stop_B s1_B s1_L rfl,mkSlice (w:=40) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(3,1,4),(1,1,3),(2,0,6)]))) (RN (RL (0,[(1,0,1),(3,3,4)])) (RL (0,[(3,0,4),(0,3,4),(3,1,2)])))) (RN (RN (RL (0,[(0,3,4)])) (RL (0,[(1,0,3),(3,3,4),(2,6,1)]))) (RL (0,[(1,1,3),(1,0,5),(3,3,6)])))) (RN (RN (RN (RL (2,[(0,3,4)])) (RL (0,[(1,0,4),(2,5,1)]))) (RL (0,[(1,3,4),(3,1,3)]))) (RN (RN (RL (0,[(0,3,4),(1,5,0),(3,1,6)])) (RL (1,[(0,3,4),(1,0,3),(3,5,6)]))) (RL (0,[(3,1,2),(3,0,3)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,0,4),(0,5,3),(3,1,2)]))) (RN (RL (0,[(1,0,3),(0,2,5),(1,1,6),(3,3,7)])) (RL (1,[(0,3,4),(1,5,2),(2,0,3)])))) (RN (RN (RL (1,[(2,0,2),(1,5,3)])) (RL (0,[(0,3,4),(1,3,4),(3,1,2)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (3,[(0,1,4),(3,1,4)])) (RL (0,[(1,1,4),(0,3,4),(2,0,3)]))) (RL (0,[(3,3,4),(1,5,1),(2,3,4)]))) (RN (RN (RL (0,[(1,0,3),(3,1,3)])) (RL (0,[(0,3,4),(3,1,2)]))) (RL (0,[(1,0,3),(0,2,5),(3,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,3,4),(3,2,4)]))) (RN (RL (0,[(1,1,3),(3,3,4)])) (RL (1,[(1,0,4),(2,5,3)])))) (RN (RN (RL (4,[(3,1,3)])) (RL (0,[(3,1,4),(1,5,3),(0,3,4),(2,0,3)]))) (RL (0,[(1,1,3),(1,0,5),(3,1,6)])))) (RN (RN (RN (RL (2,[(0,3,4),(3,2,4)])) (RL (1,[(2,0,3),(1,2,4),(2,6,3)]))) (RL (1,[(3,3,4),(2,3,4),(1,5,6)]))) (RN (RN (RL (1,[(3,3,4),(2,5,2)])) (RL (0,[(2,0,3),(1,5,1),(0,3,4)]))) (RL (0,[(2,3,4),(1,5,0),(3,1,6)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3)])) (RL (1,[(1,2,3)]))) (RN (RL (0,[(2,0,3)])) (RL (1,[(3,0,4)])))) (RN (RN (RL (1,[(2,3,4),(1,5,2),(2,0,3)])) (RL (0,[(0,3,4),(1,3,4),(3,5,6)]))) (RL (0,[(2,0,3),(3,3,4)])))) (RN (RN (RN (RL (0,[(3,1,3),(1,5,0)])) (RL (0,[(3,1,4),(0,3,4),(2,0,6)]))) (RL (0,[(3,1,3),(1,5,4)]))) (RN (RN (RL (1,[(3,2,4),(0,3,4)])) (RL (0,[(3,0,4),(3,5,3),(3,1,2)]))) (RL (1,[(1,0,4),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(3,2,4),(2,3,4)]))) (RN (RL (0,[(2,0,1),(3,3,4)])) (RL (0,[(1,0,4),(0,5,2),(1,1,6),(1,3,7)])))) (RN (RN (RL (1,[(2,3,4),(3,5,1)])) (RL (0,[(3,1,4),(1,5,3)]))) (RL (0,[(2,0,3),(2,3,4)])))) (RN (RN (RN (RL (2,[(1,2,3),(0,5,4)])) (RL (0,[(3,1,4)]))) (RL (0,[(1,3,4),(1,1,3),(0,6,4)]))) (RN (RN (RL (1,[(0,3,4),(1,5,0)])) (RL (0,[(2,0,3),(0,3,4)]))) (RL (0,[(2,3,4),(1,5,1),(2,0,1)]))))) (RN (RN (RN (RN (RL (17,[])) (RL (1,[(3,2,3)]))) (RN (RL (1,[(2,0,3),(1,5,2),(1,3,6),(0,1,7)])) (RL (0,[(0,3,4),(3,3,4),(1,0,1)])))) (RN (RN (RL (6,[(2,0,1),(1,1,3)])) (RL (1,[(0,3,4),(1,3,4),(2,0,2)]))) (RL (0,[(1,1,3),(0,5,4)])))) (RN (RN (RN (RL (0,[(1,0,1),(2,5,3),(2,4,6)])) (RL (0,[(1,1,4),(0,3,4),(2,0,6)]))) (RL (0,[(1,3,4),(2,0,3)]))) (RN (RN (RL (23,[(1,0,2)])) (RL (0,[(2,0,1),(1,5,3),(0,3,4)]))) (RL (1,[(2,3,4),(3,5,1),(2,0,3),(1,7,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,4),(3,1,3),(2,5,6)]))) (RN (RL (1,[(2,0,3),(1,5,2),(1,4,6)])) (RL (0,[(0,3,4),(3,5,0),(1,1,6)])))) (RN (RN (RL (0,[(0,3,4),(2,0,1),(1,5,6)])) (RL (1,[(1,0,2),(2,5,3),(0,3,4)]))) (RL (0,[(1,1,3),(2,0,3),(1,6,1)])))) (RN (RN (RN (RL (0,[])) (RL (8,[(3,2,3)]))) (RL (1,[(2,0,3),(1,5,2),(2,4,6),(1,3,7)]))) (RN (RN (RL (0,[(3,3,4),(2,5,1)])) (RL (0,[(0,3,4),(1,0,3),(3,5,6)]))) (RL (0,[(2,3,4),(1,5,0),(3,1,2)]))))) (RN (RN (RN (RN (RL (2,[(3,3,4)])) (RL (0,[(1,0,4),(1,1,3),(0,6,4)]))) (RN (RL (0,[(1,3,4),(2,0,3),(1,6,1)])) (RL (0,[(3,0,4),(1,1,3),(0,6,4)])))) (RN (RN (RL (0,[(0,3,4),(3,3,4)])) (RL (0,[(0,3,4),(3,5,0)]))) (RL (0,[(1,0,3),(2,5,1),(0,2,5)])))) (RN (RN (RN (RL (6,[(2,0,1),(3,1,3)])) (RL (5,[(0,0,1)]))) (RL (0,[(2,3,4),(2,0,1),(1,5,6)]))) (RN (RN (RL (1,[(3,3,4),(2,3,4)])) (RL (1,[(3,0,4),(1,5,3)]))) (RL (5,[(1,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,0,4),(0,3,4),(3,1,2)]))) (RN (RL (1,[(3,3,4),(2,3,4),(2,0,2)])) (RL (0,[(3,0,4),(1,5,1),(0,3,4)])))) (RN (RN (RL (1,[(0,3,4),(2,0,3),(1,6,2),(1,4,7)])) (RL (0,[(3,3,4),(2,5,1),(0,3,4)]))) (RL (1,[(2,3,4),(2,0,3),(1,6,2),(2,4,7)])))) (RN (RN (RN (RL (3,[(0,1,4),(2,0,1)])) (RL (1,[(0,3,4),(2,5,2)]))) (RL (0,[(1,3,4),(1,1,3)]))) (RN (RN (RL (1,[(3,3,4),(1,0,3)])) (RL (0,[(1,3,4),(2,0,1)]))) (RL (0,[(2,3,4),(1,5,1),(2,0,3),(2,2,6)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,0,4),(3,1,2)]))) (RN (RL (0,[(1,0,3),(2,5,1),(0,2,6)])) (RL (0,[(0,3,4),(3,3,4),(3,1,2)])))) (RN (RN (RL (0,[(2,0,3),(1,5,1)])) (RL (0,[(0,3,4),(1,3,4),(2,6,1)]))) (RL (0,[(1,1,3)])))) (RN (RN (RN (RL (3,[(2,1,4),(3,5,2),(0,3,6)])) (RL (1,[(1,2,4),(0,3,4)]))) (RL (1,[(2,0,3),(1,5,2)]))) (RN (RN (RL (7,[(0,2,3),(3,4,1)])) (RL (1,[(2,0,2),(0,3,4)]))) (RL (1,[(2,3,4),(3,5,1),(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (19,[])) (RL (0,[(3,1,4),(0,3,4),(2,0,3)]))) (RN (RL (0,[(3,1,3),(3,3,4)])) (RL (0,[(0,3,4),(3,3,4),(1,6,1)])))) (RN (RN (RL (2,[(1,2,3),(2,5,4)])) (RL (0,[(3,1,4),(0,3,5)]))) (RL (0,[(1,0,1),(2,5,3),(1,4,6)])))) (RN (RN (RN (RL (10,[(0,0,3)])) (RL (1,[(1,2,4),(2,5,3)]))) (RL (0,[(3,3,4),(2,3,4),(1,5,6)]))) (RN (RN (RL (2,[(1,2,3),(0,5,0)])) (RL (1,[(1,0,3),(0,3,4)]))) (RL (0,[(2,3,4),(1,5,0),(1,1,3)]))))) (RN (RN (RN (RN (RL (2,[(3,2,3)])) (RL (0,[(1,0,4),(1,1,3),(0,5,6)]))) (RN (RL (1,[(2,0,3)])) (RL (2,[(3,2,3),(1,5,4)])))) (RN (RN (RL (0,[(2,3,4),(3,5,2)])) (RL (0,[(0,3,4),(2,0,5),(3,1,2)]))) (RL (0,[(2,0,3),(1,5,1),(3,3,4)])))) (RN (RN (RN (RL (2,[(2,3,4),(3,2,4)])) (RL (1,[(3,2,4)]))) (RL (0,[(1,1,3),(1,0,5),(0,2,6)]))) (RN (RN (RL (0,[(1,1,3),(1,0,3)])) (RL (0,[(3,0,4),(3,5,3)]))) (RL (0,[(1,0,4),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,1,4),(2,3,4),(1,1,3)]))) (RN (RL (0,[(2,0,1),(1,5,3),(3,3,4)])) (RL (3,[(1,0,4),(0,5,3),(0,2,6)])))) (RN (RN (RL (1,[(0,3,4),(1,0,3),(3,5,6),(1,2,7)])) (RL (2,[(3,2,4),(1,5,3)]))) (RL (1,[(3,0,3)])))) (RN (RN (RN (RL (2,[(0,3,4),(1,2,4)])) (RL (0,[(2,0,3),(1,1,4)]))) (RL (1,[(2,0,3),(1,5,2),(1,4,6),(3,3,7)]))) (RN (RN (RL (0,[(1,0,1),(0,3,5)])) (RL (1,[(0,3,4),(2,0,3),(1,6,2),(2,4,7)]))) (RL (0,[(2,3,4),(1,5,1),(2,0,3),(3,1,2)]))))) (RN (RN (RN (RN (RL (20,[])) (RL (0,[(1,0,4),(3,1,3)]))) (RN (RL (0,[(1,3,4),(2,0,3),(3,1,2)])) (RL (4,[(3,0,3)])))) (RN (RN (RL (0,[(0,3,4),(1,5,1)])) (RL (0,[(2,0,1),(1,5,3)]))) (RL (0,[(1,1,3),(2,4,5)])))) (RN (RN (RN (RL (2,[(2,3,4),(3,5,0)])) (RL (0,[(3,3,4),(2,5,1),(2,3,4)]))) (RL (1,[(2,0,3),(1,5,2),(1,3,6)]))) (RN (RN (RL (0,[(1,0,3),(0,2,5),(1,1,6),(1,3,7)])) (RL (1,[(3,0,4),(0,3,4)]))) (RL (0,[(3,1,3),(1,5,0),(0,2,6)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,4),(0,5,3)]))) (RN (RL (0,[(1,0,3),(0,2,5),(1,1,6),(2,5,7)])) (RL (1,[(0,3,4),(1,5,2),(2,0,5)])))) (RN (RN (RL (1,[(1,0,2),(2,5,3),(2,4,6)])) (RL (1,[(1,0,2),(0,3,4)]))) (RL (0,[(2,0,1),(1,5,3),(0,2,6)])))) (RN (RN (RN (RL (2,[(2,1,2)])) (RL (0,[(1,1,4),(0,5,3)]))) (RL (0,[(2,0,3),(1,5,1),(1,4,6)]))) (RN (RN (RL (1,[(3,2,4),(3,5,3),(2,1,6)])) (RL (0,[(0,3,4),(1,0,3),(3,5,6),(3,1,2)]))) (RL (0,[(3,1,2),(1,0,3),(0,5,6)]))))) (RN (RN (RN (RN (RL (2,[(1,3,4)])) (RL (0,[(1,0,4),(2,5,1),(1,1,3)]))) (RN (RL (0,[(1,3,4),(2,5,1)])) (RL (0,[(1,1,3),(3,0,4)])))) (RN (RN (RL (8,[(1,1,2),(0,4,0)])) (RL (1,[(0,3,4),(2,0,5),(1,2,6),(2,4,7)]))) (RL (0,[(2,3,4),(1,5,1),(2,0,6)])))) (RN (RN (RN (RL (0,[(1,0,1),(2,5,3)])) (RL (0,[(3,1,4),(3,3,4),(1,6,1)]))) (RL (1,[(2,3,4)]))) (RN (RN (RL (1,[(2,0,3),(1,5,2),(1,4,6),(0,1,7)])) (RL (0,[(3,0,4),(1,5,3),(0,3,4)]))) (RL (0,[(2,0,3),(3,1,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(3,1,4),(1,1,3),(1,0,6)]))) (RN (RL (0,[(3,3,4),(2,3,4),(3,1,2)])) (RL (0,[(3,0,4),(1,5,1)])))) (RN (RN (RL (1,[(2,3,4),(1,5,2)])) (RL (0,[(1,0,4),(2,5,3),(1,1,6)]))) (RL (2,[(2,3,4),(1,2,4)])))) (RN (RN (RN (RL (5,[(3,2,3)])) (RL (1,[(3,3,4),(1,5,2)]))) (RL (1,[(1,3,4),(1,2,3)]))) (RN (RN (RL (0,[(0,3,4),(1,5,0)])) (RL (1,[(1,3,4),(2,0,2)]))) (RL (0,[(2,3,4),(1,5,1),(2,2,6)]))))) (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (4,[(1,0,3)]))) (RN (RL (0,[(3,1,2),(2,0,3),(3,3,4)])) (RL (0,[(0,3,4),(1,5,1),(1,0,3)])))) (RN (RN (RL (1,[(0,3,4),(1,0,4),(2,6,3)])) (RL (1,[(0,3,4),(1,3,4)]))) (RL (0,[(1,1,3),(1,0,3),(2,6,1),(0,2,7)])))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (0,[(0,3,4),(1,1,4),(2,6,3)]))) (RL (1,[(2,0,3),(1,5,2),(2,4,6)]))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(1,1,3),(0,3,4)]))) (RL (0,[(3,1,3),(3,5,0)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(3,1,4),(3,3,4)]))) (RN (RL (1,[(3,3,4),(1,2,3)])) (RL (0,[(1,0,4),(2,5,3)])))) (RN (RN (RL (4,[(0,1,3)])) (RL (0,[(3,1,4),(1,5,3),(0,3,4),(2,6,7)]))) (RL (0,[(1,0,3),(1,5,1)])))) (RN (RN (RN (RL (2,[(3,2,4)])) (RL (0,[(2,0,3),(1,1,4),(2,6,3)]))) (RL (0,[(2,0,3),(1,5,1),(2,4,6)]))) (RN (RN (RL (2,[(1,2,4),(2,5,3)])) (RL (0,[(1,0,3),(2,5,1),(0,3,4)]))) (RL (0,[(2,3,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (4,[(2,0,1)])) (RL (0,[(1,0,4),(0,5,2),(1,1,3)]))) (RN (RL (0,[(1,3,4),(3,1,2)])) (RL (0,[(3,1,3),(3,0,4)])))) (RN (RN (RL (0,[(2,3,4)])) (RL (1,[(0,3,4)]))) (RL (1,[(2,0,3),(3,3,4)])))) (RN (RN (RN (RL (6,[(1,0,1),(3,1,3)])) (RL (0,[(3,1,4),(0,3,4),(1,0,6)]))) (RL (0,[(1,1,3),(2,0,5)]))) (RN (RN (RL (1,[(1,0,3),(3,2,4)])) (RL (1,[(3,0,4),(3,5,3)]))) (RL (0,[(0,3,4),(1,0,4),(2,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,4),(2,3,4),(2,0,3)]))) (RN (RL (1,[(2,0,2),(3,3,4)])) (RL (2,[(0,1,4),(1,5,2),(0,0,6)])))) (RN (RN (RL (0,[(1,0,3),(2,5,1)])) (RL (0,[(3,1,4),(1,5,3),(2,0,3)]))) (RL (1,[(2,3,4),(2,0,3)])))) (RN (RN (RN (RL (2,[(2,3,4)])) (RL (1,[(2,0,3),(1,2,4)]))) (RL (0,[(2,0,3),(3,3,4),(1,6,1)]))) (RN (RN (RL (0,[(0,3,4),(1,5,0),(3,1,2)])) (RL (1,[(0,3,4),(2,0,3),(1,6,2)]))) (RL (0,[(2,3,4),(1,5,1),(3,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,4),(0,5,2),(3,1,3)]))) (RN (RL (0,[(2,0,3),(1,5,1),(1,3,6)])) (RL (0,[(1,3,4)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(0,3,4),(1,3,4),(3,5,6),(3,1,2)]))) (RL (0,[(1,1,3),(3,1,3),(3,6,4)])))) (RN (RN (RN (RL (2,[(3,2,3),(3,5,4)])) (RL (0,[(1,1,4),(0,3,4),(2,5,6)]))) (RL (1,[(1,3,4),(2,0,3),(1,6,2)]))) (RN (RN (RL (0,[(3,1,4),(0,3,4),(1,6,1)])) (RL (0,[(3,0,4)]))) (RL (1,[(2,3,4),(3,5,1),(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,0,4),(0,5,3)]))) (RN (RL (0,[(3,1,2),(3,3,4)])) (RL (0,[(0,3,4),(1,5,0),(1,1,3)])))) (RN (RN (RL (0,[(3,3,4),(1,5,1)])) (RL (0,[(1,0,1),(2,5,3),(0,3,4)]))) (RL (0,[(1,0,3),(0,2,5),(1,1,3)])))) (RN (RN (RN (RL (3,[(0,1,4),(2,0,5)])) (RL (1,[(1,2,4),(0,5,3)]))) (RL (0,[(3,3,4),(1,1,3),(0,6,4)]))) (RN (RN (RL (0,[(3,1,4),(1,1,3)])) (RL (0,[(1,0,3),(0,3,4)]))) (RL (0,[(3,1,2),(2,0,3)]))))) (RN (RN (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(1,0,4)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(3,0,4),(1,1,3),(3,5,6)])))) (RN (RN (RL (1,[(0,3,4),(3,3,4)])) (RL (1,[(0,3,4),(2,0,5),(1,2,6)]))) (RL (0,[(1,1,3),(1,4,5)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(3,1,4),(3,3,5)]))) (RL (0,[(2,0,1),(2,3,4)]))) (RN (RN (RL (0,[(1,0,1),(2,5,3),(3,3,4)])) (RL (0,[(3,0,4),(1,5,3)]))) (RL (1,[(2,0,3),(3,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,1,4),(1,0,3),(1,1,3)]))) (RN (RL (1,[(1,0,2),(2,5,3),(3,3,4)])) (RL (0,[(1,0,4),(0,5,2)])))) (RN (RN (RL (1,[(3,3,4)])) (RL (1,[(3,2,4),(1,5,3)]))) (RL (1,[(2,3,4),(2,0,3),(1,6,2)])))) (RN (RN (RN (RL (2,[(2,3,4),(1,5,2)])) (RL (0,[(0,3,4),(2,5,1)]))) (RL (0,[(1,3,4),(2,5,1),(1,1,3)]))) (RN (RN (RL (0,[(1,0,4),(0,5,2),(1,1,6)])) (RL (1,[(2,0,3),(0,3,4)]))) (RL (0,[(2,3,4),(1,5,1),(2,0,3)]))))) (RN (RN (RN (RN (RL (3,[(0,1,4)])) (RL (1,[(1,0,4)]))) (RN (RL (0,[(3,0,3),(1,5,1)])) (RL (1,[(0,3,4),(3,3,4),(2,0,2)])))) (RN (RN (RL (1,[(1,3,4),(2,5,2),(2,0,3)])) (RL (0,[(0,3,4),(1,3,4)]))) (RL (1,[(1,2,3),(0,5,4),(2,0,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(0,2,5),(1,1,6)])) (RL (0,[(1,1,4),(0,3,4)]))) (RL (1,[(1,3,4),(2,0,3)]))) (RN (RN (RL (1,[(2,0,3),(3,3,4),(1,6,2)])) (RL (0,[(2,0,1),(0,3,4)]))) (RL (4,[(2,1,3),(3,4,2)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(3,1,4),(0,3,4),(1,0,3)]))) (RN (RL (1,[(3,3,4),(3,2,3)])) (RL (1,[(0,3,4),(2,0,5),(1,2,6),(1,4,7)])))) (RN (RN (RL (1,[(0,3,4),(1,0,2),(3,5,6)])) (RL (1,[(0,3,4),(1,3,4),(3,5,6),(2,0,2)]))) (RL (0,[(1,1,3),(2,0,3)])))) (RN (RN (RN (RL (24,[])) (RL (0,[(1,1,4),(2,5,3)]))) (RL (0,[(3,3,4)]))) (RN (RN (RL (0,[(1,0,3),(3,1,2)])) (RL (3,[(0,1,4),(3,5,0),(2,4,6)]))) (RL (1,[(2,3,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (0,[(1,1,3),(1,0,4)]))) (RN (RL (1,[(1,3,4)])) (RL (0,[(3,0,4),(3,1,3),(1,5,6)])))) (RN (RN (RL (0,[(2,3,4),(1,5,1)])) (RL (1,[(0,3,4),(3,5,0)]))) (RL (1,[(3,3,4),(2,0,3),(1,6,2)])))) (RN (RN (RN (RL (0,[(1,1,3),(1,0,5)])) (RL (0,[(3,1,4),(3,5,3)]))) (RL (7,[(0,1,3)]))) (RN (RN (RL (0,[(3,1,4),(0,3,4)])) (RL (0,[(3,0,4),(1,5,3),(3,1,2)]))) (RL (1,[(1,0,4),(0,3,4),(2,5,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,1,4),(2,3,4)]))) (RN (RL (0,[(1,0,3),(3,3,4)])) (RL (2,[(0,1,4),(1,5,2)])))) (RN (RN (RL (2,[(1,2,4)])) (RL (0,[(3,1,4),(1,5,3),(0,3,4)]))) (RL (0,[(2,3,4),(3,5,2),(1,1,6)])))) (RN (RN (RN (RL (5,[(1,2,3)])) (RL (1,[(1,2,4)]))) (RL (0,[(3,3,4),(2,3,4)]))) (RN (RN (RL (0,[(3,1,3),(1,5,0),(0,2,6),(1,1,7)])) (RL (1,[(0,3,4),(2,0,3),(1,6,2),(2,4,7),(1,3,8)]))) (RL (0,[(1,0,3),(2,5,1),(3,3,4)]))))) (RN (RN (RN (RN (RL (3,[(3,1,4),(2,0,1)])) (RL (0,[(3,1,4),(0,3,4),(1,0,3),(3,6,7)]))) (RN (RL (4,[(1,1,3)])) (RL (0,[(3,1,2),(3,0,4)])))) (RN (RN (RL (2,[(1,3,4),(2,1,2)])) (RL (1,[(0,3,4),(1,3,4),(3,5,6)]))) (RL (9,[(2,1,2)])))) (RN (RN (RN (RL (2,[(0,1,4)])) (RL (0,[(3,1,4),(0,3,4),(1,1,3)]))) (RL (7,[(0,1,2)]))) (RN (RN (RL (0,[(1,0,3),(0,2,5)])) (RL (0,[(3,0,4),(0,3,4)]))) (RL (0,[(3,1,4),(2,0,3),(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(3,1,4)])) (RL (0,[(3,1,2),(1,0,4),(2,6,3)]))) (RN (RL (0,[(3,1,2),(1,0,3),(3,3,4)])) (RL (0,[(0,3,4),(1,5,1),(1,0,5)])))) (RN (RN (RL (0,[(0,3,4),(2,0,3),(3,1,2)])) (RL (0,[(1,0,1),(0,3,4)]))) (RL (0,[(1,1,3),(1,0,3),(2,6,1)])))) (RN (RN (RN (RL (2,[(2,1,2),(3,3,4)])) (RL (0,[(1,1,4)]))) (RL (0,[(1,0,3),(3,3,4),(1,6,1)]))) (RN (RN (RL (0,[(3,1,3),(3,5,4)])) (RL (0,[(0,3,4),(1,0,3),(3,1,2)]))) (RL (0,[(2,0,3),(3,1,3)]))))) (RN (RN (RN (RN (RL (2,[(0,3,4),(3,3,4)])) (RL (0,[(1,0,4),(2,5,1),(3,3,6)]))) (RL (1,[(1,3,4),(3,2,3)]))) (RN (RN (RL (0,[(0,3,4),(1,0,1),(3,5,6)])) (RL (1,[(0,3,4),(2,0,5),(1,2,6),(2,4,7),(1,3,8)]))) (RL (0,[(1,0,3),(2,5,1),(0,2,6),(1,1,7)])))) (RN (RN (RN (RL (1,[(1,2,4),(0,3,4),(2,5,6)])) (RL (0,[(2,0,3),(3,3,4),(2,6,1)]))) (RL (0,[(2,3,4),(3,1,2)]))) (RN (RN (RL (1,[(1,0,2),(3,3,4)])) (RL (1,[(3,0,4),(1,5,3),(0,3,4)]))) (RL (0,[(1,0,3),(3,1,4)]))))))))))
def stop_t : Tabs := (415,78,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (49,57)) (RL (53,57))) (RL (42,40))) (RN (RL (44,36)) (RL (10,27)))) (RN (RN (RN (RL (1,0)) (RL (41,35))) (RL (24,8))) (RN (RL (16,4)) (RL (50,51))))) (RN (RN (RN (RN (RL (44,40)) (RL (14,6))) (RL (48,32))) (RN (RL (22,23)) (RL (25,27)))) (RN (RN (RN (RL (1,3)) (RL (1,32))) (RL (18,6))) (RN (RL (33,32)) (RL (17,3)))))) (RN (RN (RN (RN (RN (RL (25,57)) (RL (16,7))) (RL (15,27))) (RN (RL (26,27)) (RL (22,6)))) (RN (RN (RN (RL (16,0)) (RL (22,2))) (RL (14,13))) (RN (RL (16,2)) (RL (28,13))))) (RN (RN (RN (RN (RL (17,19)) (RL (33,37))) (RL (33,35))) (RN (RL (49,19)) (RL (11,8)))) (RN (RN (RL (56,57)) (RL (14,12))) (RN (RL (1,2)) (RL (15,19))))))) (RN (RN (RN (RN (RN (RN (RL (10,2)) (RL (30,27))) (RL (9,8))) (RN (RL (45,13)) (RL (53,51)))) (RN (RN (RN (RL (18,19)) (RL (29,61))) (RL (60,61))) (RN (RL (10,12)) (RL (43,59))))) (RN (RN (RN (RN (RL (44,12)) (RL (41,40))) (RL (21,5))) (RN (RL (45,37)) (RL (16,6)))) (RN (RN (RN (RL (11,13)) (RL (26,6))) (RL (49,51))) (RN (RL (15,13)) (RL (48,35)))))) (RN (RN (RN (RN (RN (RL (1,5)) (RL (11,3))) (RL (18,3))) (RN (RL (33,3)) (RL (48,36)))) (RN (RN (RN (RL (11,27)) (RL (18,0))) (RL (20,5))) (RN (RL (10,40)) (RL (52,37))))) (RN (RN (RN (RN (RL (10,8)) (RL (50,34))) (RL (41,57))) (RN (RL (21,23)) (RL (53,61)))) (RN (RN (RL (18,2)) (RL (33,34))) (RN (RL (49,32)) (RL (53,23)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w184,w3,w1,w46,w2],[9,13,12,38,10,19,7,83,85]),([w229,w1,w46,w2,w13],[9,2,10,13,7,86,11,82])]
noncomputable def stop_D4:=(BL stop_G4x0)
theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w7,w1,w77,w0,w94,w5],[2,1,3,6,14,79,10,8,16,430]),([w7,w1,w24,w0,w94,w5],[2,1,3,6,14,79,10,8,16,438]),([w3,w1,w144,w4,w2,w298],[10,4,28,24,5,9,19,12,89,35,97,80]),([w3,w1,w46,w2,w13,w166],[9,19,13,7,195,86,63,12,38,97,197,88]),([w3,w1,w279,w46,w2,w13],[9,19,13,7,83,85,35,63,38,11,106,80,86,0]),([w182,w3,w1,w46,w2],[195,10,7,38,101,13,9,2,19,97,121,221,193]),([w3,w1,w4,w46,w2,w166],[9,4,19,24,13,12,122,21,197,65,86,88,84]),([w3,w1,w4,w118,w2,w297],[9,4,19,24,13,1,12,21,65,35,97,467,80,81,84]),([w25,w40,w0,w2,w6,w5],[2,7,5,9,6,3,1,17,79]),([w40,w1,w0,w2,w6,w71],[9,2,5,19,1,16,7,17,8,23,86,79,80])]
noncomputable def stop_G5x1:=[([w185,w3,w1,w4,w118,w2],[9,13,4,21,24,17,12,1,19,35,97,85,80,81]),([w3,w109,w0,w2,w66],[85,19,1,80,9,41,13,2,89,11,79]),([w123,w3,w1,w46,w2,w13],[9,13,10,7,19,83,38,85,35,78,122,86]),([w75,w20,w4,w0,w2,w5],[31,8,18,4,2,12,5,1,3,19,79]),([w75,w143,w4,w0,w2,w5],[18,4,2,12,5,3,1,79,31,19]),([w40,w1,w65,w2,w6,w5],[19,2,3,5,6,79,16,14,23,7,89,86]),([w123,w3,w1,w4,w46,w2],[9,4,24,21,13,19,12,122,35,85,83,101,86]),([w168,w3,w1,w46,w2,w13],[9,13,19,7,193,101,35,121,38,11,106,84,97,223,0])]
noncomputable def stop_D5:=(BN (BL stop_G5x0) (BL stop_G5x1))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1))
noncomputable def stop_G6x0:=[([w85,w3,w0,w2,w6,w5],[80,79,2,27,83,4,9,12,85,15,19,91,88]),([w28,w3,w1,w0,w2,w6,w71],[9,2,1,4,10,80,7,17,83,23,86,79,85,0]),([w101,w7,w1,w4,w0,w2,w5],[6,5,2,1,3,8,9,79,10,16,31,14,28]),([w84,w26,w1,w24,w0,w2,w5],[6,2,1,12,19,3,14,79,15,10,11,8,86,273,272]),([w25,w3,w65,w2,w6,w5],[80,79,16,13,15,9,12,1,81,4,23,83,88,99]),([w47,w50,w3,w0,w2,w6,w5],[2,3,7,15,89,4,1,5,79,83,80,81])]
noncomputable def stop_G6x1:=[([w8,w22,w20,w4,w0,w2,w5],[21,4,18,1,3,2,13,5,7,8,31,43,25,11,79]),([w25,w3,w0,w2,w66],[101,302,38,9,15,4,79,13,2,1,12,92,86]),([w19,w7,w20,w4,w0,w2,w5],[4,18,1,3,2,5,7,8,79,31,43,10,25,11,80]),([w12,w7,w1,w0,w95,w5],[79,2,6,47,5,3,7,1,4,10,9,17,19,33,12,34,29,112,407,82,80]),([w14,w48,w1,w4,w0,w2],[85,79,3,17,7,32,22,18,420,13,20,4,14]),([w10,w87,w1,w0,w2,w5],[79,2,6,10,12,17,3,47,9,25,33,358,40,83,29,80,137,82]),([w87,w3,w1,w113,w0,w2,w5],[17,9,25,6,12,2,79,47,1,149,81,43,85,137]),([w22,w1,w4,w0,w2,w60,w5],[10,8,2,5,3,1,79,12,80,43,28,81]),([w28,w40,w1,w0,w2,w94,w5],[7,1,2,3,14,6,82,23]),([w219,w1,w4,w0,w2,w5],[80,89,1,2,4,5,43,81,48,79]),([w40,w1,w0,w2,w6,w35,w5],[9,2,3,1,6,7,5,80,17,86,16,14,23,0])]
noncomputable def stop_G6x2:=[([w28,w3,w1,w65,w6,w5],[80,9,79,16,2,262,12,19,14,23,7,99,81,90,88]),([w3,w39,w113,w0,w2,w5],[80,9,1,79,2,27,4,5,19,12,81,14,87,149]),([w12,w106,w38,w3,w1,w2],[85,99,6,11,5,9,7,89,3,14,28,8,97,88]),([w25,w3,w29,w0,w2,w5],[80,25,79,2,83,4,5,9,12,85,19,88]),([w3,w1,w24,w65,w2,w5],[80,9,79,2,12,19,86,122,81,227,14,97,99])]
noncomputable def stop_G6x3:=[([w198,w3,w1,w0,w2,w5],[80,25,9,79,2,85,12,97,14,19,20,123,93,87]),([w3,w1,w113,w0,w2,w5],[80,9,1,25,2,79,19,12,81,149,14,97,85,123]),([w220,w3,w1,w0,w2,w5],[89,79,2,26,1,3,6,39,80,25,153,81]),([w8,w3,w24,w0,w2,w6,w5],[2,4,3,22,5,15,7,83,1,80,10,79,81]),([w38,w3,w1,w24,w2,w5],[89,10,1,3,6,12,29,14,79,323,81,85,83]),([w7,w1,w4,w0,w2,w120,w5],[2,5,3,31,6,1,24,17,79,10,8,20,16,9]),([w85,w3,w29,w0,w2,w5],[80,79,2,41,83,4,5,9,11,85,19,88]),([w3,w24,w39,w0,w2,w5],[80,9,79,2,1,16,4,5,19,14,12,81,87,145]),([w3,w1,w24,w250,w2,w5],[80,9,1,79,12,19,81,122,205,14,83,97,99])]
noncomputable def stop_G6x4:=[([w23,w48,w1,w0,w2,w5],[85,79,1,32,19,18,7,9,8,22,6,59,4,5,13,20,82,410]),([w12,w129,w3,w39,w0,w2],[81,17,79,6,3,1,305,10,83,5,14,85,88]),([w28,w25,w3,w0,w2,w6,w5],[2,7,15,1,83,81,79,80,23,88,90,0]),([w75,w1,w4,w0,w2,w5],[79,2,3,12,8,9,22,18,5,32,4,7,33,1,408,80,26,112,0]),([w3,w1,w24,w0,w2,w94,w5],[15,1,2,14,106,10,81,79,8,90,86,251,0]),([w14,w87,w3,w1,w0,w2],[85,79,6,17,7,3,8,25,445,20,14,86]),([w12,w14,w38,w3,w1,w2],[85,89,1,3,10,6,7,90,5,14,17,20,8]),([w12,w14,w3,w39,w0,w2],[85,79,6,17,3,10,309,5,14,1,81,83,88])]
noncomputable def stop_G6x5:=[([w84,w7,w1,w77,w0,w2,w5],[6,2,1,3,10,16,11,442,79,8,14,117,429,0]),([w84,w7,w1,w24,w0,w2,w5],[6,17,10,11,1,3,16,2,86,79,8,14,117,437,0]),([w17,w3,w0,w2,w13,w66],[85,15,1,79,9,80,23,13,35,45,89,86,130,81,0]),([w10,w7,w20,w4,w0,w2,w5],[8,31,4,2,6,1,3,79,11,19,5,18]),([w48,w1,w143,w4,w0,w2,w5],[2,18,32,4,17,3,10,13,5,79,19,8,14,62,20,1]),([w105,w7,w40,w1,w0,w2,w5],[7,1,2,3,14,6,82,23]),([w8,w28,w40,w1,w0,w2,w5],[14,2,6,7,1,3,82,22,18,23]),([w23,w106,w38,w3,w1,w2],[85,99,11,6,9,5,7,89,3,38,28,8,97,91]),([w25,w3,w0,w2,w6,w71],[80,79,16,85,15,9,12,13,4,99,88,91])]
noncomputable def stop_G6x6:=[([w169,w3,w1,w24,w0,w2,w5],[1,2,15,11,14,80,79,81,13,245,90,83]),([w48,w1,w20,w4,w0,w2,w5],[10,2,36,18,4,17,3,13,79,19,8,14,20,5,1]),([w28,w3,w1,w65,w2,w6,w5],[9,2,7,80,79,86,81,10,14,23,83,90,88,0]),([w73,w7,w29,w4,w0,w2,w5],[4,9,2,3,6,1,8,79,11,19,5,29,17])]
noncomputable def stop_G6x7:=[([w19,w26,w20,w4,w0,w2,w5],[18,4,2,8,3,15,5,1,10,7,31,79,43,11,12,80,0]),([w196,w7,w1,w4,w0,w2,w5],[17,6,4,8,3,1,24,79,31,9,2,19,28,11]),([w97,w7,w1,w4,w0,w2,w5],[17,6,4,8,3,1,24,79,31,9,2,19,28,11]),([w3,w77,w29,w0,w2,w5],[80,9,11,83,3,1,2,5,19,4,41,79,81,87]),([w3,w24,w29,w0,w2,w5],[80,9,11,83,3,1,2,5,19,4,41,79,81,87]),([w8,w14,w48,w1,w4,w0,w2],[2,4,22,18,13,3,7,5,32,79,20,14,1]),([w50,w3,w0,w2,w6,w35,w5],[2,3,7,15,83,4,5,1,102,89,80,79,81]),([w201,w127,w3,w1,w4,w2],[9,8,4,11,6,2,3,21,7,5,40,70,129,38,33,68,69,30,395,189]),([w55,w22,w1,w4,w0,w2,w5],[17,19,8,4,3,1,79,80,9,11,2,43,28]),([w102,w25,w3,w0,w2,w6],[80,17,15,79,3,9,1,288,89,85,91]),([w8,w25,w3,w0,w2,w6,w5],[2,4,3,22,7,15,83,5,1,79,85,80])]
noncomputable def stop_G6x8:=[([w73,w7,w4,w0,w2,w6,w5],[4,9,2,3,6,7,1,17,79,5,29,19,27,8]),([w197,w48,w1,w4,w0,w2,w5],[2,18,32,22,4,3,8,5,79,13,26,7,28,1,80]),([w17,w3,w70,w0,w2,w66],[85,15,1,79,81,9,182,13,86,92,88]),([w28,w7,w40,w1,w0,w2,w5],[7,1,2,3,14,6,82,23]),([w8,w75,w1,w4,w0,w2,w5],[8,5,2,6,10,22,32,4,18,79,26,7,28,1,3,0]),([w3,w1,w4,w46,w2],[106,10,2,12,101,13,9,121,97,19,7,86,0])]
noncomputable def stop_G6x9:=[([w7,w1,w244,w4,w0,w2,w5],[4,2,6,1,3,31,79,10,16,8,14,20,9]),([w7,w1,w110,w4,w0,w2,w5],[4,2,6,1,3,31,79,10,16,8,14,20,9]),([w19,w48,w1,w4,w0,w2,w5],[2,18,4,22,32,3,8,5,79,13,26,7,28,1,80]),([w28,w3,w1,w0,w6,w71],[80,9,79,16,2,11,12,266,19,14,23,7,99,81,83]),([w17,w3,w4,w0,w2,w66],[85,79,1,15,80,9,182,92,13,81,86]),([w3,w1,w109,w0,w2,w54],[80,85,41,1,9,19,79,92,11,84,93,0]),([w3,w1,w4,w118,w2],[173,2,11,469,10,12,13,4,1,9,21,19,7,468,97,178,0]),([w38,w3,w1,w252,w4,w2],[89,90,2,11,10,12,4,5,9,28,73,129]),([w3,w24,w0,w2,w34,w6,w5],[4,2,3,1,15,83,5,79,10,16,80,81]),([w3,w1,w144,w4,w2],[173,28,2,12,129,9,21,1,97,5,19,7,89,121,0]),([w3,w1,w46,w2,w13],[106,2,101,9,13,19,35,38,7,11,86,130,97,121,0])]
noncomputable def stop_G6x10:=[([w19,w75,w1,w4,w0,w2,w5],[5,2,6,22,8,4,12,18,79,26,28,1,3,80,0]),([w25,w3,w0,w2,w6,w54],[80,79,16,85,15,9,12,13,4,99,88,91]),([w22,w3,w20,w4,w0,w2,w5],[1,8,11,18,4,2,5,13,79,6,80]),([w7,w1,w77,w278,w0,w2,w5],[2,1,16,10,11,474,14,4,9,79,15,31,34,119]),([w7,w1,w24,w145,w0,w2,w5],[2,1,16,10,11,145,14,4,9,15,79,31,34,119]),([w8,w23,w48,w1,w0,w2,w5],[2,18,22,3,13,4,7,5,32,79,20,1,82]),([w28,w25,w3,w0,w6,w5],[80,79,16,2,76,15,86,9,7,23,17,89,88,99,81])]
noncomputable def stop_D6:=(BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BL stop_G6x7)) (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BL stop_G6x10))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)) (LL stop_B stop_W stop_I5 stop_C6x10))))
noncomputable def stop_G7x0:=[([w10,w7,w1,w64,w0,w2,w5],[79,2,83,1,66,9,11,8,4,5,3,29,392,33,27,37,82,80,81]),([w10,w3,w0,w2,w6,w35,w5],[80,79,6,17,5,4,27,26,1,10,12,3,2,19,108,83,336]),([w3,w1,w65,w2,w6,w35,w5],[80,9,79,2,16,138,19,81,14,23,7,1,4,71,90,88,185,0]),([w19,w3,w1,w0,w2,w13,w5],[80,79,2,25,5,6,399,8,4,18,7,9,13,22,28,1,3,81,112]),([w7,w1,w4,w0,w2,w60,w5],[85,1,7,3,82,8,2,10,36,462,461,79,0]),([w8,w3,w20,w4,w0,w2,w6,w5],[2,4,18,13,7,22,3,10,16,5,79,15,1,49,45,14,83,81,0]),([w22,w3,w1,w0,w2,w13,w5],[89,79,2,1,8,9,7,3,4,5,25,33,80,6,11,116,92]),([w3,w136,w107,w1,w0,w2,w5],[79,2,6,13,5,163,3,15,1,4,84,8,30,39,80,81,11,7]),([w50,w3,w1,w0,w2,w13,w5],[79,2,6,13,136,5,4,25,22,18,84,8,39,80,85,54,14,11,3])]
noncomputable def stop_G7x1:=[([w14,w7,w1,w4,w0,w2,w34],[85,79,3,10,36,13,8,15,17,4,6,415,20,5,14,11,0]),([w87,w3,w1,w0,w2,w5],[82,8,17,6,431,443,25,4,2,84,30,29,12,3,85,116,83,0]),([w3,w1,w155,w0,w2,w6,w5],[89,80,3,1,2,79,9,7,21,8,23,4,83,86,91,0]),([w3,w1,w4,w0,w2,w66],[106,10,2,12,11,101,130,9,23,92,1,82,93,86,0]),([w47,w3,w1,w0,w2,w121,w5],[80,17,79,6,16,5,163,14,4,13,10,2,8,20,1,11,89,184,81])]
noncomputable def stop_G7x2:=[([w3,w1,w29,w276,w0,w2,w5],[80,9,11,83,3,19,4,5,2,1,14,23,7,41,79,87,81,0]),([w23,w7,w1,w0,w2,w34,w5],[85,79,10,36,6,8,13,15,5,4,1,9,34,20,59,11,419,82,0]),([w3,w1,w0,w2,w296,w96],[79,2,92,15,8,7,1,9,285,6,23,87,93]),([w3,w1,w29,w0,w2,w13,w5],[80,83,3,25,9,2,19,1,4,5,7,35,23,79,84,480,81,0]),([w3,w1,w20,w0,w2,w13,w5],[80,79,2,25,5,6,1,4,13,254,18,31,8,14,20,3,81,83,84]),([w19,w8,w12,w3,w1,w0,w2,w5],[2,6,22,5,4,8,18,11,7,79,13,26,10,32,28,1,3,83,81,102]),([w25,w3,w0,w2,w6,w5],[96,9,2,15,286,7,16,13,79,6,5,8,3,80,83,1,0])]
noncomputable def stop_G7x3:=[([w73,w7,w1,w4,w0,w2,w5],[79,2,10,3,11,1,8,9,4,6,328,29,33,37,82,119,27,80,0]),([w86,w7,w1,w4,w0,w2,w5],[79,2,83,3,19,16,9,8,417,29,33,4,5,17,10,60,82,80]),([w8,w14,w26,w1,w4,w0,w2],[85,79,3,2,15,21,22,32,7,18,208,13,20,4,11,14,0]),([w28,w40,w1,w0,w2,w5],[86,2,157,10,131,7,11,14,82,6,1,3,9,40,0]),([w47,w17,w3,w0,w2,w6,w5],[80,89,3,1,2,4,15,5,96,7,86,9,12,16,83,81,0]),([w12,w14,w3,w1,w0,w2,w34],[79,2,6,5,7,3,8,1,4,15,12,229,40,85,166,14,20,36,11,162,104,102]),([w19,w8,w3,w20,w4,w0,w2,w5],[4,18,2,5,6,22,11,8,7,79,10,32,25,1,3,0])]
noncomputable def stop_G7x4:=[([w8,w25,w3,w1,w0,w2,w5],[79,2,6,16,5,13,4,22,8,310,18,3,85,39,52,15,1,88,82,102,0]),([w3,w1,w4,w266,w0,w2,w5],[80,83,11,9,2,79,8,361,26,28,4,5,84,87,93,95]),([w14,w3,w1,w4,w153,w0,w2],[85,79,3,21,24,12,56,8,6,455,4,88,91,95,113]),([w22,w1,w4,w0,w2,w34,w5],[79,2,83,3,8,1,9,10,12,4,5,15,7,33,60,26,34,11,6,243,80,0]),([w8,w12,w3,w1,w0,w2,w6,w5],[2,18,22,4,10,3,7,5,83,1,79,84,6,23,81,102,0]),([w3,w1,w4,w65,w2,w6,w5],[80,9,79,2,16,4,12,185,19,24,81,13,23,86,99,90,88])]
noncomputable def stop_G7x5:=[([w36,w7,w1,w29,w4,w0,w2,w5],[1,3,79,7,2,6,24,34,17,11,85,81,4,36,23,117]),([w8,w7,w1,w20,w4,w0,w2,w5],[5,2,6,1,13,4,10,16,18,15,11,22,79,21,8,14,20,25,3,83,0]),([w3,w1,w64,w0,w2,w6,w5],[80,83,3,9,2,1,16,79,7,4,5,34,23,35,84,87,476,0]),([w85,w7,w3,w1,w0,w2,w5],[85,79,11,6,1,8,13,5,3,175,4,10,9,27,20,87,82,0]),([w26,w1,w20,w4,w0,w2,w5],[79,2,1,5,6,15,10,12,9,31,32,4,29,43,48,34,18,83,11,8,255,80,0]),([w19,w26,w1,w4,w0,w2,w5],[79,2,5,6,12,9,8,22,15,32,10,4,29,112,34,18,33,31,11,26,7,389,80,0]),([w8,w14,w3,w1,w0,w2,w13],[79,2,6,13,5,22,4,25,8,18,222,3,7,85,52,15,20,1,11,96,177,102]),([w28,w40,w3,w1,w0,w2,w5],[86,2,6,1,11,7,3,26,82,157,131,0])]
noncomputable def stop_G7x6:=[([w3,w39,w4,w0,w2,w6,w5],[80,83,19,3,1,79,9,24,12,81,7,23,27,84,114]),([w10,w76,w4,w0,w2,w6,w5],[80,83,7,3,19,1,4,5,27,2,12,15,79,6,10,8,55,81]),([w7,w3,w1,w0,w2,w96,w5],[85,79,7,6,1,3,8,451,5,4,10,9,25,20,11,116]),([w8,w3,w1,w0,w2,w96,w5],[79,2,6,13,5,22,25,4,8,213,18,7,3,85,39,52,15,1,11,159,102]),([w3,w133,w1,w4,w0,w2,w6],[89,81,17,79,21,7,1,91,4,23,24,86,84,92]),([w12,w10,w26,w1,w0,w2,w5],[79,2,6,12,5,8,4,1,19,3,9,57,340,33,40,137,26,15,83,29,113,82,0]),([w14,w3,w1,w4,w154,w0,w2],[85,79,3,21,6,7,1,4,351,20,31,14,11,113]),([w26,w3,w1,w24,w0,w2,w5],[89,2,79,274,14,1,9,3,6,10,86,11,26,5,32,12,85,80,161,92,0])]
noncomputable def stop_G7x7:=[([w7,w1,w4,w0,w2,w95,w5],[79,2,112,3,7,1,4,5,10,33,9,15,59,60,29,26,34,11,406,0]),([w73,w3,w4,w0,w2,w6,w5],[80,79,2,27,8,4,10,3,7,1,12,6,365,5,23,17,100,81,0]),([w3,w1,w4,w116,w0,w2,w6],[80,9,79,2,16,4,3,360,24,19,7,23,83,1,17,85,81,134]),([w14,w7,w3,w1,w0,w2,w13],[85,79,7,6,1,3,8,446,4,5,20,17,10,25,11,0]),([w86,w3,w4,w0,w2,w6,w5],[80,79,2,16,8,4,6,5,1,10,12,3,7,19,17,83,81,242]),([w25,w7,w3,w1,w0,w2,w5],[85,79,16,6,1,8,13,5,3,440,4,10,9,20,82,0]),([w3,w1,w115,w0,w2,w6,w5],[80,83,3,1,9,79,313,24,2,21,7,23,12,86,84])]
noncomputable def stop_G7x8:=[([w102,w3,w1,w0,w2,w13],[90,17,8,15,317,9,79,7,1,4,92,87,84,88,91]),([w25,w3,w1,w0,w2,w54],[106,2,19,12,79,299,9,4,8,1,82,92,93,83,86,0]),([w84,w3,w1,w24,w0,w2,w5],[80,1,40,3,6,2,86,11,10,248,8,14,150,89,256,0]),([w48,w1,w4,w0,w2,w5],[82,8,2,422,423,9,36,13,4,84,22,6,5,18,7,79,80,0]),([w8,w23,w26,w1,w0,w2,w5],[85,79,1,42,10,49,13,8,22,18,9,34,6,32,4,5,11,20,82,209,0]),([w22,w1,w4,w42,w0,w2,w5],[80,11,2,43,6,1,4,21,9,79,3,363,8,115,28,5,29,81,0]),([w38,w3,w1,w4,w2,w6,w5],[89,79,10,1,3,24,12,46,4,29,5,83,81,58,84,133,147,97])]
noncomputable def stop_G7x9:=[([w3,w1,w4,w0,w2,w60,w6,w5],[15,2,5,3,1,6,7,79,12,17,80,36,24,23,81,85,109,0]),([w7,w3,w135,w1,w0,w2,w5],[85,79,7,11,6,1,8,3,155,5,4,42,9,20,87]),([w3,w1,w24,w0,w2,w34,w5],[79,2,6,1,14,5,3,15,12,10,4,235,26,260,36,8,11,83,109,86,80,102,0]),([w3,w1,w263,w0,w2,w6,w5],[89,80,1,3,2,79,9,24,21,7,13,23,83,86]),([w28,w3,w1,w0,w2,w6,w35,w5],[2,10,1,9,7,79,80,83,81,14,23,104,89,88,90,0]),([w3,w1,w4,w262,w0,w2,w5],[80,83,79,2,16,9,13,492,14,20,4,5,84,87,93,95]),([w12,w3,w39,w0,w2,w5],[82,8,2,6,167,306,27,5,114,7,84,9,14,4,19,1,79,0]),([w28,w231,w1,w0,w2,w5],[86,2,6,10,82,281,14,11,7,1,3,101,15,5,4,9,23,90])]
noncomputable def stop_G7x10:=[([w19,w8,w7,w1,w4,w0,w2,w5],[2,18,5,3,22,8,4,7,1,79,13,10,21,26,28,25,11,83,0]),([w14,w7,w3,w1,w64,w0,w2],[85,79,7,6,11,1,8,3,180,4,5,20,17,21,124]),([w12,w86,w3,w1,w0,w2,w5],[81,79,6,5,2,16,1,8,4,10,12,162,26,82,19,83]),([w12,w3,w1,w39,w0,w2,w5],[81,79,9,6,2,1,5,4,19,12,16,167,114,82,294,0]),([w22,w3,w1,w155,w0,w2,w5],[89,79,2,7,1,33,9,11,4,5,3,80,6,87,90]),([w10,w7,w1,w0,w2,w13,w5],[79,2,6,83,19,25,8,4,5,346,33,17,3,9,29,10,67,11,52,82,80,0]),([w55,w14,w3,w1,w4,w0,w2],[79,2,3,10,6,4,13,17,37,350,7,15,85,126,20,21,14,1,91,80,160]),([w36,w7,w1,w4,w0,w2,w6,w5],[1,3,34,5,2,6,7,79,24,16,17,81,4,36,23,85,0]),([w47,w8,w3,w1,w0,w2,w6,w5],[2,3,22,10,83,4,5,7,16,79,80,15,27,23,1,81,85,0]),([w12,w38,w3,w1,w2,w5],[82,17,8,324,11,2,89,10,12,4,7,133,1,5,14,84,0]),([w47,w76,w3,w1,w0,w2,w5],[89,2,79,5,13,4,6,1,3,153,39,80,14,11,104,55,32,9,92,114,81,0]),([w3,w1,w24,w145,w0,w2,w5],[80,11,79,2,1,253,86,10,13,219,14,120,81,90,83,92,0])]
noncomputable def stop_G7x11:=[([w10,w3,w0,w2,w6,w13,w5],[80,79,2,8,6,54,5,4,1,10,35,3,19,17,83,338,81]),([w14,w7,w1,w4,w42,w0,w2],[85,79,3,7,11,29,337,6,4,20,17,10,21,14,8,5,125]),([w3,w1,w110,w4,w0,w2,w5],[80,11,1,3,79,10,2,4,13,400,31,8,14,20,84,81,95,93,0]),([w3,w1,w4,w273,w0,w2,w5],[80,83,19,2,79,12,24,114,16,9,64,81,84,93,95]),([w3,w1,w0,w2,w13,w66],[106,2,9,101,130,10,4,23,1,35,92,84,86,82,93,0]),([w10,w26,w4,w0,w2,w6,w5],[79,83,2,3,7,19,1,341,4,5,29,12,8,15,80,10,27,58,33,98]),([w22,w3,w1,w0,w2,w35,w5],[89,79,2,1,7,4,5,3,26,9,25,46,80,6,8,11,90,0]),([w19,w3,w1,w0,w2,w35,w5],[80,79,136,25,4,5,22,10,83,14,8,23,7,1,11,90,88,81,102])]
noncomputable def stop_G7x12:=[([w19,w8,w22,w1,w4,w0,w2,w5],[5,2,6,22,10,8,4,11,18,15,79,7,21,26,28,25,1,3,83,80,0]),([w3,w230,w1,w4,w0,w2,w6],[89,81,17,79,21,7,1,91,4,23,24,86,85,92]),([w102,w25,w3,w1,w0,w2],[106,2,12,9,79,225,15,8,1,96,31,86,90,92,0]),([w12,w3,w1,w0,w2,w95,w5],[79,2,6,8,5,10,1,3,7,4,40,404,33,81,405,26,15,112,113,194,0]),([w17,w3,w1,w4,w116,w0,w2],[80,85,42,1,79,3,4,9,356,7,84,14,20,134,81])]
noncomputable def stop_G7x13:=[([w97,w3,w1,w4,w0,w2,w5],[80,79,11,4,17,3,10,1,8,366,24,13,81,28,87,83,95,93,0]),([w3,w1,w29,w64,w0,w2,w5],[80,83,41,9,2,3,1,4,5,34,7,79,23,11,84,87,478,0]),([w12,w14,w26,w3,w1,w0,w2],[85,89,1,3,7,90,5,17,8,14,6,10,32,104,158,92,101,0]),([w105,w3,w1,w0,w2,w5],[86,2,82,154,26,11,7,174,9,5,4,15,1,3,83])]
noncomputable def stop_G7x14:=[([w3,w237,w1,w4,w0,w2,w5],[80,11,79,2,15,4,6,3,8,347,13,14,20,1,132,85]),([w3,w1,w4,w275,w0,w2,w5],[80,83,19,41,2,79,24,4,5,11,9,7,23,81,84,87,93,95]),([w17,w3,w1,w4,w0,w2,w60,w5],[15,5,1,6,2,3,30,79,10,12,85,7,20,80,109]),([w8,w12,w3,w1,w20,w0,w2,w5],[2,18,4,1,5,13,6,11,10,16,22,102,14,32,8,20,3,79,81,83]),([w19,w76,w1,w4,w0,w2,w5],[80,89,1,9,2,7,10,4,5,13,79,8,11,24,23,101,81,0]),([w50,w3,w1,w70,w0,w2,w5],[79,2,6,13,5,12,4,22,8,84,18,136,39,80,81,14,1,3]),([w10,w3,w29,w4,w0,w2,w5],[80,11,8,1,18,10,7,2,4,12,5,98,6,19,3,53,17,84,196,112,82,81]),([w10,w3,w20,w4,w0,w2,w5],[80,79,2,8,11,4,6,5,1,397,31,18,81,0]),([w22,w1,w4,w0,w2,w121,w5],[80,89,1,10,9,43,4,5,48,79,83,81,8,11,6,0])]
noncomputable def stop_G7x15:=[([w12,w10,w7,w3,w1,w0,w2,w5],[2,6,1,3,8,5,79,11,26,4,81,82,10,27,28,83]),([w10,w7,w29,w4,w0,w2,w5],[83,7,3,2,5,4,11,8,19,6,17,79,34,24,29,10,196,27,33,25,37,80,82]),([w8,w23,w7,w1,w0,w2,w5],[85,1,18,7,4,9,5,83,34,42,10,11,482,13,8,22,82,25,41]),([w8,w3,w1,w0,w2,w6,w13,w5],[2,6,22,4,10,7,3,79,5,18,1,84,23,16,83,80,102,0]),([w106,w38,w3,w1,w4,w2],[99,11,13,9,3,90,2,6,4,10,7,12,89,28,5,93,129,169,0]),([w25,w3,w4,w0,w2,w6,w5],[80,85,79,16,7,15,9,3,12,13,84,99,91,88]),([w50,w3,w107,w1,w0,w2,w5],[139,6,4,8,5,2,3,22,15,30,84,18,80,81,39,79,27,11])]
noncomputable def stop_G7x16:=[([w12,w7,w1,w27,w0,w2,w5],[3,17,31,6,1,9,4,11,5,10,82,43,7,2,113,383,57,48,37,15,8,29,118,117]),([w10,w22,w3,w4,w0,w2,w6,w5],[4,6,1,3,2,27,79,8,5,81,83]),([w55,w17,w3,w1,w4,w0,w2,w5],[2,15,4,6,1,3,79,16,80,17,85,7,14,20,110]),([w8,w22,w3,w1,w4,w0,w2,w5],[8,5,2,6,1,3,7,79,4,22,18,11,10,26,28,83,110,0]),([w50,w3,w4,w0,w2,w6,w5],[5,2,6,22,27,8,7,15,3,4,39,84,79,18,292,80,83,54,14,81,0]),([w213,w7,w1,w4,w0,w2,w5],[118,1,3,7,82,2,9,142,388,127,5,4,18,15,11]),([w98,w12,w3,w1,w0,w2,w5],[10,7,17,6,5,82,2,11,13,375,376,102,3,18,118,14,1,184]),([w14,w67,w7,w3,w1,w0,w2],[85,1,7,4,3,6,8,17,11,83,5,425,79,20,14,10,44,126]),([w12,w14,w7,w3,w1,w0,w2],[85,1,7,3,6,8,4,17,83,158,5,11,79,14,20,10,36,102]),([w17,w3,w1,w4,w0,w2,w54],[80,85,15,1,79,12,4,9,7,92,14,16,88,99,97,91,0])]
noncomputable def stop_G7x17:=[([w19,w7,w3,w1,w4,w0,w2,w5],[5,2,6,1,8,3,7,4,79,22,18,11,9,13,10,26,28,81]),([w127,w3,w1,w4,w2,w5],[79,2,11,189,13,9,4,84,5,40,34,8,6,14,7,0]),([w8,w12,w10,w3,w1,w0,w2,w5],[2,18,22,5,8,4,6,11,79,82,81,26,27,28,1,3,83]),([w55,w3,w1,w110,w4,w0,w2,w5],[10,2,4,3,11,1,6,13,79,17,15,80,8,14,20,81,110,0]),([w17,w3,w1,w151,w70,w0,w2],[80,85,15,1,79,9,4,325,24,84,14,86,88,92,81,91,0])]
noncomputable def stop_G7x18:=[([w19,w22,w1,w4,w0,w2,w5],[80,11,4,6,1,10,2,8,9,7,5,79,34,19,41,81,31,77,26,28,127]),([w8,w10,w3,w20,w4,w0,w2,w5],[2,4,6,5,1,18,11,79,8,22,15,13,3,80,0]),([w55,w7,w1,w4,w0,w2,w5],[85,1,6,7,3,82,9,10,16,8,13,17,2,34,41,19,20,160,79,0]),([w97,w55,w3,w1,w4,w0,w2,w5],[17,3,10,6,2,8,79,11,24,80,13,28,1,110,81,0]),([w7,w3,w1,w20,w4,w0,w2,w5],[1,5,2,6,13,79,3,4,16,18,10,83,8,14,20,81,0]),([w8,w3,w1,w29,w4,w0,w2,w5],[2,4,6,22,24,3,79,10,11,84,81,21,7,23,1,83,80,110]),([w200,w38,w3,w1,w4,w2,w5],[89,99,97,40,10,5,13,6,4,7,20,100,90,147,81,80]),([w17,w3,w1,w0,w2,w54,w13],[85,79,15,1,80,9,319,7,84,14,4,86,88,81,91,0]),([w101,w3,w1,w4,w0,w2,w60,w5],[15,5,1,6,2,3,30,79,10,12,13,36,81,8,28,80,109]),([w40,w1,w45,w0,w2,w5],[86,10,2,6,1,131,3,82,24,14,101,90,8,50])]
noncomputable def stop_G7x19:=[([w10,w67,w7,w1,w0,w2,w5],[83,3,2,9,5,4,11,8,19,6,17,391,79,29,57,33,119,44,26,27,37,124,82]),([w12,w22,w3,w1,w0,w2,w5],[89,1,3,7,2,4,33,5,6,12,37,9,115,29,26,81,79,88]),([w17,w3,w0,w2,w6,w35,w5],[89,80,3,1,2,15,4,5,79,108,9,16,83,81,0]),([w12,w50,w3,w1,w0,w2,w5],[139,6,4,13,5,2,3,22,15,84,8,18,132,39,11,79,81,14,27,37,88]),([w8,w14,w7,w3,w1,w4,w0,w2],[2,4,18,13,1,3,7,5,6,8,79,22,20,14,11,126]),([w85,w3,w1,w0,w2,w5],[79,2,11,175,19,8,4,6,88,3,1,9,15,27,20,81,87,93,0]),([w36,w22,w1,w4,w0,w2,w5],[80,12,1,8,6,2,3,11,34,42,115,21,43,79,31,4,9,28,491,0]),([w8,w22,w1,w4,w0,w2,w5],[83,3,1,8,9,10,5,4,11,22,18,2,252,79,15,47,33,31,25,37,80,82,0]),([w47,w22,w3,w1,w0,w2,w5],[89,1,3,2,4,7,33,5,6,11,9,12,115,80,26,79,85])]
noncomputable def stop_G7x20:=[([w3,w1,w4,w0,w2,w60,w120,w5],[15,2,5,3,1,6,13,79,24,17,80,36,8,20,12,81,109]),([w195,w3,w1,w29,w0,w2,w5],[80,83,11,3,19,4,5,9,2,1,79,23,7,41,81,85,0]),([w206,w3,w1,w0,w2,w5],[79,2,12,9,3,311,8,6,1,4,19,88,7,20,87,81]),([w23,w38,w3,w1,w2,w5],[79,2,11,321,9,13,5,1,3,99,10,7,89,133,82,0]),([w14,w38,w3,w1,w4,w2],[90,322,2,21,12,4,9,8,1,89,7,20,97,0]),([w12,w3,w1,w29,w0,w2,w5],[81,83,3,11,1,4,5,2,19,7,9,6,79,23,41,87,84,479,0]),([w12,w3,w1,w20,w0,w2,w5],[81,17,15,11,6,4,5,12,13,1,18,102,10,3,14,8,20,244,79,83])]
noncomputable def stop_G7x21:=[([w19,w22,w3,w1,w4,w0,w2,w5],[5,22,6,8,11,2,4,7,18,1,79,26,28,80,81,0]),([w19,w7,w1,w4,w0,w2,w5],[5,2,6,7,47,1,3,9,19,11,4,79,401,29,33,127,18,112,31,22,25,37,80,0]),([w199,w3,w39,w0,w2,w5],[79,27,2,9,3,301,8,6,5,39,1,4,80,19,7,81,82,114]),([w23,w3,w39,w0,w2,w5],[79,27,2,9,3,8,307,5,6,1,4,19,80,91,81,82,114]),([w10,w7,w3,w4,w0,w2,w6,w5],[4,2,6,3,1,7,8,79,5,27,83,10,81]),([w105,w7,w3,w1,w0,w2,w5],[83,1,3,2,14,9,5,4,7,11,6,82,154,174,15,26,0]),([w8,w28,w3,w1,w0,w2,w5],[7,2,6,1,5,82,14,11,210,204,102,3,22,18,10,83,0]),([w25,w3,w0,w2,w6,w35,w5],[80,9,79,2,16,279,7,15,96,1,17,81,90,85,0]),([w3,w1,w4,w0,w2,w6,w71],[80,9,79,2,16,4,1,19,24,81,12,17,7,23,92,91,85,97,99,88])]
noncomputable def stop_G7x22:=[([w47,w10,w3,w0,w2,w6,w5],[80,18,17,1,7,10,27,4,5,8,12,79,6,19,3,83,53,61,2,55,335,114]),([w3,w1,w4,w277,w0,w2],[79,2,12,9,88,11,20,3,178,10,4,23,1,95,470,84,0]),([w3,w24,w0,w2,w6,w5],[283,9,7,6,3,80,5,16,26,2,86,10,1,83,12,14,81,17,145,0]),([w12,w10,w3,w0,w2,w6,w5],[81,17,18,1,7,4,8,10,5,27,12,6,3,19,79,83,53,82,326,84]),([w211,w3,w1,w4,w0,w2,w5],[80,79,16,2,15,5,1,6,3,13,490,30,20,489,85]),([w19,w8,w3,w1,w0,w2,w13,w5],[2,6,22,5,4,8,18,7,25,79,13,28,1,11,3,83,80]),([w14,w3,w39,w4,w0,w2],[79,2,9,3,40,8,308,6,4,1,10,5,80,29,14,93,85,100,0]),([w222,w3,w1,w0,w2,w5],[79,2,4,25,8,6,267,9,3,42,7,1,101,20,87,90]),([w40,w1,w4,w0,w2,w5],[86,131,82,7,6,3,2,1,8,101,90,28])]
noncomputable def stop_G7x23:=[([w10,w7,w3,w29,w4,w0,w2,w5],[4,2,6,3,1,8,79,5,11,83,7,10,81]),([w7,w1,w89,w4,w0,w2,w5],[79,2,3,10,16,1,7,6,34,48,465,117,37,82,29,80,0]),([w7,w1,w20,w4,w0,w2,w5],[83,3,1,31,5,4,9,15,16,2,10,18,41,43,79,48,34,29,8,25,37,473,80,0]),([w8,w26,w1,w20,w4,w0,w2,w5],[5,2,6,13,4,10,49,15,1,18,79,22,21,11,8,14,20,3,0]),([w8,w3,w1,w20,w0,w2,w13,w5],[2,6,1,4,15,25,5,18,13,10,45,22,79,8,14,20,11,3,83,80]),([w14,w3,w1,w115,w0,w2],[79,2,9,3,40,315,21,6,8,1,7,80,29,14,88,91,85,95,83,86]),([w17,w3,w1,w4,w151,w0,w2],[80,85,15,1,79,12,4,9,7,92,14,16,88,99,97,91,0]),([w8,w10,w3,w4,w0,w2,w6,w5],[2,4,6,22,3,7,8,5,79,27,83,1,80,81]),([w7,w1,w29,w4,w42,w0,w2,w5],[1,6,4,2,16,24,3,9,79,17,10,21,8,7,23,5,29,81,117,0])]
noncomputable def stop_G7x24:=[([w67,w7,w1,w27,w0,w2,w5],[3,17,118,2,4,7,5,11,9,43,6,82,10,48,124,387,15,57,8,29,37,117]),([w19,w10,w7,w1,w4,w0,w2,w5],[5,2,6,1,3,8,4,79,19,22,18,11,7,26,27,28,84,0]),([w10,w67,w7,w3,w1,w0,w2,w5],[2,6,1,5,3,8,79,11,81,82,26,4,10,27,28,83]),([w14,w3,w1,w4,w0,w2,w60],[79,2,3,10,1,6,30,7,40,166,458,15,80,21,36,88,91,85]),([w8,w12,w14,w3,w1,w0,w2],[2,22,5,6,8,4,15,11,13,3,102,18,224,85,79,37,7,126,14,20,32,1,104,194]),([w10,w7,w4,w0,w2,w6,w5],[83,24,3,1,5,4,2,27,8,6,19,34,79,29,390,67,62,33,80,82]),([w14,w3,w1,w64,w0,w2],[79,2,37,180,4,21,29,6,3,8,7,1,80,88,91,85,113]),([w129,w3,w39,w4,w0,w2],[79,2,9,3,40,304,4,6,8,1,10,5,7,80,29,14,144,85,0]),([w3,w1,w254,w4,w0,w2],[79,2,12,9,21,278,4,11,101,20,23,5,1,92,89,93,0])]
noncomputable def stop_G7x25:=[([w19,w12,w3,w1,w0,w2,w5],[81,22,6,11,4,12,5,8,10,18,7,2,398,3,79,9,13,26,28,1,112,113]),([w8,w7,w1,w45,w0,w2,w5],[83,1,3,82,14,50,9,483,29,5,4,2,18,15,11,22,10,37,85]),([w12,w3,w1,w0,w2,w34,w6,w5],[2,3,5,1,6,7,10,79,83,4,23,16,84,81,0]),([w8,w3,w1,w0,w2,w6,w35,w5],[2,3,22,10,83,4,5,7,16,79,15,14,23,1,80,102,81,0]),([w3,w1,w4,w0,w2,w6,w54],[80,9,79,2,16,4,1,19,24,81,12,17,7,23,92,91,85,97,99,88]),([w3,w1,w109,w0,w2,w13,w5],[85,79,10,30,35,80,45,86,2,20,89,88,92,104,0]),([w3,w1,w24,w0,w2,w35,w5],[80,9,79,2,16,1,228,86,10,7,261,14,89,105,90,81,92,0]),([w55,w3,w1,w4,w0,w2,w6,w5],[2,15,4,3,17,6,24,79,16,80,7,23,1,84,85,110,0]),([w47,w3,w1,w0,w2,w34,w6,w5],[2,3,10,1,83,5,4,7,79,15,12,80,23,16,85,81,0]),([w19,w47,w3,w1,w0,w2,w5],[80,22,18,139,4,5,12,6,2,11,83,79,13,26,10,28,8,1,81]),([w3,w1,w0,w2,w6,w54,w13],[80,9,79,2,45,4,284,7,19,23,1,17,92,81,88,85,84,86,91,0]),([w28,w3,w1,w0,w6,w35,w5],[80,9,79,16,271,86,2,14,23,7,17,90,88,104,0])]
noncomputable def stop_G7x26:=[([w101,w3,w1,w4,w0,w2,w5],[80,79,16,2,15,5,1,3,8,10,12,81,13,14,28,84,123,97,95,93,0]),([w214,w22,w3,w1,w0,w2,w5],[89,7,3,1,11,9,4,2,5,8,6,12,290,115,26,79,81]),([w8,w10,w7,w1,w4,w0,w2,w5],[5,2,6,8,1,3,79,10,4,11,22,18,27,28,83,82,0]),([w215,w7,w1,w4,w0,w2,w5],[85,1,4,7,3,6,9,82,39,8,17,10,16,2,34,15,41,330,0]),([w3,w1,w4,w0,w2,w120,w5],[80,79,2,16,3,10,13,1,81,24,12,17,31,19,87,8,20,97,123,95,93,0])]
noncomputable def stop_G7x27:=[([w12,w10,w7,w1,w0,w2,w5],[83,3,2,9,5,4,8,11,19,6,17,345,79,29,33,119,26,10,27,37,82,113,80,0]),([w7,w1,w4,w42,w0,w2,w6,w5],[1,3,4,2,24,6,29,79,16,17,85,10,23,5,81,0]),([w3,w1,w0,w2,w6,w71,w35],[80,9,17,79,16,265,2,19,14,23,7,1,4,83,86,88,92,91,0]),([w19,w3,w20,w4,w0,w2,w5],[80,11,4,5,18,1,2,6,12,8,7,10,13,30,19,31,79,81,0]),([w10,w22,w4,w0,w2,w6,w5],[80,83,7,3,1,19,4,5,27,12,34,6,10,26,8,81,79]),([w36,w14,w7,w1,w4,w0,w2],[85,79,3,43,7,11,6,463,125,4,9,36,20,17,21]),([w8,w14,w7,w1,w4,w0,w2],[85,4,7,22,18,2,3,481,83,13,5,10,11,79,20,21,14,25]),([w28,w7,w3,w1,w0,w2,w5],[83,1,3,2,14,9,5,4,7,82,411,412,6,10,26,11,0]),([w3,w135,w1,w0,w2,w5],[79,2,11,8,155,42,7,9,37,1,39,3,83,95,93,85,87]),([w3,w20,w4,w0,w2,w6,w5],[80,10,7,2,16,13,4,1,3,12,5,30,6,19,84,31,53,81,79,83,91,0]),([w19,w8,w26,w1,w4,w0,w2,w5],[2,18,5,22,8,3,4,10,15,32,79,13,21,11,26,7,28,1,0])]
noncomputable def stop_G7x28:=[([w8,w23,w7,w3,w1,w0,w2,w5],[2,18,13,5,1,3,7,22,79,8,6,110,20,82]),([w25,w3,w0,w2,w6,w13,w5],[85,79,15,1,35,9,96,13,80,7,45,99,81,0]),([w7,w3,w1,w77,w0,w2,w5],[83,1,3,2,14,9,5,11,6,475,16,428,79,26,10,124,44,85,107,82,0]),([w7,w3,w1,w24,w0,w2,w5],[83,1,3,2,14,9,5,11,6,439,16,436,79,26,102,36,85,82,0]),([w8,w3,w1,w24,w0,w2,w5],[2,6,1,26,4,10,11,5,15,3,14,16,298,22,79,297,18,102,83,32,8,86,80,110,0]),([w8,w48,w1,w4,w0,w2,w5],[8,5,2,6,22,49,4,39,10,82,18,15,84,247,249,7,79,1,0]),([w98,w7,w1,w4,w0,w2,w5],[118,1,3,7,5,4,2,82,9,10,11,29,15,48,384,18,127,37]),([w67,w3,w1,w29,w0,w2,w5],[81,83,3,11,1,5,4,2,19,7,9,6,79,23,41,87,84,477,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))))) (BN (BN (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BL stop_G7x17) (BL stop_G7x18))) (BN (BL stop_G7x19) (BN (BL stop_G7x20) (BL stop_G7x21)))) (BN (BN (BN (BL stop_G7x22) (BL stop_G7x23)) (BN (BL stop_G7x24) (BL stop_G7x25))) (BN (BN (BL stop_G7x26) (BL stop_G7x27)) (BL stop_G7x28)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))) (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)) (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)) (LL stop_B stop_W stop_I6 stop_C7x28)))))
noncomputable def stop_G8x0:=[([w3,w1,w4,w153,w0,w2,w5],[82,84,457,24,456,21,9,2,12,56,8,116,6,79,95,0]),([w12,w26,w3,w1,w0,w2,w5],[82,275,276,8,2,4,9,7,84,116,12,1,5,14,10,11,32,6,108,92,79,0]),([w3,w1,w0,w2,w6,w35,w5],[96,10,2,138,9,6,16,79,4,3,7,5,17,108,14,23,1,83,80,103,0]),([w7,w1,w4,w0,w2,w34,w5],[82,84,7,418,416,9,10,36,4,2,79,8,5,11,0]),([w3,w1,w4,w0,w2,w54],[82,92,8,2,1,11,198,21,7,9,12,93,15,79,23,87,100,0]),([w98,w3,w1,w4,w0,w2,w5],[82,2,94,377,378,4,7,6,13,5,11,1,18,10,3,84,0]),([w10,w7,w1,w4,w0,w2,w5],[98,2,199,4,202,10,9,79,11,8,5,6,3,1,82,119,44,21,26,27,25,0]),([w8,w26,w1,w4,w0,w2,w5],[82,8,203,2,246,9,4,49,10,84,13,22,6,15,5,18,21,11,7,79,1,0]),([w25,w3,w1,w0,w2,w13,w5],[106,2,9,35,82,8,148,6,10,1,96,20,12,3,105,0])]
noncomputable def stop_G8x1:=[([w3,w1,w0,w2,w54,w13],[82,8,2,6,1,198,9,35,10,7,88,92,79,23,4,87,200,0]),([w17,w3,w1,w0,w2,w13,w5],[96,84,15,1,2,3,191,13,9,4,8,79,45,5,30,7,6,20,108,105,0]),([w3,w1,w253,w4,w0,w2,w5],[82,84,7,1,3,10,381,380,98,21,2,11,87]),([w8,w10,w3,w1,w4,w0,w2,w5],[79,2,6,5,11,8,4,22,343,344,18,94,84,82,27,1,3,98,0]),([w3,w1,w4,w158,w0,w2,w5],[86,82,2,8,56,21,84,181,15,3,27,20,88,87,95,100,93,90]),([w3,w1,w4,w154,w0,w2,w5],[82,84,7,1,348,21,349,9,16,2,111,6,79,95,0])]
noncomputable def stop_G8x2:=[([w7,w3,w1,w45,w0,w2,w5],[82,2,1,6,26,413,24,414,4,98,3,5,11,10,8,0]),([w8,w3,w1,w45,w0,w2,w5],[82,26,206,2,207,94,4,6,5,11,14,22,18,24,9,8,1,3,0]),([w28,w3,w1,w0,w2,w5],[104,2,10,1,141,7,6,26,3,9,82,5,11,4,23,86,0]),([w17,w3,w1,w4,w42,w0,w2,w5],[80,79,16,2,4,42,1,6,3,8,357,13,105,7,14,20,5,84,85,355,0]),([w10,w3,w4,w0,w2,w6,w5],[5,1,6,80,3,7,8,27,188,4,10,79,2,24,46,17,33,81,100,84,61,82,12,54,0]),([w23,w7,w3,w1,w0,w2,w5],[2,449,450,4,7,79,8,9,11,111,98,6,1,3,5,25,10,44,82,94,0]),([w17,w3,w136,w1,w4,w0,w2,w5],[79,2,6,4,1,84,13,5,15,12,8,3,263,39,7,14,94,81,80,101,90,0]),([w128,w10,w3,w1,w4,w0,w2,w5],[80,79,4,6,2,1,3,5,409,8,10,98,13,26,28,94,81,120,0]),([w19,w10,w3,w1,w4,w0,w2,w5],[80,79,5,6,11,4,22,396,8,18,10,15,7,55,26,28,81,1,98,0])]
noncomputable def stop_G8x3:=[([w8,w23,w3,w1,w0,w2,w5],[2,212,211,4,13,79,11,5,8,42,6,94,107,22,18,7,9,25,32,1,3,98,82,0]),([w76,w3,w1,w4,w0,w2,w6,w5],[89,79,2,16,7,3,9,1,4,5,46,80,6,24,13,83,98,103,91,81,101,90,0]),([w7,w3,w1,w0,w2,w13,w5],[82,84,7,444,441,9,4,25,1,3,8,2,10,5,45,11,79,0]),([w8,w3,w1,w0,w2,w13,w5],[82,8,2,177,214,25,4,13,6,5,22,7,79,18,45,84,15,10,1,11,3,107,0]),([w3,w1,w4,w42,w0,w2,w6,w5],[80,79,16,2,4,24,6,362,3,42,103,8,23,5,1,17,100,84,359,0]),([w61,w3,w1,w4,w0,w2,w6,w5],[89,80,10,1,3,7,79,24,2,23,75,86,83,84,96,87])]
noncomputable def stop_G8x4:=[([w12,w3,w1,w27,w0,w2,w5],[82,6,17,108,373,372,11,13,10,5,2,3,30,7,150,8,1,84,0]),([w12,w10,w3,w1,w0,w2,w5],[2,332,108,333,10,4,11,120,40,5,1,6,3,8,82,26,27,81,84,79,0]),([w36,w14,w3,w1,w4,w0,w2],[79,12,2,485,21,486,13,1,3,30,125,4,6,37,7,88,0]),([w8,w14,w3,w1,w4,w0,w2],[151,2,4,220,21,79,11,13,5,6,7,126,18,22,30,9,8,20,3,32,25,1,98,0]),([w7,w1,w27,w4,w0,w2,w5],[82,31,386,385,11,10,98,4,7,2,9,1,3,15,8,5,118,0]),([w10,w7,w3,w1,w4,w0,w2,w5],[79,2,6,5,1,11,8,3,4,202,199,82,84,27,94,83,120,0]),([w7,w3,w1,w64,w0,w2,w5],[82,84,7,176,179,9,4,11,1,3,8,2,21,5,16,79,87,0]),([w3,w1,w24,w0,w2,w5],[108,10,2,257,12,1,161,9,6,3,26,5,11,14,82,86,92,0])]
noncomputable def stop_G8x5:=[([w55,w3,w1,w4,w0,w2,w5],[82,8,2,471,11,472,10,13,3,17,6,7,107,79,16,15,21,1,84,0]),([w3,w1,w4,w0,w2,w34,w6,w5],[79,2,6,4,15,3,24,12,17,5,241,240,94,1,84,10,36,7,83,109,0]),([w14,w7,w3,w1,w4,w0,w2],[152,2,4,447,9,79,7,11,8,3,6,1,5,30,85,20,10,125,44,25,94,0]),([w12,w3,w1,w0,w2,w34,w5],[82,8,2,6,258,259,5,7,109,10,12,1,84,14,4,15,36,79,11,3,86,107,0]),([w126,w3,w1,w4,w0,w2,w6,w5],[81,89,3,79,7,24,1,10,83,80,30,23,103,96])]
noncomputable def stop_G8x6:=[([w128,w3,w1,w4,w0,w2,w5],[84,1,3,21,98,370,369,13,4,379,9,11,5,2,15,7,38,8,6,14,27,25,87,94,82]),([w19,w3,w1,w4,w0,w2,w5],[187,4,183,7,79,10,11,47,5,2,6,94,22,18,3,80,9,13,12,25,1,87,81,98,0]),([w22,w3,w1,w4,w0,w2,w5],[152,2,4,12,291,8,3,79,9,7,1,6,5,115,11,47,10,28,25,94,87,82,0]),([w3,w1,w4,w0,w2,w6,w121,w5],[80,79,4,17,6,16,5,15,300,24,7,13,23,81,1,94,83,90,101,0]),([w3,w1,w0,w2,w6,w13,w5],[96,10,2,201,9,6,79,45,7,4,3,103,5,17,84,23,1,83,80,0]),([w50,w3,w1,w4,w0,w2,w5],[151,2,4,12,190,8,5,6,79,30,132,22,18,42,11,84,20,25,1,3,0]),([w12,w14,w3,w1,w0,w2],[104,92,17,12,316,11,4,13,9,5,15,8,1,14,38,20,7,96,0]),([w17,w3,w1,w70,w0,w2,w5],[96,84,15,1,2,3,135,13,9,16,4,8,5,79,30,24,6,20,105,0]),([w26,w3,w1,w4,w0,w2,w6,w5],[89,79,2,7,3,9,12,1,4,5,29,46,10,16,91,49,24,58,83,84,103,188,98,81,116,101,90,0]),([w14,w3,w1,w4,w0,w2,w13],[90,96,2,21,9,186,8,92,7,1,4,82,88,87]),([w25,w3,w1,w4,w0,w2,w5],[106,2,10,12,82,3,148,8,9,105,1,20,6,95,93,0])]
noncomputable def stop_G8x7:=[([w7,w1,w4,w42,w0,w2,w5],[82,8,2,327,16,329,7,21,3,79,111,1,9,331,10,5,0]),([w3,w1,w158,w45,w0,w2,w5],[86,82,2,56,10,74,24,181,6,14,11,88,9,8,50,90,108]),([w17,w3,w1,w4,w0,w2,w34,w5],[79,2,6,4,1,15,3,21,8,12,84,5,13,238,239,7,14,94,109]),([w3,w1,w89,w4,w0,w2,w5],[79,2,12,10,3,5,464,13,6,1,88,150,31,82,21,11,53,20,81,84,95,0]),([w3,w1,w29,w4,w0,w2,w5],[98,2,10,5,6,12,165,3,80,7,4,1,79,84,24,46,17,11,81,87,25,95,93,94,82,0]),([w3,w1,w20,w4,w0,w2,w5],[94,2,5,12,6,156,10,4,80,3,13,1,18,79,11,30,39,81,8,25,87,95,93,84,0])]
noncomputable def stop_G8x8:=[([w3,w1,w4,w0,w2,w60,w5],[82,8,2,459,460,7,10,12,1,3,109,6,79,15,21,36,0]),([w12,w7,w3,w1,w0,w2,w5],[84,7,1,3,9,435,434,4,111,8,2,11,82,5,14,10,36,6,16,107,86,83,0]),([w3,w1,w246,w4,w0,w2,w5],[79,2,84,21,394,29,8,3,1,4,39,40,14,61,11,5,38,82,93,95,100,87,0]),([w28,w3,w1,w4,w0,w2,w5],[86,82,2,6,7,11,141,21,30,1,3,88,9,23,90,87,0]),([w10,w26,w1,w4,w0,w2,w5],[79,2,12,339,4,10,342,8,9,1,15,82,6,21,11,3,98,0]),([w36,w7,w1,w4,w0,w2,w5],[82,7,1,3,2,453,8,454,9,16,111,21,79,6,4,36,85,0]),([w8,w7,w1,w4,w0,w2,w5],[84,7,3,171,9,4,172,82,2,10,16,13,5,22,85,18,15,21,14,11,25,83,0]),([w3,w1,w4,w0,w2,w6,w35,w5],[80,9,79,2,16,138,7,103,24,10,30,23,1,17,89,86,90,88,81,91,0])]
noncomputable def stop_G8x9:=[([w36,w17,w3,w1,w4,w0,w2,w5],[80,1,3,79,12,42,5,2,13,6,488,30,105,4,7,16,20,84,85,0]),([w19,w8,w3,w1,w4,w0,w2,w5],[5,2,6,22,8,4,11,18,10,7,183,79,187,94,21,47,3,13,32,25,1,110,81,0]),([w8,w17,w3,w1,w4,w0,w2,w5],[5,2,6,8,15,1,21,84,4,30,3,22,16,94,18,79,217,218,7,45,86,107,82]),([w38,w3,w1,w4,w2,w5],[82,8,2,11,147,9,7,4,12,3,79,5,168,10,84,99,0]),([w17,w3,w4,w0,w2,w6,w5],[84,15,1,3,140,4,91,13,9,80,7,5,12,6,30,24,2,8,16,83,35,81,0]),([w7,w3,w1,w29,w4,w0,w2,w5],[83,1,3,7,9,5,4,11,2,6,165,79,29,24,46,16,10,84,44,25,37,81,82,111,80,142,85,0]),([w8,w3,w1,w20,w4,w0,w2,w5],[5,2,6,94,4,16,10,1,18,13,156,368,79,22,21,30,3,32,8,25,81,110,84,0]),([w3,w1,w0,w2,w96,w5],[96,10,2,1,421,9,8,6,7,79,25,5,92,3,82,159,95,0]),([w17,w3,w107,w1,w0,w2,w5],[104,84,21,320,105,3,1,4,13,15,2,12,7,5,8,16,6,14,35,20,82,0]),([w10,w3,w1,w0,w2,w13,w5],[79,2,200,25,4,8,334,5,6,10,9,82,54,1,11,3,84,108,0]),([w14,w3,w1,w4,w42,w0,w2],[79,2,37,352,21,353,8,4,7,6,3,20,66,9,14,5,1,95,125,0])]
noncomputable def stop_G8x10:=[([w3,w1,w4,w0,w2,w95,w5],[79,2,402,7,4,10,8,403,5,38,6,44,26,40,1,11,3,94,84,0]),([w14,w3,w1,w0,w2,w13],[96,2,9,15,1,186,8,7,6,3,4,90,52,5,92,20,0]),([w17,w50,w3,w1,w4,w0,w2,w5],[151,2,4,12,84,5,22,3,13,15,8,190,18,79,1,6,30,132,20,35,80,0]),([w23,w26,w3,w1,w0,w2,w5],[79,2,12,9,268,5,8,6,1,3,4,7,101,10,11,91,92,32,29,20,90,116,98,0]),([w17,w3,w1,w4,w0,w2,w13,w5],[85,79,15,3,30,1,80,84,9,191,7,20,105,86,91,0]),([w8,w7,w3,w1,w4,w0,w2,w5],[82,8,2,6,1,5,7,3,172,171,13,4,16,22,18,79,84,83,107,0]),([w12,w17,w3,w1,w0,w2,w5],[104,84,15,1,3,318,13,4,105,2,5,8,12,6,14,7,16,20,96,82,0]),([w25,w3,w1,w0,w2,w5],[96,2,9,12,15,1,148,6,8,82,5,25,4,31,20,3,79,105,0])]
noncomputable def stop_G8x11:=[([w47,w3,w1,w0,w2,w6,w5],[104,10,2,264,6,9,3,103,16,4,5,7,1,12,17,96,83,8,23,80,0]),([w14,w26,w3,w1,w4,w0,w2],[90,79,4,270,9,8,6,17,3,7,1,5,10,11,32,12,91,92,101,98,0]),([w12,w3,w1,w0,w2,w6,w5],[104,10,2,282,6,9,3,103,16,4,5,7,1,12,17,84,96,23,83,82,81,0]),([w36,w3,w1,w4,w0,w2,w6,w5],[80,79,12,3,2,7,1,5,42,6,493,24,103,4,16,8,23,17,84,0]),([w7,w3,w1,w4,w0,w2,w6,w5],[83,1,3,7,9,5,4,2,16,6,448,79,29,24,46,84,10,36,45,72,103,82,111,94,91,81,142,85,0]),([w8,w3,w1,w4,w0,w2,w6,w5],[5,2,6,22,7,10,3,94,4,16,215,79,216,84,18,21,24,49,45,107,1,86,83,82,0]),([w3,w1,w0,w2,w35,w5],[96,82,2,10,280,9,7,6,14,38,4,8,23,1,11,3,108]),([w61,w14,w3,w1,w4,w0,w2],[90,1,9,7,79,15,3,303,4,8,2,92,21,84,96,88])]
noncomputable def stop_G8x12:=[([w67,w7,w3,w1,w0,w2,w5],[84,7,1,3,111,427,426,4,9,8,2,11,82,5,14,10,44,6,16,124,107,0]),([w28,w3,w1,w45,w0,w2,w5],[86,82,2,6,11,141,24,10,14,1,3,88,9,7,50,90,84,0]),([w14,w3,w1,w4,w0,w2,w34],[79,2,230,10,4,232,8,5,6,7,38,20,3,40,44,9,14,1,11,94,0]),([w3,w1,w4,w0,w2,w6,w13,w5],[80,9,79,2,3,7,51,201,103,24,10,84,23,1,17,91,92,88,0]),([w17,w3,w1,w4,w70,w0,w2,w5],[80,9,79,1,81,15,30,84,105,135,24,20,88,90,91,0])]
noncomputable def stop_G8x13:=[([w3,w133,w1,w4,w0,w2],[82,92,17,8,11,169,6,21,7,9,12,4,2,20,1,93,79,87,84,0]),([w3,w1,w242,w4,w0,w2,w5],[106,10,2,12,82,3,7,226,9,4,1,103,23,84,79]),([w3,w1,w4,w116,w0,w2],[82,8,2,11,3,466,95,9,7,21,6,1,4,12,20,134,79,0]),([w3,w1,w115,w0,w2,w5],[82,8,2,314,12,9,312,21,7,1,3,79,6,84,100,87,0]),([w73,w3,w1,w4,w0,w2,w5],[79,2,11,10,4,367,8,6,3,1,33,82,80,21,27,120,95,93,81,100,84,0]),([w86,w3,w1,w4,w0,w2,w5],[79,2,12,10,4,6,237,8,5,15,1,3,33,80,44,82,94,81,95,93,0]),([w3,w39,w4,w0,w2,w5],[82,2,27,144,13,170,9,21,4,6,1,79,100,3,84,0]),([w3,w1,w39,w4,w0,w2,w5],[79,2,12,9,144,4,21,170,1,84,3,82,87,100,95,0]),([w3,w1,w70,w0,w2,w5],[96,82,2,12,10,8,135,9,4,6,1,21,24,20,3,87])]
noncomputable def stop_G8x14:=[([w3,w1,w64,w0,w2,w5],[82,8,2,11,179,176,21,7,4,9,6,35,1,3,79,84,87,0]),([w23,w3,w1,w0,w2,w34,w5],[79,2,432,12,10,4,8,7,433,5,1,6,44,9,11,3,82,109,94,0]),([w22,w3,w1,w4,w0,w2,w6,w5],[89,1,3,7,16,9,4,2,5,6,12,80,152,24,79,8,23,35,83,103,84,115,0]),([w19,w3,w1,w4,w0,w2,w6,w5],[80,5,22,6,15,16,4,12,24,3,2,293,79,18,83,94,7,8,23,1,81,0]),([w8,w12,w3,w1,w0,w2,w5],[8,296,2,295,4,10,107,13,11,82,6,102,7,84,5,22,18,16,14,32,1,3,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL stop_G8x6) (BL stop_G8x7)))) (BN (BN (BN (BL stop_G8x8) (BL stop_G8x9)) (BL stop_G8x10)) (BN (BN (BL stop_G8x11) (BL stop_G8x12)) (BN (BL stop_G8x13) (BL stop_G8x14)))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9)) (LL stop_B stop_W stop_I7 stop_C8x10)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LL stop_B stop_W stop_I7 stop_C8x12)) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14)))))
noncomputable def stop_G9x0:=[([w17,w3,w1,w4,w0,w2,w5],[140,21,91,4,16,2,15,6,3,1,13,84,12,51,105,5,30,82,7,8,20,17,87,0]),([w12,w3,w1,w0,w2,w5],[9,231,13,233,4,11,87,10,12,2,1,6,5,8,7,3,108,14,38,128,0]),([w36,w3,w1,w4,w0,w2,w5],[82,13,1,12,3,2,487,21,452,11,87,42,7,4,6,79,100,0]),([w7,w3,w1,w4,w0,w2,w5],[7,143,4,424,8,9,11,82,2,6,1,3,5,98,111,16,10,44,14,25,84,146,87,0]),([w8,w3,w1,w4,w0,w2,w5],[8,146,4,2,250,10,11,82,5,13,6,94,7,107,22,18,21,16,9,32,14,25,1,3,143,0]),([w3,w1,w4,w0,w2,w6,w5],[91,10,2,4,289,16,9,6,3,7,5,17,51,103,21,1,12,24,82,8,23,87,0]),([w3,w1,w4,w45,w0,w2,w5],[82,91,2,11,10,164,3,9,24,21,30,1,87,64,6,0]),([w3,w1,w4,w0,w2,w13,w5],[82,8,2,192,51,9,128,21,7,87,79,4,1,6,3,100,0])]
noncomputable def stop_G9x1:=[([w3,w1,w45,w0,w2,w5],[91,10,2,12,4,164,11,9,6,82,26,5,50,1,3,87,0]),([w3,w1,w4,w0,w2,w34,w5],[82,8,2,6,12,234,4,484,15,7,5,1,79,10,44,9,11,3,100,146,0]),([w26,w3,w1,w4,w0,w2,w5],[82,8,2,269,12,4,168,9,7,1,6,79,10,11,5,32,3,100,87,143,84,0]),([w3,w1,w4,w42,w0,w2,w5],[82,8,11,2,354,364,21,7,3,87,12,1,42,5,6,79,100,0]),([w61,w3,w1,w4,w0,w2,w5],[82,7,1,3,9,2,277,8,236,10,4,51,87,79,21,84,100,128,0]),([w3,w1,w27,w4,w0,w2,w5],[82,11,2,6,100,374,4,382,13,5,10,7,8,17,1,3,0]),([w10,w3,w1,w4,w0,w2,w5],[5,2,11,393,79,4,8,10,371,100,38,6,3,82,1,21,120,26,27,0]),([w23,w3,w1,w0,w2,w5],[91,2,10,4,38,287,87,13,9,6,5,1,11,7,3,14,8,20,0]),([w3,w1,w0,w2,w13,w5],[9,128,13,192,10,25,4,82,2,7,6,8,5,35,1,96,87,3,0]),([w14,w3,w1,w4,w0,w2],[91,2,21,11,4,140,9,13,38,6,3,5,1,30,7,92,8,17,93,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w3,w1,w4,w0,w2,w5],[9,123,13,4,11,93,21,2,38,6,1,30,7,3,8,100,5,12,87,17,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (12288073771709379069 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 226674952025585766034117686809474904573
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨3, by omega⟩ ⟨11, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨3, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨11, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127265__k13

theorem PEqualNP.Outside.V_meta_127265__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288073771709379069 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288073771709379069 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127265__k13.Main.upper, PEqualNP.Outside.V_meta_127265__k13.LB.lower⟩
