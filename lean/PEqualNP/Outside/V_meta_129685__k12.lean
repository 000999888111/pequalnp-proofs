import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129685__k12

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
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem inv_inv {R} (a : Wire R) : inv (inv a) = a := by
  funext r
  simp [inv]
theorem constant_inv {R} {a : Wire R} (h : Constant (inv a)) : Constant a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨!b,?_⟩
  rw [←inv_inv a,hb]
  rfl
theorem available_inv {R} {pool : List (Wire R)} {a : Wire R} (h : Available true pool (inv a)) :
    Available true pool a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (constant_inv h))
  · rw [inv_inv] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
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
    exact fun hc => observe_proper b'.prop (constant_inv hc)
  · rw [obs]
    exact fun p bank hp ha => hL p bank hp (available_inv ha)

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

def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w6:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w9:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w10:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w11:=0xffff0000ffff0000ffff0000ffff0000
def w12:=0xf00ff000f00ff000f00ff000f00ff00
def w13:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w14:=0xff000000ff000000ff000000ff000000
def w15:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w16:=0xff00f000ff00f000ff00f000ff00f000
def w17:=0xff000f00ff000f00ff000f00ff000f00
def w18:=0xcccc00cccccc00cccccc00cccccc00cc
def w19:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w20:=0xf0f00000f0f00000f0f00000f0f0
def w21:=0xf000f000f000f000f000f000f000f00
def w22:=0xf0f00000f0f00000f0f00000f0f0000
def w23:=0xf000f000f000f000f000f000f000f000
def w24:=0xf0f00000f0f00000f0f00000f0f00000
def w25:=0xff000000ff000000ff000000ff00
def w26:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w27:=0xf531f030f531f030f531f030f531f030
def w28:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w29:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w30:=0xff440044ff440044ff440044ff440044
def w31:=0xa0afafa0a0afafa0a0afafa0a0afafa
def w32:=0x44444444444444444444444444444444
def w33:=0xff33f030ff33f030ff33f030ff33f030
def w34:=0xfff0f000fff0f000fff0f000fff0f0
def w35:=0xf444f444f444f444f444f444f444f444
def w36:=0xfafafafafafafafafafafafafafafafa
def w37:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w38:=0xee00ee00ee00ee00ee00ee00ee00ee
def w39:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w40:=0xffccffccffccffccffccffccffccffcc
def w41:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w42:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w43:=0xccffcc00ccffcc00ccffcc00ccffcc
def w44:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w45:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w46:=0xcc0ccc00cc0ccc00cc0ccc00cc0ccc
def w47:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w48:=0x4444ff444444ff444444ff444444ff44
def w49:=0x54445444544454445444544454445444
def w50:=0x44445544444455444444554444445544
def w51:=0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w52:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w53:=0xff000000ff000000ff000000ff0000
def w54:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w55:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w56:=0x55444444554444445544444455444444
def w57:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w58:=0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc
def w59:=0x55445544554455445544554455445544
def w60:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w61:=0x4440444044404440444044404440444
def w62:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w63:=0xff444444ff444444ff444444ff444444
def w64:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w65:=0xf000f000f000f000f000f000f000f0
def w66:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w67:=0x50505050505050505050505050505050
def w68:=0x55005500550055005500550055005500
def w69:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w70:=0xf0fff000f0fff000f0fff000f0fff00
def w71:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w72:=0x55550000555500005555000055550000
def w73:=0xddccddccddccddccddccddccddccddcc
def w74:=0x50005000500050005000500050005000
def w75:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w76:=0xf0000000f0000000f0000000f0000000
def w77:=0xf000ff00f000ff00f000ff00f000ff00
def w78:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w79:=0xccccffccccccffccccccffccccccffcc
def w80:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w81:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w82:=0xffccccccffccccccffccccccffcccccc
def w83:=0xbabababababababababababababababa
def w84:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w85:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w86:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w87:=0x55554444555544445555444455554444
def w88:=0x55000000550000005500000055000000
def w89:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w90:=0xffcc0000ffcc0000ffcc0000ffcc
def w91:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w92:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w93:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w94:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w95:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w96:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w97:=0xcccccc00cccccc00cccccc00cccccc
def w98:=0x50500000505000005050000050500000
def w99:=0x55555500555555005555550055555500
def w100:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w101:=0x33333030333330303333303033333030
def w102:=0xff00f000ff00f000ff00f000ff00f0
def w103:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w104:=0xfafa0000fafa0000fafa0000fafa0000
def w105:=0xffffff00ffffff00ffffff00ffffff00
def w106:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w107:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w108:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w109:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w110:=0xfff00000fff00000fff00000fff0000
def w111:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w112:=0xff00cc00ff00cc00ff00cc00ff00cc
def w113:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w114:=0xaaff0000aaff0000aaff0000aaff0000
def w115:=0xfff00000fff00000fff00000fff00000
def w116:=0x33003300330033003300330033003300
def w117:=0xffffccccffffccccffffccccffffcccc
def w118:=0x30303030303030303030303030303030
def w119:=0x33330000333300003333000033330000
def w120:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w121:=0x22222222222222222222222222222222
def w122:=0x4400cc004400cc004400cc004400cc
def w123:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w124:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w125:=0xffffffff00000000ffffffff00000000
def w126:=0x4040c0c04040c0c04040c0c04040c0c
def w127:=0xfafef0fcfafef0fcfafef0fcfafef0fc
def w128:=0x4000c0004000c0004000c0004000c
def w129:=0xfbfb0000fbfb0000fbfb0000fbfb0000
def w130:=0xbbff00ccbbff00ccbbff00ccbbff00cc
def w131:=0xaaee00ccaaee00ccaaee00ccaaee00cc
def w132:=0xffff000000000000ffff000000000000
def w133:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w134:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w135:=0xeeeeccccaaaa0000eeeeccccaaaa0000
def w136:=0x5555ffffaaaaaaaa5555ffffaaaaaaaa
def w137:=0xcccc0000cccc0000cccc0000cccc0000
def w138:=0xffff000055550000ffff000055550000
def w139:=0xaaaaaaaa00000000aaaaaaaa
def w140:=0xbbbb000000000000bbbb0000
def w141:=0x44444444ffff444444444444ffff4444
def w142:=0xffffaaaaaaaa0000ffffaaaaaaaa
def w143:=0xffff000000000000ffff0000
def w144:=0xaaaaaaaa00000000aaaaaaaa00000000
def w145:=0x44440000ffff000044440000ffff0000
def w146:=0xeeeeeeee44444444eeeeeeee44444444
def w147:=0x4444cccc4444cccc4444cccc4444cccc
def w148:=0xcccccccc00000000cccccccc00000000
def w149:=0xeeee0000aaaa0000eeee0000aaaa0000
def w150:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w151:=0x33330000ffff000033330000ffff0000
def w152:=0x33ff00ccffff00cc33ff00ccffff00cc
def w153:=0xbbbb000000000000bbbb000000000000
def w154:=0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
def w155:=0xaaaaffff00000000aaaaffff00000000
def w156:=0xcccccccc0000cccccccccccc0000cccc
def w157:=0xffff0000aaaa0000ffff0000aaaa0000
def w158:=0x55555555000000005555555500000000
def w159:=0xcccc000088880000cccc000088880000
def w160:=0x5555aaaaaaaaaaaa5555aaaaaaaaaaaa
def w161:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w162:=0x44444444cccccccc44444444cccccccc
def w163:=0xffff4444ffff4444ffff4444ffff4444
def w164:=0x55550000ffffaaaa55550000ffffaaaa
def w165:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w166:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w167:=0x55550000ffff000055550000ffff0000
def w168:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w169:=0xaaaa0000ffff0000aaaa0000ffff0000
def w170:=0xfafaf2f2fafaf2f2fafaf2f2fafaf2f2
def w171:=0xaaaa000000000000aaaa000000000000
def w172:=0xccccaaaaeeee0000ccccaaaaeeee
def w173:=0xcc00ccffff00cc00cc00ccffff00cc
def w174:=0xfffafff0fffafff0fffafff0fffafff0
def w175:=0x5555ffff000000005555ffff00000000
def w176:=0x55550000000000005555000000000000
def w177:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w178:=0xffffaaaa55550000ffffaaaa55550000
def w179:=0xbbbbbbbb00000000bbbbbbbb00000000
def w180:=0xaaaaeeee0000ccccaaaaeeee0000cccc
def w181:=0xaaaaeeee00000000aaaaeeee00000000
def w182:=0xcccc0000cccc0000cccc0000cccc
def w183:=0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa
def w184:=0xfefefcfcfefefcfcfefefcfcfefefcfc
def w185:=0xeeeecccceeeecccceeeecccceeeecccc
def w186:=0xffff000000000000ffff00000000
def w187:=0xffffcccc0000ccccffffcccc0000cccc
def w188:=0xff33ff33aa22aa22ff33ff33aa22aa22
def w189:=0xffff333300000000ffff333300000000
def w190:=0x55550000dddd000055550000dddd0000
def w191:=0xcccccccc00000000cccccccc
def w192:=0x55550000ddddcccc55550000ddddcccc
def w193:=0x4444cccccccccccc4444cccccccccccc
def w194:=0xcccc4444cccc0000cccc4444cccc
def w195:=0xdddd000055550000dddd000055550000
def w196:=0x77777777000000007777777700000000
def w197:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w198:=0x22222222aaaaaaaa22222222aaaaaaaa
def w199:=0x55555555aaaaaaaa55555555aaaaaaaa
def w200:=0xddddcccc55550000ddddcccc55550000
def w201:=0xffff3333aaaa2222ffff3333aaaa2222
def w202:=0xffff444444444444ffff444444444444
def w203:=0x5050000050500000505000005050000
def w204:=0xffffaaaa0000aaaaffffaaaa0000aaaa
def w205:=0xcccc000000000000cccc000000000000
def w206:=0xaaaa0000aaaaaaaaaaaa0000aaaaaaaa
def w207:=0xffff000033330000ffff000033330000
def w208:=0xffffaaaa00000000ffffaaaa00000000
def w209:=0x77770000777700007777000077770000
def w210:=0xffffffff55550000ffffffff55550000
def w211:=0xffff555500000000ffff555500000000
def w212:=0xffffaaaaffff0000ffffaaaaffff0000
def w213:=0x88888888888888888888888888888888
def w214:=0xcccccccccccc0000cccccccccccc
def w215:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w216:=0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa
def w217:=0xffff0000aaaa0000ffff0000aaaa
def w218:=0xcccccccc88888888cccccccc88888888
def w219:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w220:=0xaaaaaaaa22222222aaaaaaaa22222222
def w221:=0xaaaa0000aaaa0000aaaa0000aaaa
def w222:=0x55555555555500005555555555550000
def w223:=0xffffffff0000aaaaffffffff0000aaaa
def w224:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w225:=0xffffffffffff0000ffffffffffff0000
def s1_T : Nat := 0xacacacacacacacacacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (2,6))) (RN (RL (7,6)) (RL (5,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w1,w2],[1,2,3,4,5])]
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 63 (rfl)
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,4,s2_C.map (mkCut true s2_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (5,7)) (RL (5,4)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w0,w1,w2],[1,2,3,4])]
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x38a038a038a038a038a038a038a038a
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[3,2,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=1) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s3_t : Tabs := (2,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (8,10)) (RL (8,0))) (RN (RL (1,0)) (RL (7,6)))) (RN (RN (RL (7,5)) (RL (7,15))) (RN (RL (8,12)) (RL (1,5))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w3,w1,w2,w4],[1,2,4,8,6]),([w0,w1,w5,w4],[3,5,6,7,1])]
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w0,w1,w2,w4],[1,2,3,4,5,6,7,8,0,9,10])]
noncomputable def s3_D4 : BTree StP := (BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 5 (rfl)
def s4_T : Nat := 0x66666666666666666666666666666666
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w0,w1],[1,2,3,4])]
noncomputable def s4_D2 : BTree StP := (BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 0 (rfl)
def s5_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s2_B s2_L rfl,mkSlice (w:=5) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s5_t : Tabs := (2,10,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (6,4)) (RL (13,15))) (RL (9,1))) (RN (RL (6,2)) (RL (11,15)))) (RN (RN (RN (RL (9,8)) (RL (11,10))) (RL (3,1))) (RN (RL (6,14)) (RL (3,2))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w6,w7,w1,w4],[5,4,11]),([w8,w0,w7,w4],[2,3,7,8,12])]
noncomputable def s5_D3 : BTree StP := (BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w0,w7,w1,w4],[2,5,4,8,3,7,6,0,11,12]),([w0,w9,w1,w2,w4],[3,8,7,10,6,1,5,9,12]),([w8,w0,w1,w2,w4],[2,3,8,7,9,5,6,0,12])]
noncomputable def s5_D4 : BTree StP := (BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w0,w1,w2,w4],[2,3,5,6,7,8,9,0,11,12])]
noncomputable def s5_D5 : BTree StP := (BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0x8bbf0b008bbf0b008bbf0b008bbf0b0
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x55555555555555555555555555555555,5,[2,3,1,4]),(0x11111111111111111111111111111111,3,[2,4,3]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0x50505050505050505050505050505050,3,[4,1,3]),(0x88008800880088008800880088008800,3,[2,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[3,1,0])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=2) s6_B s5_B s5_L rfl,mkSliceN (w:=4) s6_B s1_B s1_L rfl,mkSlice (w:=11) s6_B s4_B s4_L rfl,mkSliceN (w:=16) s6_B s2_B s2_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (4,[])) (RL (2,[(1,1,3),(0,2,4)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,3)]))) (RL (2,[(0,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(2,1,3)]))) (RL (3,[]))) (RN (RN (RL (5,[])) (RL (2,[(3,1,3)]))) (RL (2,[(1,1,3)])))))
def s6_t : Tabs := (12,19,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (20,22))) (RL (19,3))) (RN (RL (27,31)) (RL (16,18)))) (RN (RN (RN (RL (7,6)) (RL (20,0))) (RL (27,11))) (RN (RL (17,25)) (RL (7,3))))) (RN (RN (RN (RN (RL (27,25)) (RL (12,24))) (RL (27,26))) (RN (RL (14,6)) (RL (12,8)))) (RN (RN (RL (4,0)) (RL (20,28))) (RN (RL (12,28)) (RL (16,0)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w10,w0,w2,w4,w11],[1,3,4,8,9,10,20,23,24]),([w12,w0,w1,w2,w4,w11],[2,3,10,11,17,14,16,15,7,18]),([w0,w13,w2,w4,w11],[1,2,3,4,5,8,10,16,24,23]),([w0,w1,w2,w14,w4,w15],[1,3,2,10,6,16,8,4,11,23,20]),([w0,w1,w2,w16,w4,w11],[1,2,3,10,4,5,8,9,6]),([w0,w1,w2,w16,w11],[1,2,3,4,5,6,8,9,10,20,28,23]),([w0,w1,w2,w17,w4,w11],[1,2,3,10,4,5,9,11,7]),([w0,w18,w2,w4,w11],[1,3,4,5,9,10,20,23,24])]
noncomputable def s6_G5x1:=[([w0,w1,w2,w19,w4,w11],[1,3,6,2,10,11,13,23,25,20]),([w20,w21,w0,w1,w4,w11],[1,2,3,10,6,11,14,23,25]),([w22,w0,w1,w2,w14,w4],[1,2,3,10,6,8,5,23])]
noncomputable def s6_D5 : BTree StP := (BN (BL s6_G5x0) (BL s6_G5x1))
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x1 : K true s6_T s6_t 4 s6_D4 s6_G5x1 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LN (LL s6_B s6_W s6_I4 s6_C5x0) (LL s6_B s6_W s6_I4 s6_C5x1))
noncomputable def s6_G6x0:=[([w0,w1,w23,w2,w4,w11],[1,3,8,9,2,10,4,6,20,23,0,22]),([w21,w0,w1,w2,w4,w11],[1,2,3,9,10,4,6,11,20,0,25,23]),([w0,w1,w24,w2,w4,w11],[2,3,7,17,10,12,11,14,16,15,5,8,18,23,0,26,20,22]),([w0,w1,w2,w4,w11,w15],[1,3,6,2,10,5,8,4,9,18,0,23,25,27,20,22]),([w20,w0,w1,w2,w4,w11],[1,2,3,6,7,10,5,9,11,4,8,19,0,23,29,30,20]),([w22,w0,w1,w2,w4,w11],[1,2,3,6,10,4,8,5,9,19,23,25,0,31]),([w0,w1,w2,w14,w4,w11],[1,2,3,4,5,10,6,9,20,0,23,25]),([w25,w0,w1,w2,w4,w11],[1,3,4,2,5,10,9,14,6,20,23,0,22])]
noncomputable def s6_D6 : BTree StP := (BL s6_G6x0)
set_option maxHeartbeats 0 in theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LL s6_B s6_W s6_I5 s6_C6x0)
noncomputable def s6_G7x0:=[([w0,w1,w2,w4,w11],[1,2,3,4,5,6,7,8,9,10,0,20,21,22])]
noncomputable def s6_D7 : BTree StP := (BL s6_G7x0)
set_option maxHeartbeats 0 in theorem s6_C7x0 : K true s6_T s6_t 6 s6_D6 s6_G7x0 = true := rfl
theorem s6_I7 : LevelNT true s6_T 7 s6_D7 := (LL s6_B s6_W s6_I6 s6_C7x0)
theorem s6_L : LowN true s6_R s6_T 8 := lowSearchT s6_B s6_I7 48 (rfl)
def s7_T : Nat := 0x2efe2efe2efe2efe2efe2efe2efe2efe
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=8) s7_B s2_B s2_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s7_t : Tabs := (2,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (2,0)) (RL (11,15))) (RN (RL (1,0)) (RL (13,12)))) (RN (RN (RL (13,15)) (RL (4,12))) (RN (RL (4,0)) (RL (7,15))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w1,w26,w2,w4],[4,5,6,8,1]),([w0,w1,w23,w2],[1,2,3,7,5])]
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w0,w1,w2,w4],[1,2,3,4,5,6,7,8,0,9,10])]
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (1,9))) (RN (RL (4,0)) (RL (6,0)))) (RN (RN (RL (15,14)) (RL (6,14))) (RL (15,13)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w1,w2,w4],[1,2,3,4,5,6,7])]
noncomputable def s8_D3 : BTree StP := (BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0xabbfaba0abbfaba0abbfaba0abbfaba
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,5,[2,3,1,4]),(0x33333333333333333333333333333333,5,[0,2,4,3]),(0x11111111111111111111111111111111,3,[2,4,3]),(0x50505050505050505050505050505050,3,[4,1,3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0x33003300330033003300330033003300,3,[0,2,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,4,[3,2,1,0])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s2_B s2_L rfl,mkSliceN (w:=4) s9_B s1_B s1_L rfl,mkSlice (w:=6) s9_B s2_B s2_L rfl,mkSlice (w:=8) s9_B s2_B s2_L rfl,mkSlice (w:=10) s9_B s2_B s2_L rfl,mkSliceN (w:=16) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,1)]))) (RL (6,[]))) (RN (RN (RL (4,[])) (RL (1,[(0,3,2)]))) (RL (3,[])))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,3)]))) (RL (0,[(1,2,1)]))) (RN (RN (RL (2,[])) (RL (7,[]))) (RL (5,[])))))
def s9_t : Tabs := (12,42,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (13,29))) (RL (25,24))) (RN (RN (RL (15,31)) (RL (4,28))) (RL (3,6)))) (RN (RN (RN (RL (14,6)) (RL (12,24))) (RL (9,8))) (RN (RL (16,24)) (RL (5,0))))) (RN (RN (RN (RN (RL (4,0)) (RL (12,29))) (RL (14,30))) (RN (RL (16,0)) (RL (23,29)))) (RN (RN (RN (RL (27,26)) (RL (4,8))) (RL (23,22))) (RN (RL (9,10)) (RL (23,31)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (3,18))) (RL (9,6))) (RN (RN (RL (16,18)) (RL (14,22))) (RL (1,8)))) (RN (RN (RN (RL (12,28)) (RL (9,29))) (RL (25,29))) (RN (RL (21,22)) (RL (1,2))))) (RN (RN (RN (RN (RL (27,31)) (RL (14,10))) (RL (20,22))) (RN (RL (7,6)) (RL (20,28)))) (RN (RN (RN (RL (21,29)) (RL (12,0))) (RL (23,28))) (RN (RL (12,8)) (RL (9,0))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w0,w27,w14],[1,4,9,13])]
noncomputable def s9_D2 : BTree StP := (BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w2,w28,w29,w11],[1,2,3,4,7,10]),([w0,w2,w30,w11],[1,2,4,16,7,10]),([w31,w32,w4,w11],[1,5,13,10,49]),([w0,w27,w4,w11],[1,4,9,13,21,23,0]),([w0,w2,w14,w33],[7,12,1,8,10,13,27]),([w8,w34,w0,w2],[1,8,11,12,2,10,27])]
noncomputable def s9_G3x1:=[([w35,w36,w4,w11],[1,2,5,13,10,17]),([w8,w0,w37,w14],[3,21,4,1,9,13,23,27,0]),([w34,w0,w1,w23],[2,3,9,22,5,7])]
noncomputable def s9_D3 : BTree StP := (BN (BL s9_G3x0) (BL s9_G3x1))
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C3x1 : K true s9_T s9_t 2 s9_D2 s9_G3x1 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LN (LL s9_B s9_W s9_I2 s9_C3x0) (LL s9_B s9_W s9_I2 s9_C3x1))
noncomputable def s9_G4x0:=[([w38,w0,w2,w14,w11],[3,7,12,4,1,10,8,47]),([w39,w0,w2,w40,w11],[3,4,9,11,21,2,8]),([w2,w28,w4,w40,w11],[2,3,4,9,11,13,48])]
noncomputable def s9_G4x1:=[([w0,w23,w2,w29,w11],[2,11,9,1,3,4,5,7,10,8,18,0]),([w25,w0,w2,w29,w11],[2,4,16,1,7,10,15,0,50]),([w8,w0,w2,w41,w11],[2,3,4,1,17,10,13,23,27,47]),([w42,w23,w2,w40,w11],[9,11,2,1,7,10,27,16,28,45]),([w43,w0,w2,w4,w11],[3,7,12,11,1,4,10,47]),([w0,w44,w2,w14,w11],[3,4,1,14,8,10,13,30,47]),([w8,w0,w2,w4,w45],[3,7,12,9,11,1,10,4,5]),([w8,w0,w2,w16,w11],[3,7,12,9,4,1,10,11,5]),([w8,w0,w2,w17,w11],[3,7,12,11,4,1,10,8,9,27]),([w46,w0,w2,w16,w11],[3,7,12,9,4,1,10,11,5])]
noncomputable def s9_G4x2:=[([w32,w24,w36,w4,w11],[1,5,13,10,11,8,14,0,49]),([w32,w2,w47,w4,w11],[1,2,3,4,5,10,13,17,7]),([w48,w0,w2,w4,w11],[1,2,3,4,5,10,13,17,7]),([w49,w0,w2,w4,w11],[3,9,5,27,4,1,10,11,7]),([w50,w0,w2,w4,w11],[3,11,13,4,1,9,10,31,47])]
noncomputable def s9_G4x3:=[([w51,w0,w1,w4,w11],[1,2,3,4,8,5,23,10]),([w8,w0,w37,w4,w11],[3,9,21,23,4,1,5,10,13,0]),([w8,w52,w0,w4,w11],[3,9,12,21,11,1,4,10,5]),([w8,w0,w2,w14,w15],[12,2,1,8,13,10,3,11,27,0]),([w20,w8,w53,w0,w2],[1,7,10,12,8,11,3,0]),([w2,w28,w54,w4,w11],[1,2,9,11,13,24,12,10]),([w2,w28,w55,w4,w11],[9,11,13,31,1,7,10,12,2]),([w56,w0,w2,w4,w11],[3,5,11,27,4,1,9,10,7])]
noncomputable def s9_G4x4:=[([w32,w57,w2,w4,w11],[1,2,5,13,10,11,49]),([w58,w0,w2,w4,w11],[2,3,11,1,7,10,47,45])]
noncomputable def s9_G4x5:=[([w59,w2,w4,w11,w60],[1,3,4,5,10,27,6])]
noncomputable def s9_G4x6:=[([w26,w2,w28,w4,w11],[1,7,11,13,6,8,10,46]),([w0,w2,w35,w4,w11],[1,2,3,11,13,6,17,5,4,7,0]),([w32,w2,w28,w4,w11],[1,2,3,4,11,13,10,17,7,6,0]),([w1,w2,w28,w4,w11],[1,4,3,8,9,11,12,24,43,51]),([w52,w0,w4,w40,w11],[3,4,9,11,21,2,13]),([w10,w2,w28,w4,w11],[1,2,3,7,9,11,10,13,12,39,24]),([w61,w2,w28,w4,w11],[3,9,13,11,1,4,10,31,7,0]),([w1,w2,w28,w14,w11],[1,2,3,4,7,10,9,13,31]),([w42,w2,w54,w4,w11],[1,2,9,11,7,13,5,10,12]),([w1,w2,w62,w4,w11],[1,2,9,11,13,12,5,10,7])]
noncomputable def s9_G4x7:=[([w2,w36,w4,w29,w11],[11,9,1,5,10,2,3,4,7,13,18]),([w23,w2,w28,w40,w11],[9,11,1,2,10,5,8,4,45]),([w8,w2,w28,w4,w11],[3,7,12,9,11,1,10,4,24])]
noncomputable def s9_G4x8:=[([w0,w2,w4,w63,w11],[1,2,3,4,7,11,50]),([w59,w0,w23,w2,w11],[9,11,1,2,10,5,27,4,45]),([w58,w0,w23,w2,w11],[2,9,11,1,10,7,8,28,45,47]),([w0,w2,w4,w64,w11],[2,3,4,7,11,5,8,47]),([w0,w2,w14,w64,w11],[3,4,7,2,1,10,47])]
noncomputable def s9_G4x9:=[([w8,w0,w2,w19,w4],[3,7,9,12,11,1,10,16,5]),([w34,w0,w1,w2,w4],[1,2,4,5,9,11,7,10,12,0])]
noncomputable def s9_G4x10:=[([w65,w59,w0,w2,w11],[9,1,2,10,11,5,27,3,45]),([w53,w0,w44,w2,w11],[3,4,8,13,1,10,14,30,11,47])]
noncomputable def s9_G4x11:=[([w8,w0,w2,w14,w60],[3,4,1,10,17,23,2,6,27]),([w0,w2,w4,w33,w11],[1,4,7,12,8,9,10,5,13,37,0]),([w20,w53,w0,w1,w23],[1,2,10,22,5,12,23,8,0]),([w20,w0,w1,w19,w4],[1,2,5,8,10,23,12,45])]
noncomputable def s9_G4x12:=[([w32,w23,w36,w4,w11],[1,11,6,2,10,13,4,5,17,16,18,0]),([w1,w23,w36,w66,w11],[1,9,11,12,13,10,4,8,5,16]),([w67,w0,w23,w40,w11],[11,6,2,1,4,5,7,10,12,8]),([w68,w0,w1,w2,w69],[4,16,8,6,2,13,47]),([w25,w0,w1,w37,w4],[1,3,21,23,16,4,5,9,13,6,27]),([w8,w22,w0,w2,w14],[7,12,1,8,10,13,4,27]),([w70,w0,w1,w2,w4],[1,2,8,13,10,23,7,27,54])]
noncomputable def s9_G4x13:=[([w68,w0,w1,w71,w11],[1,4,16,2,23,5,13,10,50]),([w0,w1,w37,w14,w4],[1,3,4,21,23,9,6,5,13,0]),([w8,w72,w0,w2,w14],[3,1,9,13,10,12,21,7,11,27,0]),([w20,w0,w23,w40,w11],[2,1,5,27,10,7,12,9,8]),([w8,w53,w0,w24,w2],[1,7,23,8,11,10,20,4]),([w53,w1,w2,w28,w11],[1,2,3,10,7,4,13,31,11]),([w0,w1,w23,w14,w15],[2,7,22,5,3,9,13,16,0,47])]
noncomputable def s9_D4 : BTree StP := (BN (BN (BN (BN (BN (BL s9_G4x0) (BN (BL s9_G4x1) (BL s9_G4x2))) (BN (BL s9_G4x3) (BL s9_G4x4))) (BL [])) (BN (BN (BN (BL s9_G4x5) (BN (BL s9_G4x6) (BL s9_G4x7))) (BL s9_G4x8)) (BL s9_G4x9))) (BN (BN (BL s9_G4x10) (BN (BL s9_G4x11) (BL s9_G4x12))) (BL s9_G4x13)))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x10 : K true s9_T s9_t 3 s9_D3 s9_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x11 : K true s9_T s9_t 3 s9_D3 s9_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x12 : K true s9_T s9_t 3 s9_D3 s9_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x13 : K true s9_T s9_t 3 s9_D3 s9_G4x13 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LN (LL s9_B s9_W s9_I3 s9_C4x1) (LL s9_B s9_W s9_I3 s9_C4x2))) (LN (LL s9_B s9_W s9_I3 s9_C4x3) (LL s9_B s9_W s9_I3 s9_C4x4))) levelEmpty) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x5) (LN (LL s9_B s9_W s9_I3 s9_C4x6) (LL s9_B s9_W s9_I3 s9_C4x7))) (LL s9_B s9_W s9_I3 s9_C4x8)) (LL s9_B s9_W s9_I3 s9_C4x9))) (LN (LN (LL s9_B s9_W s9_I3 s9_C4x10) (LN (LL s9_B s9_W s9_I3 s9_C4x11) (LL s9_B s9_W s9_I3 s9_C4x12))) (LL s9_B s9_W s9_I3 s9_C4x13)))
noncomputable def s9_G5x0:=[([w38,w0,w2,w4,w11],[3,7,12,11,4,1,13,10,47,0,45,46]),([w0,w1,w23,w2,w66,w11],[1,9,11,3,7,8,13,2,4,10,21,27,5,0,45,43]),([w39,w0,w1,w2,w4,w11],[1,3,4,9,11,12,21,5,13,0,44,45])]
noncomputable def s9_G5x1:=[([w68,w0,w73,w2,w4,w11],[3,11,6,16,2,23,8,31,5,47,44]),([w0,w23,w2,w40,w11],[2,9,11,1,3,5,7,10,27,0,8,45,47]),([w0,w44,w2,w4,w11],[3,4,8,9,11,13,1,14,10,30,0,47]),([w8,w0,w23,w2,w4,w11],[7,9,11,12,1,10,3,0,47,45,46]),([w8,w0,w2,w14,w11],[3,7,12,4,1,10,11,8,13,0,27,53,47]),([w25,w8,w0,w2,w4,w11],[3,7,12,4,1,10,16,15,11,27,0,47,53])]
noncomputable def s9_G5x2:=[([w0,w26,w23,w2,w4,w11],[11,1,7,6,12,10,13,4,2,0,45,46]),([w25,w0,w26,w2,w4,w11],[4,16,7,13,11,8,15,5,2,47,46]),([w32,w0,w23,w2,w4,w11],[11,1,2,6,3,13,10,17,4,7,0,49,44]),([w25,w32,w0,w2,w4,w11],[3,1,2,4,17,10,13,16,21,5,7,11,0,50]),([w0,w1,w24,w36,w4,w11],[5,10,8,11,12,20,23,13,2,0,45,52]),([w74,w0,w1,w2,w4,w11],[1,11,2,6,7,10,13,12,16,27,0,49,44,47]),([w0,w1,w2,w75,w11],[2,3,4,5,9,7,8,19,45,53]),([w42,w1,w23,w2,w4,w11],[1,9,11,2,7,3,13,10,12,39,5,16,0,46]),([w10,w0,w23,w2,w4,w11],[2,9,11,1,3,7,10,13,12,39,0,45,47,46]),([w0,w1,w76,w2,w4,w11],[1,2,3,7,11,13,5,10,9,12,4,8,37,0,43,44,45]),([w0,w1,w23,w2,w14,w11],[1,2,3,5,7,10,13,11,12,0,45,47,54,53]),([w0,w1,w23,w2,w4,w11],[1,7,9,11,12,10,13,0,45,50,43]),([w0,w1,w2,w4,w45],[1,2,3,4,5,11,7,8,10,45,0,49,47]),([w0,w1,w2,w47,w4,w11],[1,3,4,5,8,11,9,20,2,23,0]),([w0,w1,w2,w16,w11],[1,2,3,4,5,9,11,7,13,10,0,49,45]),([w0,w1,w77,w2,w4,w11],[2,3,9,11,36,21,13,45,44]),([w0,w78,w1,w2,w4,w11],[1,3,4,11,13,31,21,41,15,54,43,44,47]),([w0,w79,w2,w4,w11],[1,3,4,11,9,12,13,31,2,10,0,47,54]),([w0,w1,w80,w4,w11],[2,3,4,5,9,8,23,6,50,45])]
noncomputable def s9_G5x3:=[([w20,w0,w26,w2,w4,w11],[5,13,7,12,1,10,3,11,2,45]),([w32,w2,w36,w4,w11],[1,5,13,11,10,6,2,4,17,3,0,51,49]),([w20,w32,w0,w2,w4,w11],[5,13,2,1,10,17,4,3,7,11,0,49,52]),([w67,w0,w2,w4,w40,w11],[11,6,1,5,2,10,7,4,27,12,13,3,29,0]),([w0,w1,w37,w4,w11],[1,3,4,5,9,21,23,13,10,0,49,45]),([w72,w0,w2,w4,w40,w11],[3,4,1,5,10,27,12,9,13,2,6,7,35,0,45,47]),([w0,w2,w14,w4,w40,w11],[2,3,4,7,11,27,0,47,53]),([w0,w1,w2,w4,w81],[4,7,9,11,13,31,16,12,50,47,54]),([w12,w0,w1,w2,w4,w11],[1,2,3,7,11,36,8,5,10,23,37,27,41,45,44,54]),([w0,w57,w1,w2,w4,w11],[1,4,5,11,13,10,12,8,38,0,52,54]),([w0,w2,w14,w4,w82,w11],[2,3,4,7,1,5,11,27,47,53]),([w0,w1,w71,w2,w4,w11],[1,2,5,9,11,13,12,10,47])]
noncomputable def s9_G5x4:=[([w8,w0,w2,w36,w4,w11],[9,11,1,8,13,10,12,2,4,5,3,25,51]),([w8,w68,w0,w2,w4,w11],[3,11,2,6,16,23,1,10,13,47,48]),([w0,w83,w1,w2,w4,w11],[4,5,8,9,11,36,13,51,47]),([w83,w1,w2,w4,w11],[4,5,7,9,11,8,12,36,13,47,51]),([w59,w0,w2,w4,w11],[3,5,9,27,4,1,11,2,10,6,16,0,47,45,48]),([w20,w8,w0,w2,w4,w11],[7,12,1,8,10,4,11,3,5,9,13,38,0,47]),([w0,w84,w1,w2,w4,w11],[3,5,8,22,19,33,17,47,43]),([w0,w85,w2,w4,w11],[1,2,3,4,5,7,8,10,49,47])]
noncomputable def s9_G5x5:=[([w0,w73,w2,w4,w11],[1,2,3,4,8,5,23,10,47,45,48]),([w68,w86,w0,w2,w4,w11],[3,11,1,6,2,16,23,8,10,31,13,32,47]),([w59,w0,w1,w2,w4,w11],[3,5,9,8,4,6,2,16,45,43]),([w8,w21,w0,w2,w4,w11],[7,12,9,3,11,1,10,5,13,0,47]),([w8,w22,w0,w2,w4,w11],[7,12,1,8,10,13,9,3,4,5,11,38,0]),([w87,w0,w1,w2,w4,w11],[3,5,8,4,19,33,2,36,45,43])]
noncomputable def s9_G5x6:=[([w88,w0,w1,w2,w4,w11],[1,3,4,2,8,5,23,10,6,7,13,0,45,44]),([w68,w0,w1,w2,w14,w11],[1,4,16,2,5,8,23,10,31,54,47,43,53]),([w0,w1,w24,w2,w4,w60],[1,5,8,3,17,23,10,2,9,13,33,6,54])]
noncomputable def s9_G5x7:=[([w0,w2,w4,w40,w11,w60],[3,4,1,5,27,10,17,2,9,13,6,34,0]),([w72,w52,w0,w1,w4,w11],[1,5,13,10,12,21,9,3,4,7,11,35,45]),([w72,w0,w1,w24,w2,w4],[1,5,9,12,13,10,21,11,33,8,45,54,43]),([w0,w1,w2,w4,w89,w11],[2,3,4,7,5,31,53,45]),([w90,w0,w2,w4,w40,w11],[2,3,5,7,16,27,12,11,1,8,45])]
noncomputable def s9_G5x8:=[([w1,w2,w36,w4,w66,w11],[1,9,11,4,8,12,10,24,25,26,0,43,47,51]),([w0,w1,w2,w91,w4,w11],[1,2,9,11,13,10,26,45,0,47,44]),([w20,w0,w2,w4,w40,w11],[2,1,5,10,27,12,4,7,3,11,8,0,45]),([w0,w1,w23,w4,w11,w15],[1,2,7,9,13,22,3,10,11,16,37,0,45,47,49]),([w0,w1,w2,w14,w4,w15],[1,2,7,4,5,9,11,3,10,13,37,6,12,0,47]),([w0,w92,w1,w2,w4,w11],[1,3,4,5,8,9,6,10,23,50])]
noncomputable def s9_G5x9:=[([w68,w0,w2,w4,w40,w11],[3,11,6,16,2,23,47,46]),([w59,w0,w2,w4,w40,w11],[3,9,11,16,2,5,27,6,1,8,45]),([w0,w1,w2,w28,w4,w11],[1,3,4,9,11,13,31,2,0,44,45]),([w1,w23,w2,w28,w4,w11],[1,9,11,2,3,7,13,10,12,39,4,8,0,43]),([w1,w2,w28,w4,w11],[1,2,3,4,9,11,13,7,31,10,12,0]),([w0,w23,w2,w54,w4,w11],[2,9,11,3,13,0,45,47,44]),([w0,w2,w54,w4,w11],[1,2,3,4,9,11,5,7,10,27,0,45,44])]
noncomputable def s9_G5x10:=[([w0,w2,w4,w93,w11],[3,4,5,7,12,1,10,8,13,2,45,47,48]),([w0,w1,w2,w14,w66,w11],[3,4,7,21,11,5,8,2,13,47,53]),([w0,w1,w2,w4,w94,w11],[3,4,5,8,11,9,7,17,2,44,47])]
noncomputable def s9_G5x11:=[([w0,w26,w2,w14,w4,w11],[3,4,1,7,12,5,11,13,2,0,47,46]),([w32,w0,w2,w14,w4,w11],[3,4,1,2,17,10,5,7,11,13,0,50,53]),([w8,w0,w2,w4,w11,w60],[3,4,1,13,10,17,9,23,2,5,6,34,0,47]),([w0,w1,w2,w41,w4,w11],[1,2,3,4,17,5,23,0,54,47,44]),([w0,w1,w95,w2,w4,w11],[4,3,5,7,2,13,6,47,44]),([w0,w96,w1,w2,w4,w11],[1,4,9,11,13,16,10,12,40,27,50,43]),([w0,w1,w2,w4,w69,w11],[1,3,4,7,12,13,5,10,50]),([w0,w1,w2,w16,w4,w11],[1,2,3,4,7,9,11,0,45,44]),([w0,w1,w2,w17,w4,w11],[1,2,3,4,7,5,0,54,47,44]),([w0,w1,w2,w14,w4,w11],[3,4,12,7,5,11,13,47,53])]
noncomputable def s9_G5x12:=[([w0,w2,w4,w29,w11],[2,3,4,11,9,7,1,5,10,13,0,50,48]),([w8,w67,w0,w2,w4,w11],[11,1,13,10,6,2,28,7,4,5,12,3,29,30]),([w68,w0,w1,w23,w2,w11],[1,11,2,6,13,23,8,10,31,45,47,43]),([w52,w0,w1,w4,w11],[1,3,4,5,9,11,12,21,13,10,7,0,52]),([w8,w72,w0,w2,w4,w11],[3,1,13,4,10,8,9,12,5,21,6,7,35,0]),([w0,w23,w2,w4,w40,w11],[2,9,11,3,13,0,47,45,48]),([w25,w0,w2,w4,w40,w11],[2,3,4,7,11,15,16,5,8,0,47]),([w0,w2,w4,w40,w11],[3,4,7,9,11,2,1,5,10,27,45,44,48]),([w8,w0,w2,w14,w4,w11],[3,7,12,4,1,10,5,8,11,0,47]),([w0,w2,w4,w82,w11],[1,2,3,4,5,11,9,7,27,45,0,44]),([w97,w0,w2,w14,w4,w11],[3,7,12,4,1,10,5,11,42,8,47,53])]
noncomputable def s9_G5x13:=[([w98,w0,w1,w2,w4,w11],[1,5,2,11,13,7,10,12,28,23,49,44,47,52]),([w67,w0,w1,w24,w4,w11],[1,5,8,2,4,10,7,11,12,22,49]),([w72,w0,w1,w37,w4,w11],[1,5,3,4,13,10,12,21,9,6,23,35,52]),([w0,w2,w4,w89,w40,w11],[2,3,4,7,5,27,10,11,45,53]),([w0,w1,w2,w19,w4],[1,2,3,5,11,8,23,10,16,7,0,45,49,47]),([w20,w53,w0,w1,w2,w4],[1,2,4,5,10,12,11,3,7,23,0,54,45]),([w99,w0,w1,w2,w4,w11],[4,9,13,31,16,6,42,47,50])]
noncomputable def s9_G5x14:=[([w67,w0,w1,w23,w4,w11],[9,10,11,2,4,13,7,12,22,49,0]),([w0,w1,w2,w4,w100,w11],[1,2,3,4,7,8,11,27,47,44,54]),([w72,w0,w1,w2,w14,w4],[1,3,4,11,12,5,9,21,33,0,47,54,43]),([w0,w24,w2,w4,w40,w11],[2,23,5,1,27,20,3,16,4,11,8,45]),([w101,w0,w2,w4,w11],[1,2,5,13,17,37,3,45,49,47,54]),([w102,w0,w1,w2,w11],[1,2,5,8,10,37,3,45,54,47,49])]
noncomputable def s9_G5x15:=[([w0,w1,w103,w2,w4,w11],[1,11,12,13,21,10,31,16,41,54,45])]
noncomputable def s9_G5x16:=[([w0,w26,w24,w2,w4,w11],[5,1,7,12,13,10,8,14,4,11,2,45,46]),([w32,w0,w24,w2,w4,w11],[5,8,1,2,3,20,11,4,7,10,13,17,0,49]),([w0,w1,w23,w36,w4,w11],[1,9,11,12,13,10,22,2,16,0,45,43]),([w0,w1,w2,w104,w4,w11],[2,5,10,23,8,20,11,13,45,54]),([w8,w0,w24,w2,w4,w11],[7,12,1,8,10,13,11,20,23,3,4,5,9,37,0]),([w0,w1,w24,w2,w4,w105],[1,2,23,8,13,10,3,20,5,27,0,54]),([w0,w1,w24,w2,w4,w11],[1,2,5,23,8,10,13,4,11,45,44]),([w0,w1,w106,w2,w4,w11],[2,9,11,13,31,23,47,50])]
noncomputable def s9_G5x17:=[([w107,w0,w1,w2,w4,w11],[1,2,11,9,31,13,23,10,3]),([w0,w1,w108,w2,w4,w11],[1,2,5,23,8,3,10,13,54,45,44]),([w0,w1,w2,w109,w4,w11],[2,4,3,7,5,8,11,47,44]),([w110,w0,w1,w2,w4,w11],[1,2,3,7,13,5,10,9,11,12,38,45,47]),([w65,w0,w1,w2,w14,w11],[1,7,12,10,4,16,5,3,8,50,47,54]),([w0,w1,w2,w19,w4,w11],[1,2,3,5,8,23,10,40,0,45,54]),([w25,w22,w0,w1,w2,w4],[1,2,3,7,36,11,9,13,6,5,12,27,0,47,54]),([w111,w0,w1,w2,w4,w11],[1,2,5,11,13,10,12,7,3,4,38,47,54])]
noncomputable def s9_G5x18:=[([w20,w72,w0,w1,w2,w4],[1,5,13,10,12,21,11,3,6,45,54]),([w25,w72,w0,w1,w2,w4],[1,3,12,21,13,11,16,4,5,9,33,6,27,0,47,54]),([w112,w0,w1,w2,w11],[2,3,5,9,4,8,7,13,19,50,45]),([w53,w0,w1,w24,w2,w4],[1,2,23,5,11,3,20,36,7,41,0,45,54,47])]
noncomputable def s9_G5x19:=[([w0,w1,w113,w2,w4,w11],[1,2,8,9,11,3,27,25,0,47,45,44]),([w0,w114,w1,w2,w4,w11],[1,2,3,4,8,5,23,10,11]),([w65,w68,w0,w1,w2,w11],[1,11,2,23,10,6,13,3,4,8,16,5,0,47]),([w52,w0,w1,w2,w4,w11],[1,5,9,11,12,21,13,10,3]),([w8,w0,w2,w4,w11,w15],[7,12,1,8,10,4,9,2,3,5,11,13,37,0,47]),([w53,w0,w1,w23,w2,w11],[1,2,23,10,3,5,9,11,13,8,0,50,45,54]),([w0,w1,w2,w4,w69],[3,4,7,9,11,13,5,12,50,0,47]),([w20,w21,w0,w1,w4,w11],[1,2,7,5,8,10,4,12,13,16,22,0,45])]
noncomputable def s9_G5x20:=[([w53,w68,w0,w1,w2,w11],[1,4,16,2,23,10,5,8,11,13,0,54,50]),([w0,w1,w2,w14,w4,w60],[1,3,4,5,17,23,2,9,33,6,0,54]),([w65,w0,w2,w40,w11],[1,2,9,10,11,5,4,27,7,16,3,47,0,45]),([w8,w53,w0,w2,w11],[1,3,7,10,12,8,9,13,4,6,0,47,53]),([w20,w0,w1,w23,w4,w11],[1,2,3,11,7,4,13,10,12,22,38,0,45,47,52]),([w0,w1,w2,w4,w115,w11],[1,2,3,4,7,5,8,20,47]),([w22,w0,w1,w2,w14,w4],[1,2,7,3,11,5,9,36,38,6,12,0,47,54]),([w0,w1,w71,w4,w11],[3,4,5,9,11,23,13,12,50,0,47])]
noncomputable def s9_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s9_G5x0) (BN (BL s9_G5x1) (BL s9_G5x2))) (BN (BN (BL s9_G5x3) (BL s9_G5x4)) (BN (BL s9_G5x5) (BL s9_G5x6)))) (BL s9_G5x7)) (BN (BN (BN (BL s9_G5x8) (BL s9_G5x9)) (BN (BL s9_G5x10) (BN (BL s9_G5x11) (BL s9_G5x12)))) (BL s9_G5x13))) (BN (BN (BL s9_G5x14) (BN (BL s9_G5x15) (BN (BL s9_G5x16) (BL s9_G5x17)))) (BN (BL s9_G5x18) (BN (BL s9_G5x19) (BL s9_G5x20)))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x14 : K true s9_T s9_t 4 s9_D4 s9_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x15 : K true s9_T s9_t 4 s9_D4 s9_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x16 : K true s9_T s9_t 4 s9_D4 s9_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x17 : K true s9_T s9_t 4 s9_D4 s9_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x18 : K true s9_T s9_t 4 s9_D4 s9_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x19 : K true s9_T s9_t 4 s9_D4 s9_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x20 : K true s9_T s9_t 4 s9_D4 s9_G5x20 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LN (LL s9_B s9_W s9_I4 s9_C5x1) (LL s9_B s9_W s9_I4 s9_C5x2))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x3) (LL s9_B s9_W s9_I4 s9_C5x4)) (LN (LL s9_B s9_W s9_I4 s9_C5x5) (LL s9_B s9_W s9_I4 s9_C5x6)))) (LL s9_B s9_W s9_I4 s9_C5x7)) (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x8) (LL s9_B s9_W s9_I4 s9_C5x9)) (LN (LL s9_B s9_W s9_I4 s9_C5x10) (LN (LL s9_B s9_W s9_I4 s9_C5x11) (LL s9_B s9_W s9_I4 s9_C5x12)))) (LL s9_B s9_W s9_I4 s9_C5x13))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x14) (LN (LL s9_B s9_W s9_I4 s9_C5x15) (LN (LL s9_B s9_W s9_I4 s9_C5x16) (LL s9_B s9_W s9_I4 s9_C5x17)))) (LN (LL s9_B s9_W s9_I4 s9_C5x18) (LN (LL s9_B s9_W s9_I4 s9_C5x19) (LL s9_B s9_W s9_I4 s9_C5x20)))))
noncomputable def s9_G6x0:=[([w0,w1,w26,w2,w4,w11],[3,4,5,9,11,8,7,12,1,45,46,44]),([w0,w26,w2,w4,w11],[3,4,5,11,13,7,12,1,10,0,43,45,47,44,46]),([w32,w0,w2,w4,w11],[3,5,11,4,1,2,13,10,17,0,7,43,44,49,50]),([w8,w0,w2,w4,w11],[3,7,12,9,4,1,11,8,10,0,13,5,44,46,47]),([w0,w1,w23,w2,w4,w11],[1,2,9,11,3,13,7,0,10,12,39,45,47,43,44,54]),([w25,w0,w1,w2,w4,w11],[1,3,12,4,21,11,13,31,10,16,0,5,41,54,47,44,43,45])]
noncomputable def s9_G6x1:=[([w0,w1,w2,w36,w4,w11],[1,5,9,11,13,10,12,4,8,23,0,2,45,43,47,54]),([w68,w0,w1,w2,w4,w11],[1,3,11,4,2,8,6,23,10,16,0,31,43,47,44,45,54]),([w116,w0,w1,w2,w4,w11],[2,3,9,4,11,7,5,31,50,45,0,44]),([w21,w0,w1,w2,w4,w11],[1,2,11,7,3,5,8,10,0,13,40,45,49,47,44,54]),([w20,w0,w1,w2,w4,w11],[1,2,5,13,10,12,11,4,7,0,8,22,3,38,54,45,52,44,47]),([w22,w0,w1,w2,w4,w11],[1,2,5,13,7,10,3,9,36,0,11,38,49,45,54,47])]
noncomputable def s9_G6x2:=[([w67,w0,w1,w2,w4,w11],[1,5,9,11,13,2,10,4,7,22,0,12,49,43,47,44,54]),([w0,w1,w2,w4,w66,w11],[1,3,4,9,11,7,8,21,10,0,2,27,47,43,44,45,54]),([w0,w1,w2,w4,w11,w60],[1,3,4,5,13,10,17,9,23,33,0,2,54,43,45,44,47]),([w72,w0,w1,w2,w4,w11],[1,3,5,4,13,10,12,9,21,0,33,43,45,54,44,47]),([w0,w1,w2,w4,w40,w11],[2,3,4,9,11,7,5,31,1,45,0,44,43,54]),([w0,w2,w4,w40,w11],[2,3,4,9,11,7,1,5,10,27,0,45,48,47,44]),([w0,w1,w2,w14,w4,w11],[1,2,3,4,7,5,11,10,0,12,42,47,54,53,43,45,44])]
noncomputable def s9_G6x3:=[([w0,w1,w2,w4,w11,w117],[2,3,4,5,7,8,9,19,1,45,0,44,47,43]),([w65,w0,w1,w2,w4,w11],[1,7,9,12,11,10,13,4,16,0,3,40,50,45,43,47,54]),([w0,w1,w24,w2,w4,w11],[1,2,5,23,8,3,11,20,36,0,7,10,13,37,45,54,43,44,47]),([w53,w0,w1,w2,w4,w11],[1,2,3,4,23,5,10,9,6,0,11,41,47,54,43,45,50])]
noncomputable def s9_G6x4:=[([w0,w1,w2,w5,w4,w11],[2,5,11,13,7,4,36,10,47,49,0,44,54]),([w118,w0,w1,w2,w4,w11],[5,7,9,8,11,4,12,6,36,13,1,0,47,44,43,54]),([w119,w0,w1,w2,w4,w11],[2,3,5,8,22,17,9,19,10,45,44,0,47,43]),([w0,w1,w2,w4,w120,w11],[1,2,11,7,4,5,10,8,16,3,13,39,49,47,0,54]),([w0,w1,w2,w4,w11,w15],[1,2,5,7,4,9,13,10,0,3,11,37,49,45,54,44,47]),([w0,w1,w2,w4,w11,w105],[1,2,3,4,9,13,31,6,12,5,11,42,0,47,54,50,43,45])]
noncomputable def s9_D6 : BTree StP := (BN (BN (BN (BN (BL s9_G6x0) (BL s9_G6x1)) (BL [])) (BL s9_G6x2)) (BN (BL s9_G6x3) (BL s9_G6x4)))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x2 : K true s9_T s9_t 5 s9_D5 s9_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x3 : K true s9_T s9_t 5 s9_D5 s9_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x4 : K true s9_T s9_t 5 s9_D5 s9_G6x4 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LN (LN (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1)) levelEmpty) (LL s9_B s9_W s9_I5 s9_C6x2)) (LN (LL s9_B s9_W s9_I5 s9_C6x3) (LL s9_B s9_W s9_I5 s9_C6x4)))
noncomputable def s9_G7x0:=[([w0,w1,w2,w4,w11],[1,2,3,4,5,9,11,7,0,8,10,12,13,43,44])]
noncomputable def s9_D7 : BTree StP := (BL s9_G7x0)
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_C7x0)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 48 (rfl)
def s10_T : Nat := 0xefafffa0efafffa0efafffa0efafffa
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,8,24)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x44440000444400004444000044440000,3,[2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSlice (w:=18) s10_B s4_B s4_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[(1,0,1)]))) (RN (RL (0,[])) (RL (0,[(0,2,3)]))))
def s10_t : Tabs := (4,18,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (26,24)) (RL (20,28))) (RL (25,24))) (RN (RL (23,31)) (RL (17,28)))) (RN (RN (RL (27,31)) (RL (26,18))) (RN (RL (15,31)) (RL (20,24))))) (RN (RN (RN (RN (RL (4,0)) (RL (12,0))) (RL (25,28))) (RN (RL (8,24)) (RL (4,2)))) (RN (RN (RL (8,0)) (RL (26,30))) (RN (RL (19,18)) (RL (25,29)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w21,w1,w36,w14],[3,4,5,6,8,9])]
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w1,w2,w28,w4,w11],[2,3,4,5,6,7,8,9]),([w0,w1,w2,w14,w120],[8,9,12,5,6,16,4,2,11,19]),([w0,w1,w2,w4,w115],[4,5,6,7,8,12,16,9]),([w96,w1,w2,w4,w11],[4,5,6,7,8,16,12,9])]
noncomputable def s10_G4x1:=[([w1,w23,w36,w4,w11],[6,7,4,8,9,11,3,5,12,21]),([w21,w1,w36,w4,w11],[6,8,9,7,5,3,13,4,0,21]),([w1,w2,w36,w14,w4],[4,6,7,8,9,10,0,19]),([w0,w1,w2,w4,w69],[2,4,6,7,8,9,11,12,16]),([w21,w0,w1,w2,w14],[5,6,8,1,9,2,3,4,14,0,19])]
noncomputable def s10_D4 : BTree StP := (BN (BL s10_G4x0) (BL s10_G4x1))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LL s10_B s10_W s10_I3 s10_C4x1))
noncomputable def s10_G5x0:=[([w1,w2,w36,w4,w11],[4,5,6,7,3,8,9,0,19,21]),([w0,w1,w23,w2,w4,w11],[6,8,1,7,4,2,9,11,3,5,14,15,0,19,20]),([w0,w1,w2,w4,w120,w11],[6,8,9,7,5,12,16,17,2,4,15,0,19,20]),([w65,w0,w1,w2,w4,w11],[6,8,4,7,16,9,11,12,2,5,18,0,19,20]),([w21,w0,w1,w2,w4,w11],[6,8,1,7,9,2,5,3,4,14,17,18,0,19,20]),([w0,w1,w2,w14,w4],[2,3,8,9,4,6,7,0,19,22])]
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
noncomputable def s10_G6x0:=[([w0,w1,w2,w4,w11],[2,3,4,5,6,8,7,9,0,19,20])]
noncomputable def s10_D6 : BTree StP := (BL s10_G6x0)
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0x88888afa88888afa88888afa88888afa
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0x3333000033330000333300003333,3,[0,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s11_t : Tabs := (2,11,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,13))) (RL (4,12))) (RN (RN (RL (15,13)) (RL (6,14))) (RL (19,17)))) (RN (RN (RN (RL (31,30)) (RL (5,13))) (RL (4,20))) (RN (RL (4,0)) (RL (9,25))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w121,w0,w2,w4,w11],[4,5,6,8,9,10,1]),([w65,w0,w1,w2,w11],[1,3,6,8,2,7,10,11,4])]
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w0,w1,w2,w4,w11],[1,2,3,4,5,6,7,8,9,10,0,12,13])]
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def stop_T : Nat := 0x5450fff3fafafaf25450fff3fafafaf2
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,3,19),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[3,1,0,4,5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,6,[3,0,4,5]),(0x8080808080808080808080808080808,3,[3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[2,1,0,4,5]),(0x330033003300330033003300330033,5,[2,0,5,4]),(0x880088008800880088008800880088,3,[2,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[2,1,0,5,4]),(0x33003300330033003300330033003300,5,[2,0,5,4]),(0x330000003300000033000000330000,3,[2,0,5]),(0xcc000000cc000000cc000000cc0000,3,[2,0,5]),(0xc0000000c0000000c0000000c000000,3,[0,5]),(0xffffffff00000000ffffffff00000000,6,[4,0,1,3,2]),(0x5050505000000000505050500000000,3,[4,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=2) stop_B s5_B s5_L rfl,mkSlice (w:=3) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=3) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s10_B s10_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=18) stop_B s2_B s2_L rfl,mkSlice (w:=26) stop_B s4_B s4_L rfl,mkSliceN (w:=32) stop_B s11_B s11_L rfl,mkSliceN (w:=32) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(2,2,4),(3,5,3)]))) (RL (11,[(2,2,3)]))) (RN (RN (RL (6,[])) (RL (3,[(0,3,4),(2,2,5)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(3,2,4),(0,3,4)]))) (RL (3,[(3,2,3),(3,5,4)]))) (RN (RL (3,[(0,2,3),(0,5,4)])) (RL (3,[(1,2,4),(0,3,4)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (3,[(3,2,4)]))) (RL (3,[(3,2,3)]))) (RN (RN (RL (0,[(0,2,3),(3,5,1)])) (RL (3,[(2,3,4),(3,5,2)]))) (RL (3,[(1,2,4),(2,1,3),(0,3,4)])))) (RN (RN (RN (RL (1,[(0,1,2),(2,0,4)])) (RL (3,[(2,1,3),(0,3,4)]))) (RL (3,[(0,2,4)]))) (RN (RL (9,[])) (RL (0,[(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(2,2,4),(2,1,3)]))) (RL (6,[(0,4,3)]))) (RN (RN (RL (3,[(0,2,3),(3,5,1)])) (RL (0,[(2,3,4)]))) (RL (3,[(1,2,4),(2,1,3)])))) (RN (RN (RN (RL (7,[])) (RL (3,[(3,2,4),(2,3,4)]))) (RL (3,[(3,2,3),(2,2,4)]))) (RN (RL (3,[(0,2,3),(3,5,4)])) (RL (3,[(1,2,4),(0,3,5)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (3,[(3,2,4),(2,1,3)]))) (RL (11,[(3,1,0)]))) (RN (RL (3,[(0,2,3),(1,5,0),(2,1,6)])) (RL (0,[(1,2,4),(0,1,5)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(0,3,4)]))) (RL (3,[(0,2,4),(3,5,3)]))) (RN (RL (1,[(0,1,2),(2,1,3)])) (RL (1,[(2,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (3,[(2,2,4),(3,5,3),(2,1,3)]))) (RL (3,[(0,2,3),(0,3,4)]))) (RN (RN (RL (3,[(0,2,3),(1,5,1)])) (RL (3,[(0,3,4),(2,1,5)]))) (RL (3,[(1,2,4)])))) (RN (RN (RN (RL (1,[(0,1,2)])) (RL (3,[(3,2,4),(0,3,4)]))) (RL (0,[(3,2,3),(2,2,4)]))) (RN (RL (3,[(0,2,3),(0,5,4),(1,6,0)])) (RL (0,[(1,2,4),(0,3,5)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (3,[(3,2,4),(3,5,3)]))) (RL (2,[]))) (RN (RN (RL (3,[(0,2,3),(1,5,0)])) (RL (0,[(2,3,4),(3,5,1)]))) (RL (3,[(1,2,4),(2,1,3),(0,3,5)])))) (RN (RN (RN (RL (1,[(0,1,3)])) (RL (3,[(2,1,3),(0,3,4),(1,5,6)]))) (RL (0,[(0,2,4),(3,5,3)]))) (RN (RL (3,[(0,2,3),(1,2,4),(0,3,4)])) (RL (3,[(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,2,4)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (3,[(0,2,3),(3,5,1),(1,5,0)])) (RL (3,[(2,3,4)]))) (RL (3,[(1,2,4),(2,1,3),(3,6,5)])))) (RN (RN (RN (RL (7,[(0,3,2)])) (RL (3,[(2,1,3)]))) (RL (0,[(0,2,4)]))) (RN (RL (3,[(0,2,3),(1,2,4)])) (RL (3,[(1,2,4),(0,3,5),(2,1,6)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (3,[(3,2,4),(2,1,3),(0,3,4)]))) (RL (0,[(3,2,3),(3,5,4)]))) (RN (RL (3,[(0,2,3),(1,5,0),(0,3,4)])) (RL (0,[(1,2,4),(0,3,4)])))) (RN (RN (RN (RL (3,[(0,2,3)])) (RL (3,[(0,3,4)]))) (RL (3,[(0,2,4),(2,1,3)]))) (RN (RL (3,[(0,2,3),(2,2,4)])) (RL (0,[(2,2,4),(3,5,3)]))))))))
def stop_t : Tabs := (86,52,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (32,34)) (RL (40,56))) (RN (RL (60,61)) (RL (25,57)))) (RN (RN (RL (47,63)) (RL (52,53))) (RL (39,53)))) (RN (RN (RN (RL (42,34)) (RL (39,51))) (RL (42,10))) (RN (RN (RL (39,35)) (RL (33,48))) (RL (11,8))))) (RN (RN (RN (RN (RL (62,63)) (RL (33,49))) (RN (RL (38,34)) (RL (19,35)))) (RN (RN (RL (58,56)) (RL (54,55))) (RL (20,16)))) (RN (RN (RN (RL (32,0)) (RL (17,48))) (RL (7,3))) (RN (RN (RL (58,50)) (RL (19,18))) (RL (11,10)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (1,16))) (RN (RL (17,49)) (RL (21,53)))) (RN (RN (RL (30,26)) (RL (58,59))) (RL (17,16)))) (RN (RN (RN (RL (32,48)) (RL (4,8))) (RL (33,35))) (RN (RN (RL (11,3)) (RL (17,0))) (RL (43,35))))) (RN (RN (RN (RN (RL (4,0)) (RL (37,53))) (RN (RL (52,48)) (RL (1,49)))) (RN (RN (RL (1,3)) (RL (39,55))) (RL (58,26)))) (RN (RN (RN (RL (31,63)) (RL (20,53))) (RL (32,50))) (RN (RN (RL (19,3)) (RL (54,50))) (RL (32,35))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w122,w0,w123,w124,w125],[8,13,21,12,15,25,58]),([w126,w0,w127,w11,w125],[2,4,8,21,13,58]),([w128,w0,w124,w129,w125],[8,21,12,15,58,65])]
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w0,w123,w130,w2,w125],[2,17,10,13,16,12,25,1,6,61,65,59]),([w0,w131,w1,w124,w11,w125],[2,4,6,7,8,37,11,12,58]),([w8,w0,w1,w124,w132,w125],[2,4,13,6,7,9,14,15,3,12,58]),([w8,w133,w1,w2,w132,w134],[4,6,13,17,16,2,8,12,26,28,81,59]),([w8,w0,w135,w2,w11,w125],[2,7,10,13,11,12,15,18,3,59]),([w136,w1,w2,w4,w132,w11],[10,11,14,41,21,12,15,20,13,57]),([w8,w0,w137,w2,w138,w125],[7,10,13,11,16,12,15,41,31,28])]
noncomputable def stop_G5x1:=[([w139,w8,w0,w123,w2,w125],[6,10,12,16,1,13,23,2,21,9,59]),([w140,w8,w0,w123,w2,w125],[12,13,27,17,26,6,1,16,21,9,25,61,59]),([w8,w141,w0,w2,w11,w125],[2,6,10,13,11,12,15,17,21,16,28,59]),([w142,w133,w1,w2,w4,w132],[10,11,14,17,16,12,15,20,13,6])]
noncomputable def stop_G5x2:=[([w143,w8,w0,w123,w2,w125],[2,10,12,11,13,15,17,26,21,16,25,61,59]),([w8,w144,w0,w123,w2,w125],[6,10,12,13,16,1,9,17,21,59,63]),([w8,w145,w0,w2,w11,w125],[2,10,13,12,15,21,28,17,16,11,58]),([w8,w0,w146,w2,w11,w125],[6,11,12,13,15,4,16,7,9,59]),([w147,w0,w131,w2,w11,w125],[4,6,8,21,10,58,59]),([w0,w131,w148,w2,w11,w125],[4,6,13,44,7,11,59,58]),([w8,w0,w149,w2,w11,w125],[7,10,12,15,13,18,11,6,48,90])]
noncomputable def stop_G5x3:=[([w8,w133,w150,w2,w11,w125],[7,10,12,13,18,2,6,3,1,17,42,59]),([w8,w151,w133,w0,w2,w125],[6,7,10,12,13,18,15,44,59,58]),([w8,w144,w150,w2,w11,w125],[4,14,16,13,9,2,30,11,1,17,59]),([w152,w0,w2,w11,w125],[2,11,13,9,3,12,4,16,58,59])]
noncomputable def stop_G5x4:=[([w0,w130,w2,w11,w125],[2,17,10,13,12,16,15,25,59,58]),([w122,w133,w0,w123,w2,w125],[8,13,21,20,12,15,0,58,59]),([w0,w1,w124,w127,w11,w125],[2,6,7,8,9,11,12,0,58])]
noncomputable def stop_G5x5:=[([w8,w0,w153,w2,w11,w125],[2,10,12,17,13,15,21,20,6,61,59]),([w8,w32,w0,w124,w11,w125],[6,12,13,15,21,18,2,58,62]),([w122,w147,w0,w124,w11,w125],[2,6,8,13,21,14,15,12,0,58]),([w8,w0,w1,w154,w11,w125],[4,6,7,13,16,31,8,14,15,26,10,12]),([w0,w155,w156,w2,w4,w11],[10,13,11,14,35,12,5,1,15,57,58]),([w8,w0,w137,w2,w157,w125],[2,7,10,12,3,15,8,20,59]),([w8,w158,w0,w137,w2,w132],[6,10,11,12,15,8,19,16,13,3])]
noncomputable def stop_G5x6:=[([w8,w147,w0,w124,w11,w125],[2,6,8,14,21,13,15,58,62,72]),([w128,w126,w0,w124,w11,w125],[2,8,9,21,14,15,4,12,0,58]),([w8,w0,w155,w148,w2,w11],[4,11,12,16,13,31,9,15,26,3,59,56])]
noncomputable def stop_G5x7:=[([w147,w0,w123,w124,w4,w125],[8,10,14,21,6,12,13,15,33,0,62,58]),([w8,w126,w0,w124,w11,w125],[2,6,8,14,21,4,15,0,58,62,75]),([w126,w0,w124,w129,w4,w125],[8,14,21,4,9,12,15,38,0,62,58,75]),([w8,w0,w159,w2,w157,w125],[2,4,7,12,3,15,48,8,59])]
noncomputable def stop_G5x8:=[([w8,w0,w123,w2,w132,w125],[2,10,12,17,11,15,16,20,13,61]),([w8,w0,w153,w123,w2,w125],[2,10,12,17,20,5,16,6,21,13,61,59,64]),([w8,w0,w148,w124,w11,w125],[2,4,6,12,13,15,3,9,7,58]),([w8,w0,w137,w2,w132,w134],[10,11,12,13,6,15,8,7,16,2,28,81]),([w8,w151,w0,w2,w132,w125],[2,10,11,12,16,3,15,13,9,58]),([w160,w1,w2,w4,w11,w125],[2,10,11,13,12,14,15,16,31,20,57])]
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BN (BL stop_G5x2) (BL stop_G5x3)) (BL stop_G5x4))) (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BN (BL stop_G5x7) (BL stop_G5x8))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LL stop_B stop_W stop_I4 stop_C5x3)) (LL stop_B stop_W stop_I4 stop_C5x4))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8))))
noncomputable def stop_G6x0:=[([w140,w0,w123,w1,w2,w4,w125],[10,12,17,5,26,27,6,21,9,1,13,16,0,61,59,63]),([w8,w133,w0,w148,w2,w11,w125],[10,12,13,15,7,11,18,2,6,0,58,56,59]),([w8,w144,w0,w137,w2,w11,w125],[10,13,14,15,6,2,7,28,47,30,35,39,3,58,56,59]),([w8,w144,w0,w148,w2,w11,w125],[4,6,13,14,15,9,11,2,16,30,0,59,85,66])]
noncomputable def stop_G6x1:=[([w144,w0,w123,w1,w2,w4,w125],[6,10,12,5,13,9,21,1,14,16,17,4,0,59,63]),([w139,w0,w123,w1,w2,w4,w125],[6,10,12,5,16,1,14,13,9,23,2,21,4,0,59]),([w145,w0,w1,w2,w4,w11,w125],[2,10,12,13,14,15,21,28,17,1,6,16,4,9,0,58,56,60]),([w133,w1,w150,w2,w4,w11,w125],[4,7,12,14,2,6,18,10,3,13,15,17,42,0,59,58,56]),([w144,w1,w150,w2,w4,w11,w125],[4,6,12,14,13,9,2,16,3,31,10,18,17,0,57,56]),([w158,w1,w2,w4,w132,w11,w161],[10,11,14,7,3,20,12,15,31,26,13,57])]
noncomputable def stop_G6x2:=[([w8,w147,w133,w0,w2,w11,w125],[4,8,14,21,2,6,13,15,10,35,0,58,62,71]),([w139,w72,w1,w2,w4,w11,w125],[4,11,12,14,15,10,28,16,23,13,26,57,59]),([w8,w162,w144,w0,w2,w11,w125],[6,10,13,14,16,22,2,7,9,39,17,18,66,57])]
noncomputable def stop_G6x3:=[([w144,w0,w1,w2,w4,w163,w125],[6,10,11,13,14,12,15,16,9,17,21,4,59,56,58]),([w139,w0,w1,w2,w4,w163,w125],[6,10,11,12,14,15,13,16,23,2,21,4,59]),([w164,w0,w1,w2,w4,w11,w125],[4,7,11,14,16,26,10,22,9,5,13,3,34,59]),([w143,w0,w155,w1,w2,w4,w11],[4,11,14,35,10,12,13,28,5,1,15,16,8,0,57,59,58]),([w144,w165,w1,w2,w4,w11,w125],[4,11,14,16,13,12,9,2,30,22,8,10,15,3,57]),([w139,w166,w1,w2,w4,w11,w125],[4,6,11,12,14,15,16,23,7,10,8,41,40,2,13])]
noncomputable def stop_G6x4:=[([w167,w0,w1,w2,w4,w11,w125],[4,7,11,12,14,15,10,31,28,13,9,39,57,58]),([w0,w131,w1,w2,w11,w125],[2,43,4,6,7,11,14,13,16,15,10,12,58,0,59]),([w151,w133,w0,w1,w2,w4,w125],[4,6,7,12,14,2,9,10,18,13,34,0,58,56]),([w168,w158,w1,w2,w4,w132,w11],[10,11,12,14,15,20,16,13,40,18,0,57])]
noncomputable def stop_G6x5:=[([w8,w169,w0,w1,w2,w11,w125],[4,18,31,6,13,21,14,26,10,15,12,59,56]),([w0,w1,w170,w4,w11,w125],[8,7,11,14,35,17,15,1,58,57,56])]
noncomputable def stop_G6x6:=[([w8,w32,w133,w0,w2,w11,w125],[10,12,21,13,18,15,0,58,59,62]),([w8,w32,w144,w0,w2,w11,w125],[6,10,13,12,15,16,11,21,9,17,31,0,59,56]),([w147,w133,w0,w123,w2,w4,w125],[8,10,14,21,20,12,15,6,13,33,0,62,58,63,56]),([w158,w0,w1,w2,w4,w132,w11],[4,11,12,14,15,8,16,10,19,13,57,60]),([w171,w1,w2,w4,w132,w11,w134],[10,11,14,20,12,15,21,26,3,41,13,28,0,91,57,108]),([w172,w0,w1,w2,w4,w11,w125],[4,6,7,11,12,14,15,13,41,10,28,40,35,57,58]),([w173,w0,w1,w2,w11,w125],[4,6,7,14,26,10,15,58,12,59,85])]
noncomputable def stop_G6x7:=[([w139,w8,w32,w0,w2,w11,w125],[6,10,12,15,13,16,11,21,23,3,0,59,66]),([w133,w1,w2,w4,w132,w134],[10,11,14,20,17,16,6,2,12,15,26,28,57,0,58,82,59]),([w72,w164,w1,w2,w4,w11,w125],[4,7,10,28,11,14,12,2,15,58,91,57])]
noncomputable def stop_G6x8:=[([w122,w147,w133,w0,w2,w11,w125],[4,8,21,2,6,13,14,15,10,12,35,0,58]),([w0,w1,w124,w174,w11,w125],[2,7,8,11,12,38,14,15,4,58,57]),([w8,w175,w0,w1,w2,w11,w125],[4,6,13,16,31,8,14,15,18,26,7,10,12,40,58,56,59]),([w0,w1,w135,w2,w4,w11,w125],[4,6,7,12,14,9,13,15,18,10,0,57,56]),([w8,w167,w0,w1,w2,w11,w125],[4,7,26,14,10,15,28,31,13,9,35,12,39,6,56,59]),([w176,w1,w2,w4,w132,w11,w134],[10,11,14,20,12,15,21,26,13,40,57,58]),([w142,w0,w1,w2,w4,w132,w11],[3,10,11,12,14,15,13,16,20,2,28,40,0,60,58])]
noncomputable def stop_G6x9:=[([w143,w0,w123,w1,w2,w4,w125],[10,12,14,17,6,13,26,21,16,0,61,58]),([w8,w0,w1,w2,w157,w11,w125],[2,4,7,3,14,11,15,20,18,12,0,59,56]),([w8,w0,w137,w2,w132,w125],[2,10,12,16,3,15,13,11,6,7,20,35,58,0])]
noncomputable def stop_G6x10:=[([w141,w0,w1,w2,w4,w11,w125],[6,10,12,13,14,15,17,7,28,26,9,11,16,4,29,0,58]),([w0,w1,w124,w177,w11,w125],[2,4,7,8,11,14,12,15,58,57]),([w0,w1,w2,w4,w11,w178,w125],[3,4,7,11,12,10,14,15,16,9,13,26,45,59]),([w8,w0,w155,w1,w2,w11,w125],[4,16,13,31,35,11,14,15,28,26,10,12,3,0,59,56]),([w72,w1,w2,w4,w132,w11,w134],[4,11,14,2,12,10,15,8,28,58,91,57,90]),([w139,w8,w72,w1,w2,w11,w125],[4,7,14,15,10,28,2,16,35,3,41,23,8,12,26,6,13,58])]
noncomputable def stop_G6x11:=[([w8,w0,w123,w2,w11,w125],[2,10,12,21,17,13,11,15,0,61,62,59]),([w8,w0,w179,w2,w11,w125],[2,6,10,13,12,16,17,15,11,21,30,28,0,59,66,56]),([w0,w1,w124,w4,w132,w125],[2,3,10,11,14,20,12,15,6,7,57,0,58,76]),([w133,w1,w2,w4,w11,w161,w125],[7,8,10,11,14,2,13,12,17,15,42,20,26,58,59]),([w0,w180,w1,w2,w4,w11,w125],[2,4,6,7,11,15,13,22,30,28,35,10,8,39,57,56]),([w144,w1,w2,w4,w11,w161,w125],[10,11,13,14,16,2,9,12,30,22,31,20,57,59,91]),([w8,w151,w0,w2,w11,w125],[2,7,10,13,12,11,9,15,18,3,6,0,58,61,59])]
noncomputable def stop_G6x12:=[([w143,w8,w32,w0,w2,w11,w125],[10,13,12,15,2,11,17,6,21,26,16,7,0,58,59]),([w0,w155,w1,w2,w4,w11,w125],[4,11,14,16,13,12,15,28,10,1,57,59,58]),([w0,w181,w1,w2,w4,w11,w125],[6,10,11,13,14,12,15,16,7,9,4,59,60,58,56])]
noncomputable def stop_G6x13:=[([w0,w1,w146,w2,w4,w11,w125],[2,6,10,12,14,7,9,15,4,13,11,16,17,29,0,59]),([w8,w133,w0,w1,w124,w11,w125],[7,8,14,11,4,15,13,6,2,12,9,0,58,62]),([w155,w165,w1,w2,w4,w11,w125],[4,11,14,16,13,12,15,35,10,1,26,28,59,57,58]),([w8,w0,w1,w2,w132,w11,w134],[4,3,11,14,16,13,15,7,18,8,2,6,10,12,41,39,28,0,81]),([w182,w0,w1,w2,w4,w138,w125],[4,7,14,41,31,10,15,11,28,13,12,16,9,60,58,56,118]),([w8,w183,w0,w1,w2,w11,w125],[4,6,7,13,9,14,15,26,28,47,12,85,59,56]),([w0,w1,w149,w2,w4,w11,w125],[7,10,12,14,15,13,18,6,1,48,4,0,90,58,56])]
noncomputable def stop_G6x14:=[([w147,w0,w2,w4,w132,w125],[2,10,11,14,12,17,20,15,57,64,58]),([w0,w124,w184,w4,w11,w125],[2,7,8,14,11,12,13,15,4,58,57]),([w8,w133,w1,w2,w11,w125,w134],[4,6,13,17,18,2,42,7,10,12,26,39,59,0,81]),([w0,w137,w1,w2,w4,w138,w125],[4,7,14,41,10,28,31,15,12,16,11,13,0,57,58,56])]
noncomputable def stop_G6x15:=[([w0,w185,w124,w4,w11,w125],[2,4,7,8,11,14,12,15,58,57]),([w72,w183,w1,w2,w4,w11,w125],[4,7,11,12,14,15,10,2,28,13,6,3,58]),([w186,w167,w0,w1,w2,w4,w125],[4,11,14,26,12,13,15,10,9,28,31,35,7,39,8,57]),([w158,w0,w1,w2,w4,w138,w11],[4,11,12,14,15,10,16,8,23,19,41,57]),([w139,w8,w0,w137,w2,w11,w125],[10,14,15,23,6,7,41,28,43,40,13,35,0,58,56,59,66]),([w8,w158,w0,w1,w2,w132,w11],[4,11,14,15,16,18,31,19,7,26,8,10,12,40,13,0,58,85]),([w0,w1,w2,w4,w132,w187,w125],[3,10,11,20,16,31,64,130,58,57])]
noncomputable def stop_G6x16:=[([w186,w147,w0,w2,w4,w125],[2,10,11,14,13,35,12,5,17,1,7,61,57]),([w0,w1,w124,w4,w132,w11,w125],[2,3,4,11,12,14,15,20,6,7,58]),([w175,w0,w1,w2,w4,w132,w11],[4,7,11,12,14,15,8,10,13,16,57,60]),([w133,w1,w2,w4,w132,w11,w134],[4,11,14,2,12,42,10,15,41,8,13,26,16,28,58,57]),([w168,w72,w1,w2,w4,w11,w125],[7,10,11,12,13,14,15,28,2,20,26,59,57]),([w167,w0,w1,w2,w4,w132,w125],[4,11,12,14,15,26,16,13,9,10,28,57,91]),([w8,w0,w1,w2,w138,w11,w125],[4,7,41,31,14,10,15,28,11,13,12,16,6,0,58,56]),([w0,w1,w154,w4,w132,w11,w125],[2,3,10,11,12,14,15,20,13,16,28,57])]
noncomputable def stop_G6x17:=[([w0,w123,w1,w2,w4,w132,w125],[2,10,12,14,17,20,16,0,58,61,57]),([w0,w1,w2,w188,w11,w125],[4,6,18,41,16,20,12,81,39,90,85,59]),([w0,w1,w2,w4,w11,w189,w134],[4,6,11,14,3,12,15,13,18,21,10,16,2,7,39,8,56,58]),([w151,w0,w1,w2,w4,w132,w125],[2,10,12,14,17,16,7,9,13,4,0,58,56,57]),([w190,w0,w1,w2,w4,w11,w125],[10,11,13,14,15,49,22,21,9,28,4,57,58])]
noncomputable def stop_G6x18:=[([w139,w8,w133,w1,w2,w11,w125],[4,2,7,6,41,13,14,15,28,43,8,10,12,16,23,40,83,58]),([w191,w0,w155,w1,w2,w4,w11],[4,14,16,31,10,26,11,1,13,15,12,57,59,58]),([w192,w0,w1,w2,w4,w11,w125],[2,4,7,11,14,16,10,35,31,1,13,15,46,59,58]),([w193,w0,w2,w4,w132,w11,w125],[2,10,11,12,17,14,15,20,13,16,28,57])]
noncomputable def stop_G6x19:=[([w126,w0,w1,w124,w4,w11,w125],[2,6,7,14,8,4,15,21,11,58,0,62,75]),([w8,w0,w1,w124,w11,w125],[2,4,6,7,13,8,14,3,11,15,9,0,12,58]),([w8,w171,w0,w1,w2,w11,w125],[4,6,7,13,16,14,31,15,28,26,8,10,12,3,9,39,0,58,56,59]),([w0,w137,w1,w2,w4,w132,w134],[4,14,3,6,8,7,10,41,12,15,13,2,11,28,0,58]),([w8,w0,w148,w2,w132,w11,w125],[2,10,12,3,15,13,16,20,6,7,0,58]),([w168,w8,w0,w1,w2,w11,w125],[4,7,16,13,6,3,14,15,17,21,2,12,20,40,58,56,59])]
noncomputable def stop_G6x20:=[([w0,w153,w123,w1,w2,w4,w125],[2,10,12,17,20,5,16,21,1,6,0,61,64,59]),([w8,w72,w0,w148,w2,w11,w125],[10,13,12,15,7,11,2,16,9,6,0,59,58,85]),([w167,w158,w0,w1,w2,w4,w11],[4,11,15,22,30,10,2,7,28,26,13,39,19,57]),([w194,w0,w1,w2,w4,w157,w125],[2,10,14,18,20,21,3,15,11,6,12,59,57,112]),([w8,w158,w0,w137,w2,w11,w125],[10,12,15,19,6,11,31,18,40,3,8,0,59,66]),([w8,w158,w0,w148,w2,w11,w125],[4,6,12,15,19,9,11,31,16,59,85,66])]
noncomputable def stop_G6x21:=[([w72,w0,w1,w124,w4,w11,w125],[4,7,11,12,14,15,8,2,28,6,58]),([w186,w0,w1,w124,w4,w125],[2,4,11,14,13,3,6,9,12,7,58,57]),([w133,w1,w2,w4,w132,w161,w125],[10,11,14,20,16,17,12,2,15,8,26,57,58]),([w182,w0,w1,w2,w4,w132,w134],[4,14,3,11,13,15,7,21,6,8,2,10,12,41,9,16,28,57,105]),([w0,w1,w195,w2,w4,w11,w125],[7,10,12,13,11,14,15,18,16,4,57,58])]
noncomputable def stop_G6x22:=[([w196,w0,w1,w2,w4,w132,w11],[2,10,11,12,17,14,15,19,8,16,4,57]),([w126,w0,w124,w4,w11,w125],[2,8,14,9,21,3,11,12,4,15,38,0,57,58,75,62]),([w0,w148,w1,w124,w4,w11,w125],[2,3,4,6,14,13,9,15,7,12,11,0,58]),([w133,w0,w131,w1,w2,w11,w125],[4,7,8,11,2,6,10,12,0,58,59]),([w167,w0,w1,w2,w4,w11,w134],[4,11,14,7,12,10,15,28,39,13,26,57,91]),([w0,w159,w1,w2,w4,w157,w125],[2,3,7,8,10,14,20,15,12,48,6,11,0,59])]
noncomputable def stop_G6x23:=[([w147,w72,w0,w2,w4,w11,w125],[4,8,12,14,15,10,21,2,28,6,13,58]),([w147,w0,w2,w4,w132,w11,w125],[2,10,11,12,17,14,15,20,13,58,57]),([w197,w0,w1,w2,w4,w125],[4,8,11,14,13,5,12,28,1,10,58,57]),([w133,w165,w1,w2,w4,w125],[4,8,11,14,9,12,13,28,35,15,10,58,57]),([w198,w72,w1,w2,w4,w11,w125],[4,7,11,12,10,2,28,9,3,13,6,17,23,58,59,56]),([w199,w0,w1,w2,w4,w11],[4,7,8,11,14,22,10,15,57,59])]
noncomputable def stop_G6x24:=[([w147,w0,w124,w4,w11,w125],[2,4,6,8,11,14,12,21,10,15,13,34,0,57,72,58,62]),([w0,w155,w148,w1,w2,w4,w11],[4,14,16,31,13,9,12,28,26,10,35,0,59,91,58,56]),([w0,w1,w200,w2,w4,w11,w125],[2,3,4,7,10,28,11,12,35,9,13,58,59]),([w72,w0,w156,w2,w4,w11,w125],[7,10,13,11,12,14,15,2,6,0,58,91]),([w0,w137,w1,w2,w4,w157,w125],[2,3,6,7,8,10,20,14,15,12,11,0,59]),([w158,w0,w1,w2,w4,w11,w189],[4,6,11,12,14,15,8,16,10,19,13,3,57]),([w8,w0,w150,w2,w11,w125],[6,7,10,13,12,16,3,11,15,18,1,0,90,56,55])]
noncomputable def stop_G6x25:=[([w147,w0,w1,w124,w4,w11,w125],[2,4,6,7,14,8,15,21,58,0,62,72,57]),([w0,w1,w2,w4,w11,w201,w125],[3,4,6,11,14,18,21,15,20,10,12,41,59,57,104]),([w158,w0,w137,w1,w2,w4,w132],[4,6,8,14,12,15,16,10,31,7,11,19,26,3,13,0,57,58])]
noncomputable def stop_G6x26:=[([w0,w153,w1,w2,w4,w11,w125],[2,10,12,14,17,20,16,15,1,13,21,6,24,0,61,58]),([w8,w0,w123,w2,w125],[2,6,10,12,21,13,16,17,1,9,0,62,56,61,59]),([w0,w1,w2,w4,w11,w202,w125],[2,10,11,12,13,17,14,15,21,6,28,64]),([w203,w0,w1,w124,w4,w11,w125],[7,11,14,8,12,15,4,2,28,6,58]),([w0,w1,w2,w4,w132,w204,w125],[3,26,10,20,11,14,12,15,16,1,58]),([w143,w8,w158,w0,w1,w2,w11],[4,6,14,31,9,18,19,15,26,7,10,12,16,13,28,59,58,85]),([w171,w1,w2,w4,w11,w161,w125],[10,11,14,2,13,12,15,16,17,31,42,20,8,9,0,57,59]),([w168,w176,w1,w2,w4,w11,w125],[10,11,12,14,15,13,2,16,20,28,0,57,59])]
noncomputable def stop_G6x27:=[([w8,w32,w0,w2,w132,w11,w125],[10,12,15,13,2,11,17,16,21,20,6,7,0,58,56]),([w8,w0,w137,w2,w11,w125,w134],[4,12,6,11,15,3,18,10,8,2,7,39,0,59,81,56]),([w182,w0,w1,w2,w4,w157,w125],[2,10,14,18,21,3,20,15,11,13,6,12,59,57,106]),([w182,w158,w0,w1,w2,w4,w132],[4,14,6,8,11,15,19,31,26,7,10,12,3,9,13,16,57,58,124]),([w8,w0,w205,w2,w132,w11,w125],[2,4,12,3,15,48,7,6,0,58])]
noncomputable def stop_G6x28:=[([w32,w0,w1,w124,w4,w11,w125],[6,13,14,21,18,15,12,2,11,0,58,62,56]),([w0,w1,w154,w4,w11,w125],[4,6,7,8,11,14,31,12,10,15,16,26,13,57,0,78]),([w8,w133,w0,w1,w2,w132,w125],[4,2,16,6,7,13,14,15,12,20,0,58,59,64,85]),([w0,w155,w1,w2,w4,w132,w11],[10,11,14,31,7,12,13,15,28,26,20,35,58,59]),([w8,w0,w1,w2,w157,w125],[2,4,6,7,3,14,11,15,20,18,12,59,0,90,85])]
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BN (BL stop_G6x3) (BL stop_G6x4))) (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BN (BL stop_G6x7) (BL stop_G6x8)))) (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13))) (BN (BL stop_G6x14) (BL stop_G6x15)))) (BN (BN (BN (BN (BL stop_G6x16) (BN (BL stop_G6x17) (BL stop_G6x18))) (BL stop_G6x19)) (BN (BN (BL stop_G6x20) (BL stop_G6x21)) (BN (BL stop_G6x22) (BL stop_G6x23)))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BN (BL stop_G6x26) (BN (BL stop_G6x27) (BL stop_G6x28))))))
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
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LL stop_B stop_W stop_I5 stop_C6x2))) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18))) (LL stop_B stop_W stop_I5 stop_C6x19)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LN (LL stop_B stop_W stop_I5 stop_C6x26) (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28))))))
noncomputable def stop_G7x0:=[([w186,w133,w0,w1,w2,w4,w125],[4,11,14,8,13,6,16,12,5,28,10,58,7,9,0,57,62]),([w139,w72,w1,w2,w4,w11,w125],[4,11,14,12,7,15,10,16,28,2,3,35,41,23,8,26,0,91,94,95,57,58]),([w182,w144,w0,w1,w2,w4,w11,w125],[4,15,13,6,11,30,7,2,21,31,35,10,8,12,28,39,3,0,66,56,57,100]),([w169,w0,w1,w2,w4,w11,w125],[4,11,14,18,31,21,6,10,26,12,15,13,57,0,59,122,58,56]),([w182,w0,w1,w2,w4,w132,w125],[3,10,14,11,21,15,31,20,16,6,13,35,58,12,9,0,64,57,129]),([w206,w1,w2,w4,w11,w125],[2,4,8,11,14,16,12,10,15,28,23,58,13,52,57,60])]
noncomputable def stop_G7x1:=[([w0,w123,w1,w2,w4,w11,w125],[2,10,12,14,21,17,13,15,58,0,61,56,59,62,60]),([w0,w179,w1,w2,w4,w11,w125],[2,6,10,12,14,13,17,16,21,15,30,28,56,0,66,58,59,60]),([w139,w32,w0,w1,w2,w4,w11,w125],[6,10,14,15,12,13,16,21,7,17,23,11,3,4,32,0,59,66,56]),([w143,w72,w0,w1,w2,w4,w11,w125],[4,11,14,12,10,15,2,7,13,16,6,0,58,59,91]),([w186,w158,w0,w1,w2,w4,w11,w125],[4,11,14,12,15,13,16,31,10,19,1,5,28,57,59,60,125]),([w151,w0,w1,w2,w4,w11,w125],[2,7,10,12,14,13,17,9,18,58,0,56,57,59]),([w0,w1,w2,w4,w207,w11,w125],[3,7,10,11,14,12,15,31,20,16,49,13,58,57,59])]
noncomputable def stop_G7x2:=[([w175,w0,w1,w2,w4,w11,w125],[4,6,11,14,31,12,8,13,15,16,10,18,26,7,40,57,0,79,58,56,60,59]),([w0,w1,w2,w4,w11,w208,w125],[2,3,4,11,14,16,12,7,13,15,10,58,57,59]),([w72,w0,w155,w1,w2,w4,w11,w125],[4,11,14,12,15,13,16,2,10,35,28,1,46,26,59,57,58,91]),([w167,w0,w1,w2,w4,w11,w125],[4,7,11,14,26,12,10,15,9,28,31,13,35,0,39,98,57,59,99,56,91,92])]
noncomputable def stop_G7x3:=[([w147,w133,w0,w2,w4,w11,w125],[4,8,14,21,11,2,6,12,10,15,13,34,35,0,57,71,58,62,63,73]),([w0,w1,w2,w4,w132,w11,w134],[10,11,14,3,16,20,12,7,15,18,13,41,0,2,39,28,60,108,58,109,57,59]),([w0,w1,w2,w4,w157,w11,w125],[2,3,4,7,11,14,12,15,20,18,10,0,59,110,60,111,57,56]),([w158,w0,w1,w2,w4,w132,w11],[10,11,14,12,15,16,18,31,7,20,26,13,0,40,125,57,58,126,60,59]),([w0,w1,w2,w4,w11,w189,w125],[3,6,10,11,14,12,15,31,20,16,21,13,58,0,57,59])]
noncomputable def stop_G7x4:=[([w209,w0,w1,w2,w4,w11,w125],[2,7,10,11,14,12,13,17,15,16,58,59,61,57]),([w196,w0,w1,w2,w4,w11,w125],[2,10,11,14,16,12,17,19,15,8,57,56,0,59]),([w72,w133,w0,w1,w2,w4,w11,w125],[4,7,11,14,8,12,10,15,28,0,58,59]),([w72,w144,w0,w1,w2,w4,w11,w125],[4,11,14,22,7,15,10,13,28,16,2,35,46,6,26,0,59,58,91]),([w139,w8,w0,w1,w2,w11,w125],[4,6,16,11,14,15,23,7,41,28,43,10,0,40,115,85,59,58,114,66,56]),([w0,w137,w1,w2,w4,w132,w125],[2,3,10,14,20,6,7,12,15,13,35,58,11,0,64])]
noncomputable def stop_G7x5:=[([w32,w133,w0,w1,w2,w4,w11,w125],[10,14,21,18,13,12,15,6,2,11,16,4,0,58,56,62]),([w32,w144,w0,w1,w2,w4,w11,w125],[6,10,14,13,12,15,16,21,7,2,9,11,17,4,29,31,0,59,56,58]),([w143,w32,w0,w1,w2,w4,w11,w125],[10,14,13,12,15,17,6,21,7,26,9,11,16,4,0,58,56,60]),([w133,w0,w1,w124,w4,w11,w125],[7,8,11,14,4,2,6,12,10,15,13,0,34,9,57,58,74,62]),([w72,w0,w1,w2,w4,w11,w125,w210],[4,11,12,14,15,10,2,16,28,46,3,6,0,91,59]),([w139,w72,w0,w1,w2,w4,w11,w125],[4,11,12,14,15,10,28,16,23,2,13,3,0,57,59]),([w183,w0,w1,w2,w4,w11,w125],[4,6,7,11,14,12,9,13,15,26,28,10,47,8,57,0,58,137,60,56,98]),([w206,w0,w1,w2,w4,w11,w125],[4,8,11,14,16,12,15,28,23,10,58,57])]
noncomputable def stop_G7x6:=[([w8,w133,w0,w1,w2,w11,w125],[4,7,8,14,11,2,6,13,15,10,0,58,12,59,85,56,62]),([w0,w1,w2,w4,w11,w211],[3,4,6,7,8,11,14,12,26,10,15,16,13,19,58,57]),([w0,w155,w1,w2,w4,w11,w125],[4,11,14,16,31,28,13,12,5,35,26,10,1,15,0,39,92,59,57,93,91,58,56]),([w144,w0,w1,w2,w4,w11,w212,w125],[4,11,14,12,13,15,9,2,7,28,26,10,22,30,8,39,3,0,57]),([w8,w144,w0,w1,w2,w11,w125],[4,6,13,11,14,16,2,7,15,9,47,28,30,10,0,39,66,59,85,58,97,56]),([w143,w8,w0,w1,w2,w11,w125],[4,26,11,14,6,7,13,15,9,10,58,12,16,0,85,56,59])]
noncomputable def stop_G7x7:=[([w133,w1,w2,w4,w11,w125,w134],[4,11,14,6,18,2,17,10,12,13,15,42,7,57,26,39,0,80,58,59]),([w133,w0,w1,w2,w4,w132,w11,w125],[10,11,14,12,15,13,2,7,20,0,16,58,57,60,59,86]),([w144,w0,w1,w2,w4,w11,w60,w125],[4,11,14,13,16,7,22,9,5,26,1,2,3,6,10,34,0,59,58]),([w139,w0,w1,w2,w4,w11,w60,w125],[4,11,14,12,5,13,16,9,7,3,1,23,6,10,26,45,0,59]),([w144,w0,w1,w2,w4,w132,w11,w125],[10,11,14,12,13,15,2,16,20,22,30,28,0,57,60,58,59])]
noncomputable def stop_G7x8:=[([w147,w133,w0,w1,w2,w4,w11,w125],[4,7,14,8,2,6,10,15,21,13,35,0,58,62,71,57]),([w133,w0,w148,w1,w2,w4,w11,w125],[4,14,2,6,7,12,13,15,18,10,0,16,58,57,56,62]),([w162,w144,w0,w1,w2,w4,w11,w125],[4,6,14,2,7,9,13,30,22,10,16,39,17,18,0,66,57]),([w144,w0,w137,w1,w2,w4,w11,w125],[4,14,2,7,6,12,10,15,13,28,47,35,8,11,39,3,0,58,56,66]),([w144,w0,w148,w1,w2,w4,w11,w125],[4,6,14,13,9,2,30,12,16,10,18,0,57,66,60,56]),([w139,w0,w137,w1,w2,w4,w11,w125],[4,14,15,12,6,7,41,10,28,23,3,8,11,40,2,13,35,0,58,56,115]),([w139,w182,w0,w1,w2,w4,w11,w125],[4,14,15,11,6,23,7,41,21,10,8,12,28,40,2,13,35,0,58,115,57,56,119])]
noncomputable def stop_G7x9:=[([w133,w0,w1,w2,w4,w60,w125],[4,7,8,11,14,13,36,6,12,5,10,58,2,57,0,62]),([w0,w1,w2,w4,w11,w211,w125],[3,4,11,14,16,12,26,15,19,10,58,57]),([w8,w0,w1,w2,w11,w125,w134],[4,6,11,14,3,18,16,15,10,41,0,59,2,7,12,39,90,85,58,56]),([w171,w0,w1,w2,w4,w132,w11,w125],[10,11,14,12,15,13,2,20,7,16,0,3,28,57,58,132,59]),([w168,w0,w1,w2,w4,w132,w11,w125],[10,11,12,14,15,13,3,7,16,20,2,28,0,57,58,60,59])]
noncomputable def stop_G7x10:=[([w213,w0,w1,w2,w4,w132,w11,w125],[10,14,15,11,13,2,17,1,7,16,20,12,0,57,58,59,60]),([w32,w0,w1,w2,w4,w132,w11,w125],[10,14,15,12,13,2,17,16,21,20,6,11,0,64,58]),([w72,w133,w0,w1,w2,w4,w125],[4,8,11,14,28,12,15,16,10,36,9,59,57,58]),([w139,w133,w1,w2,w4,w11,w125],[4,11,14,2,7,6,41,12,10,15,42,28,13,23,8,16,40,57,0,58,84,83]),([w158,w144,w0,w1,w2,w4,w11],[4,11,14,9,22,8,15,13,10,19,57,59,0,60]),([w182,w0,w1,w2,w4,w11,w125,w134],[4,14,13,6,11,15,3,18,10,2,7,12,41,39,0,59,58,57,56,103]),([w0,w205,w1,w2,w4,w132,w11,w125],[2,3,10,14,15,12,48,16,7,11,13,6,0,58,64]),([w214,w0,w1,w2,w4,w132,w11,w125],[3,10,20,16,7,31,11,12,13,6,58,134,64])]
noncomputable def stop_G7x11:=[([w0,w1,w2,w4,w163,w125],[2,6,10,11,14,21,12,13,17,15,16,58,0,59,56]),([w0,w1,w2,w4,w157,w125],[2,3,6,7,10,11,14,20,12,15,18,59,0,110,60,111,57])]
noncomputable def stop_G7x12:=[([w8,w32,w0,w2,w11,w125],[6,10,13,12,21,15,2,11,16,17,0,56,55,58,59]),([w0,w166,w1,w2,w4,w11,w125],[6,10,11,14,7,12,13,15,16,31,58,0,59,56,60]),([w0,w215,w1,w2,w4,w11,w125],[7,10,11,14,12,15,13,49,4,57,3,59])]
noncomputable def stop_G7x13:=[([w72,w1,w2,w4,w11,w125,w134],[4,11,14,2,8,16,10,12,15,90,7,39,91,0,58,59,57]),([w176,w0,w1,w2,w4,w132,w11,w125],[10,11,12,14,15,20,2,13,7,16,3,51,8,26,0,57,59]),([w0,w216,w1,w2,w4,w11,w125],[4,7,8,11,14,12,10,15,57,2,59]),([w0,w156,w2,w4,w11,w125],[2,6,7,10,13,11,14,12,9,15,50,56,57,0,60,138,58]),([w0,w165,w1,w2,w4,w11,w125],[4,8,11,14,16,12,15,28,10,58,52,6,0,59,91,92]),([w165,w1,w2,w4,w11,w125],[2,4,8,11,14,16,12,10,15,13,28,58,52,0,91,59])]
noncomputable def stop_G7x14:=[([w72,w0,w1,w2,w4,w11,w125],[4,7,11,14,12,15,10,2,28,16,13,58,0,59,57]),([w158,w0,w1,w2,w4,w11,w125],[4,11,14,16,12,15,2,8,19,10,57,7,59,0,60]),([w217,w0,w1,w2,w4,w125],[3,4,6,11,14,18,12,9,15,28,10,58,7,60,59])]
noncomputable def stop_G7x15:=[([w0,w123,w1,w2,w4,w125],[2,6,10,12,21,17,9,13,16,56,0,62,61,63,59]),([w0,w137,w1,w2,w4,w11,w125,w134],[4,14,3,18,6,12,10,15,8,41,2,7,11,39,0,59,58,56]),([w0,w218,w2,w4,w11,w125],[2,3,7,10,13,11,14,12,15,18,56,57,107,60,59]),([w143,w158,w0,w1,w2,w4,w11],[4,11,14,6,9,31,10,12,18,26,7,8,15,13,19,28,57,0,58,125,60,127]),([w0,w1,w150,w2,w4,w11,w125],[6,7,10,12,14,13,3,16,15,18,90,0,56,58,60]),([w0,w1,w2,w4,w132,w11,w161,w125],[10,11,14,12,13,15,3,7,16,20,1,2,51,8,0,58,60,57,132,59])]
noncomputable def stop_G7x16:=[([w133,w0,w185,w2,w4,w11,w125],[4,7,8,14,11,2,12,10,15,13,58,16,57,0,56,70]),([w147,w0,w2,w4,w11,w125],[2,7,10,11,14,35,8,12,13,17,15,56,0,57,73,58]),([w72,w0,w1,w2,w4,w132,w11,w125],[10,11,12,14,15,13,2,7,20,0,58,57,59,60]),([w158,w0,w1,w2,w4,w132,w11,w125],[10,11,12,14,15,20,16,31,13,18,7,57,59,60])]
noncomputable def stop_G7x17:=[([w219,w0,w1,w2,w4,w11,w125],[8,10,11,14,35,21,13,15,1,58,57,0,56]),([w198,w0,w1,w2,w4,w11,w125],[7,10,12,14,16,11,3,15,23,18,13,57,0,56,58]),([w220,w0,w1,w2,w4,w11,w125],[10,11,14,49,9,13,22,21,31,15,47,57,56,0,58])]
noncomputable def stop_G7x18:=[([w8,w72,w0,w1,w2,w11,w125],[4,7,11,14,15,2,16,13,28,10,35,58,12,6,0,59,56,85]),([w72,w0,w148,w1,w2,w4,w11,w125],[4,14,2,35,7,12,10,13,9,11,6,0,58,59,56,60]),([w8,w158,w0,w1,w2,w11,w125],[4,6,16,11,14,15,19,31,18,26,10,0,90,12,40,59,66,85,58,56]),([w158,w0,w137,w1,w2,w4,w11,w125],[4,14,15,12,6,18,31,10,8,19,26,11,40,3,7,0,59,57,58,56]),([w158,w0,w148,w1,w2,w4,w11,w125],[4,6,14,9,15,19,12,31,16,10,7,0,57,59,60]),([w0,w148,w1,w2,w4,w132,w11,w125],[2,3,10,14,15,12,13,16,20,0,58,60,64])]
noncomputable def stop_G7x19:=[([w191,w72,w0,w1,w2,w4,w11,w125],[4,14,15,10,2,7,11,16,35,1,31,13,12,6,0,59,58,60]),([w167,w144,w0,w1,w2,w4,w11,w125],[4,11,15,22,7,30,2,10,28,13,26,9,39,0,57,58,91]),([w182,w158,w0,w1,w2,w4,w11,w125],[4,14,15,11,6,19,31,18,26,10,12,40,3,7,0,59,57,58,56,123])]
noncomputable def stop_G7x20:=[([w133,w0,w1,w2,w4,w132,w125],[10,11,14,2,16,6,7,12,20,15,13,0,57,45,58,60,64,86,87]),([w221,w0,w1,w2,w4,w132,w125],[10,11,14,12,3,26,15,20,16,13,58,2,9,57,0,60]),([w176,w0,w1,w2,w4,w11,w125],[4,11,14,12,2,7,8,15,16,10,20,26,28,3,90,0,59,57,91]),([w144,w0,w1,w2,w4,w11,w134],[4,11,14,9,13,22,7,8,28,15,10,57,2,0,59,60]),([w8,w0,w137,w2,w11,w125],[2,7,10,13,12,15,3,8,6,35,58,0,16,56]),([w8,w0,w148,w2,w11,w125],[2,6,10,13,12,15,3,7,11,16,9,18,0,56,55,58,85]),([w0,w1,w2,w4,w11,w161,w125],[7,8,10,11,14,16,13,3,12,15,9,41,20,2,45,90,0,58,60,56]),([w222,w0,w1,w2,w4,w11,w125],[4,6,8,11,14,12,15,10,16,28,13,58,60])]
noncomputable def stop_G7x21:=[([w133,w0,w1,w2,w177,w11,w125],[4,7,8,11,14,2,12,10,15,13,58,9,57,0,56,63]),([w186,w144,w0,w1,w2,w4,w11,w125],[4,11,14,13,22,16,30,2,10,12,15,7,8,0,57,60,58,92]),([w8,w0,w1,w2,w132,w11,w125],[2,4,3,14,11,15,7,16,13,20,0,58,12,85,59,56])]
noncomputable def stop_G7x22:=[([w0,w1,w124,w4,w11,w125],[2,3,4,6,7,8,11,14,9,12,10,15,13,0,58,57,74]),([w171,w0,w1,w2,w4,w11,w125],[4,11,14,6,7,31,12,10,15,16,13,28,26,8,3,9,39,57,0,77,58,56]),([w0,w1,w2,w4,w11,w223],[4,6,7,8,11,14,9,12,13,15,10,58,60]),([w221,w72,w0,w1,w2,w4,w125],[4,8,11,14,12,15,28,10,16,9,59,3,2,57,0]),([w0,w1,w2,w4,w138,w11,w125],[4,7,11,14,41,31,12,10,15,28,16,23,0,60,116,117,57,58,56]),([w139,w158,w0,w1,w2,w4,w11],[4,11,14,16,12,15,23,8,10,19,57,41,2,59,0]),([w168,w0,w1,w2,w4,w11,w125],[7,10,11,14,16,12,13,33,15,3,28,41,20,2,40,57,0,58,60,56,133]),([w224,w0,w1,w2,w4,w11,w125],[4,6,7,8,11,15,9,13,22,30,10,58,60])]
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BN (BL stop_G7x6) (BL stop_G7x7))) (BL stop_G7x8))) (BN (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BN (BL stop_G7x12) (BL stop_G7x13)))) (BN (BL stop_G7x14) (BL stop_G7x15))) (BN (BN (BL stop_G7x16) (BN (BL stop_G7x17) (BL stop_G7x18))) (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BN (BL stop_G7x21) (BL stop_G7x22))))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7))) (LL stop_B stop_W stop_I6 stop_C7x8))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)))) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22))))))
noncomputable def stop_G8x0:=[([w133,w0,w1,w2,w4,w11,w125],[4,7,8,11,14,2,6,12,10,15,0,13,58,16,34,57,67,68,56,60,62,55,69]),([w221,w0,w1,w2,w4,w11,w125],[4,7,11,14,12,8,15,13,6,3,26,10,58,0,16,46,57,67,60]),([w144,w0,w1,w2,w4,w11,w125],[4,6,11,14,9,13,7,22,2,28,15,10,0,30,12,16,26,57,8,39,97,96,66,60,58,56]),([w139,w0,w1,w2,w4,w11,w125],[4,6,11,14,12,15,16,7,41,23,10,28,0,60,8,40,113,114,115,57,96,58,56]),([w143,w0,w1,w2,w4,w11,w125],[2,4,11,14,6,7,10,12,9,15,13,26,0,58,52,60,135,136,57,131,55,56,69]),([w186,w0,w1,w2,w4,w11,w125],[2,4,11,14,8,16,13,12,5,10,28,1,58,0,15,52,60,131])]
noncomputable def stop_G8x1:=[([w0,w1,w2,w4,w11,w60,w125],[4,7,11,14,3,10,12,16,26,5,9,13,1,58,0,2,6,34,59,60]),([w8,w0,w1,w2,w11,w125],[2,4,6,7,13,16,3,8,14,11,15,10,0,55,12,69,58]),([w182,w0,w1,w2,w4,w11,w125],[3,8,10,14,13,11,15,21,31,6,58,0,12,35,56,55,60,128]),([w191,w0,w1,w2,w4,w11,w125],[3,10,14,16,13,11,15,31,7,22,49,56,12,0,55,57,58,60]),([w0,w1,w2,w4,w132,w11,w125],[2,3,10,11,14,12,15,20,16,7,0,13,58,51,131,60,132,56])]
noncomputable def stop_G8x2:=[([w72,w0,w1,w2,w4,w11,w125],[4,7,11,14,12,8,10,15,2,16,13,0,28,35,58,46,59,88,89,56,60,67]),([w158,w0,w1,w2,w4,w11,w125],[4,6,11,14,12,15,16,13,18,31,10,26,19,0,59,40,120,121,57,60,58,56,96]),([w0,w137,w1,w2,w4,w11,w125],[2,3,7,8,10,14,13,12,15,6,58,0,11,35,56,55]),([w0,w148,w1,w2,w4,w11,w125],[2,3,6,10,14,13,9,7,12,15,18,0,56,16,55,58,60]),([w0,w1,w2,w4,w11,w125,w225],[2,4,11,14,12,15,10,8,6,9,13,28,58,7,16,51,0,60])]
noncomputable def stop_G8x3:=[([w213,w0,w1,w2,w4,w11,w125],[7,8,10,14,16,13,11,15,2,17,1,56,12,0,55,57,58,59,60]),([w32,w0,w1,w2,w4,w11,w125],[6,10,14,21,13,12,15,2,17,16,0,56,11,55,58,59,60]),([w0,w1,w2,w4,w11,w125,w134],[4,6,11,14,3,18,12,10,15,16,41,0,60,2,7,39,101,59,102,55,57,58,56,69])]
noncomputable def stop_D8 : BTree StP := (BN (BL stop_G8x0) (BN (BN (BL stop_G8x1) (BL stop_G8x2)) (BL stop_G8x3)))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)) (LL stop_B stop_W stop_I7 stop_C8x3)))
noncomputable def stop_G9x0:=[([w0,w1,w2,w4,w11,w125],[2,3,4,6,7,8,11,14,12,10,15,16,0,13,53,54,55])]
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)


def target (x : Fin 6 → Bool) : Bool := (12371106753033864461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 228206640181755652814931887837061383437
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨3, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨3, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129685__k12

theorem PEqualNP.Outside.V_meta_129685__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12371106753033864461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12371106753033864461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129685__k12.Main.upper, PEqualNP.Outside.V_meta_129685__k12.LB.lower⟩
