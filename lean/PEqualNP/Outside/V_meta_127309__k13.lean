import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127309__k13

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
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffff000000000000ffff000000000000
def w6:=0xffffffff00000000ffffffff00000000
def w7:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w8:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w9:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w10:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w11:=0xaaaa0000aaaa0000aaaa0000aaaa
def w12:=0xff000000ff000000ff000000ff000000
def w13:=0xffffffaaffaaffaaffffffaaffaaffaa
def w14:=0x55505550555055505550555055505550
def w15:=0xfafafafafafafafafafafafafafafafa
def w16:=0xffffaaaa0000aaaaffffaaaa0000aaaa
def w17:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w18:=0xffffff00ff00ff00ffffff00ff00ff00
def w19:=0xffff000000000000ffff0000
def w20:=0xf000f000f000f000f000f000f000f000
def w21:=0xff00aa00aa00aa00ff00aa00aa00aa
def w22:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w23:=0xfff05550fff05550fff05550fff05550
def w24:=0xffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
def w25:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w26:=0xfff00000fff00000fff00000fff00000
def w27:=0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a
def w28:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w29:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w30:=0xcccccccccccc0000cccccccccccc
def w31:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w32:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w33:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w34:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w35:=0xfff0aaa0aaa0aaa0fff0aaa0aaa0aaa0
def w36:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w37:=0xfff0fff0fff00000fff0fff0fff0
def w38:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w39:=0xf000f000f000f000f000f000f000f0
def w40:=0x22222222222222222222222222222222
def w41:=0x5550fff05550fff05550fff05550fff0
def w42:=0x55550000555500005555000055550000
def w43:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w44:=0x33003300330033003300330033003300
def w45:=0x44444444444444444444444444444444
def w46:=0x50505050505050505050505050505050
def w47:=0x55555500550055005555550055005500
def w48:=0xf0f00000f0f00000f0f00000f0f00000
def w49:=0xffccffccffccffccffccffccffccffcc
def w50:=0xfff0fff000000000fff0fff000000000
def w51:=0xfffffafafafafafafffffafafafafafa
def w52:=0xfff00000fff00000fff00000fff0
def w53:=0xffff000000000000ffff00000000
def w54:=0xff000000ff000000ff000000ff0000
def w55:=0xff00aa000000aa00ff00aa000000aa
def w56:=0x55555555000000005555555500000000
def w57:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w58:=0xaaaaaaaa00000000aaaaaaaa00000000
def w59:=0xeaeac0c0eaeac0c0eaeac0c0eaeac0c0
def w60:=0xeecceecceecceecceecceecceecceecc
def w61:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w62:=0xff0fff0aff0aff0aff0fff0aff0aff0a
def w63:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w64:=0xffaaffaaff00ff00ffaaffaaff00ff00
def w65:=0xfff0aaa00000aaa0fff0aaa00000aaa0
def w66:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w67:=0xfffafffafffafffafffafffafffafffa
def w68:=0xffff555500000000ffff555500000000
def w69:=0xffffaaaa00000000ffffaaaa00000000
def w70:=0xff000000ff000000ff000000ff00
def w71:=0xff00ff0000000000ff00ff00000000
def w72:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w73:=0xf000f000f000f000f000f000f000f00
def w74:=0xf0f00000f0f00000f0f00000f0f0000
def w75:=0xfff00000fff00000fff00000fff0000
def w76:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w77:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w78:=0xffff555055505550ffff555055505550
def w79:=0xfffffff0fff0fff0fffffff0fff0fff0
def w80:=0x5550555055500000555055505550
def w81:=0xfafafafafafa0000fafafafafafa
def w82:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w83:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w84:=0xff00aa00ff00aa00ff00aa00ff00aa
def w85:=0xff00fa00fa00fa00ff00fa00fa00fa
def w86:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w87:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a
def w88:=0xf0f0a0a00000a0a0f0f0a0a00000a0a
def w89:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w90:=0xf0f0f000f000f000f0f0f000f000f00
def w91:=0xf0f0f0f000000000f0f0f0f00000000
def w92:=0x30303030303030303030303030303030
def w93:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w94:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w95:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w96:=0xaaaf0000aaaf0000aaaf0000aaaf0000
def w97:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w98:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w99:=0xafafafaaafaaafaaafafafaaafaaafaa
def w100:=0xd5d5d5c0d5c0d5c0d5d5d5c0d5c0d5c0
def w101:=0xfaaaf000faaaf000faaaf000faaaf000
def w102:=0xfeeefeeefeeefeeefeeefeeefeeefeee
def w103:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w104:=0xfffafafafffafafafffafafafffafafa
def w105:=0xffff000f00000000ffff000f00000000
def w106:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w107:=0xffffff0000000000ffffff0000000000
def w108:=0xffffff00ffffff00ffffff00ffffff00
def w109:=0xffffffaaff00ffaaffffffaaff00ffaa
def w110:=0x5550fff0555000005550fff05550
def w111:=0xf0f00000f0f00000f0f00000f0f0
def w112:=0xffaa0000ffaa0000ffaa0000ffaa
def w113:=0x220022002200220022002200220022
def w114:=0xaf00aa00af00aa00af00aa00af00aa
def w115:=0xaf00af00aa00aa00af00af00aa00aa
def w116:=0xff00f000ff00f000ff00f000ff00f0
def w117:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w118:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w119:=0x22002200220022002200220022002200
def w120:=0x33330000333300003333000033330000
def w121:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w122:=0x55005500550055005500550055005500
def w123:=0x55055500550555005505550055055500
def w124:=0x55055505550055005505550555005500
def w125:=0x55505050555050505550505055505050
def w126:=0x55505550fff0fff055505550fff0fff0
def w127:=0x55555550555055505555555055505550
def w128:=0x70707070707070707070707070707070
def w129:=0x88888888888888888888888888888888
def w130:=0xaaafaaaf00000000aaafaaaf00000000
def w131:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w132:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w133:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w134:=0xcceecceecceecceecceecceecceeccee
def w135:=0xcececececececececececececececece
def w136:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w137:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w138:=0xe4ece4ece4ece4ece4ece4ece4ece4ec
def w139:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w140:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w141:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w142:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w143:=0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0
def w144:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w145:=0xf300f300f300f300f300f300f300f300
def w146:=0xf5550000f5550000f5550000f5550000
def w147:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w148:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w149:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w150:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w151:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w152:=0xfefefefefefefefefefefefefefefefe
def w153:=0xff0aaa0aff0aaa0aff0aaa0aff0aaa0a
def w154:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w155:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w156:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w157:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w158:=0xff0fff0fff00ff00ff0fff0fff00ff00
def w159:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w160:=0xff550000ff550000ff550000ff550000
def w161:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w162:=0xffaa00aaffaa00aaffaa00aaffaa00aa
def w163:=0xffccccccffccccccffccccccffcccccc
def w164:=0xfff000f0fff000f0fff000f0fff000f0
def w165:=0xffff00fa00fa00faffff00fa00fa00fa
def w166:=0xffff5550fff05550ffff5550fff05550
def w167:=0xffffccccffffccccffffccccffffcccc
def w168:=0xfffff000fffff000fffff000fffff000
def w169:=0xfffff0f000000000fffff0f000000000
def w170:=0xfffffafaf0f0fafafffffafaf0f0fafa
def s1_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w2,w8],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w2,w8,w0],[1,6,3,2,5]),([w86,w2,w3],[1,4,0]),([w92,w2,w0],[1,6,0]),([w2,w8],[1,8,2,3]),([w2,w8,w3],[1,4,7,5,2])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w3,w0],[1,2,5,4,6,3,7,0])]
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
noncomputable def s2_G1x0:=[([w135,w0],[1,3]),([w3,w144],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w31,w3,w0],[2,3,1,5,0]),([w3,w0,w15],[2,3,4]),([w3,w32,w0],[4,5,2]),([w40,w3,w0],[4,5,3,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w3,w0],[1,2,6,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,10,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (2,1)) (RL (2,0))) (RL (5,6))) (RN (RL (3,6)) (RL (5,1)))) (RN (RN (RN (RL (4,1)) (RL (7,6))) (RL (2,6))) (RN (RL (3,1)) (RL (4,6))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w128,w3],[1,3,2]),([w121,w0],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w22,w3,w0],[1,5,7,3,2,0]),([w46,w3,w0],[1,8,2]),([w129,w3,w0],[2,4,3,5,1,0]),([w45,w3,w0],[2,6,1])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w2,w3,w0],[9,10,6,7,4,8,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,9,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w32,w0],[1,3])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w32,w0],[1,3,2,5]),([w3,w32,w0],[2,6,4]),([w2,w32,w0],[2,5,1]),([w40,w3,w0],[6,2,1,3,0]),([w45,w2,w0],[4,7,1,3,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w2,w3,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x1bec1bec1bec1bec1bec1bec1bec1bec
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x33333333333333333333333333333333,4,[3,0,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,mkSlice (w:=1) s5_B s2_B s2_L rfl,mkSlice (w:=0) s5_B s3_B s3_L rfl,mkSlice (w:=4) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,2)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[])) (RL (3,[(2,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RN (RL (2,[])) (RL (2,[(0,0,2)])))))
def s5_t : Tabs := (9,24,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (11,15)) (RL (2,10))) (RL (9,1))) (RN (RN (RL (8,10)) (RL (11,1))) (RL (7,15)))) (RN (RN (RN (RL (5,1)) (RL (9,0))) (RL (3,1))) (RN (RN (RL (2,0)) (RL (7,10))) (RL (8,1))))) (RN (RN (RN (RN (RL (5,4)) (RL (6,4))) (RL (2,1))) (RN (RN (RL (8,0)) (RL (2,4))) (RL (7,13)))) (RN (RN (RN (RL (11,10)) (RL (12,4))) (RL (6,10))) (RN (RN (RL (12,13)) (RL (12,14))) (RL (9,13)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w25,w138,w1],[1,10,9])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w22,w95,w3,w1],[10,1,2,4,5,25]),([w22,w25,w60,w1],[2,1,5,14,25,30]),([w93,w22,w25,w1],[2,1,10,5,4,9,0]),([w94,w22,w3,w1],[7,6,13,1,10,3,28,26,25])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w25,w2,w60,w0,w1],[3,1,7,2,6,4,14,10,15,5,27,0]),([w31,w44,w2,w3,w1],[16,2,1,8,3,11,4,5,6,7,12,21]),([w38,w25,w3,w0,w1],[7,1,3,5,25,10,2,4,8])]
noncomputable def s5_G4x1:=[([w119,w2,w3,w0,w1],[1,7,2,4,3,5,8,9,29,28,26]),([w113,w2,w3,w0,w1],[1,3,4,7,8,6,2,11,9,19,5]),([w2,w60,w0,w1],[2,4,7,3,6,14,1,29,26,27]),([w2,w3,w60,w0,w1],[2,4,3,1,6,13,7]),([w2,w3,w134,w0,w1],[4,6,13,8,1,3,7,28,26]),([w95,w2,w3,w0,w1],[7,6,1,3,29,4,2,0]),([w94,w2,w3,w0,w1],[11,1,6,5,8,3,2,19,25,28,26,27,0]),([w40,w25,w3,w0,w1],[1,3,2,5,4,6,15,7,27,25]),([w22,w2,w3,w1,w49],[1,3,4,5,12,2,29,14,7,6,0]),([w31,w2,w3,w1,w49],[1,3,2,8,5,4,14,12,7,6,29]),([w93,w25,w2,w0,w1],[1,7,3,2,6,29,22,8,9,15,0])]
noncomputable def s5_G4x2:=[([w2,w3,w136,w0,w1],[7,2,4,1,3,5,6])]
noncomputable def s5_G4x3:=[([w31,w40,w3,w1],[4,3,6,9,7,2,5,8,23,31,25]),([w22,w25,w3,w1],[2,1,10,4,6,5,32,12,30,25,0]),([w2,w3,w0,w1,w159],[7,4,1,5,3,8,15,9,6,27,25,28,26]),([w44,w22,w2,w3,w1],[16,4,1,12,11,13,5,6,2,10,21,25,0]),([w44,w2,w0,w1,w49],[2,1,8,3,16,27,4])]
noncomputable def s5_D4:=(BN (BL []) (BN (BN (BL []) (BN (BN (BL s5_G4x0) (BL s5_G4x1)) (BL s5_G4x2))) (BL s5_G4x3)))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN levelEmpty (LN (LN levelEmpty (LN (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LL s5_B s5_W s5_I3 s5_C4x1)) (LL s5_B s5_W s5_I3 s5_C4x2))) (LL s5_B s5_W s5_I3 s5_C4x3)))
noncomputable def s5_G5x0:=[([w40,w2,w3,w0,w1],[1,6,3,9,4,7,27,25,31,5,28,0]),([w22,w2,w3,w1],[7,6,25,1,3,28,5,4,12,30,26,0]),([w31,w2,w3,w1],[11,5,6,25,26,1,3,2,12,8,33,28,0]),([w25,w2,w3,w0,w1],[7,3,1,2,6,25,5,18,17,20,4,27,32,26,0]),([w38,w2,w3,w0,w1],[7,1,3,11,8,6,4,25,5,18,17,20,2,27,28,26,0]),([w2,w3,w0,w1,w49],[4,2,1,3,5,17,13,27,29,24,7,28,26,0]),([w44,w2,w3,w0,w1],[2,1,4,16,17,11,13,8,18,27,3,5,25,28,26,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w2,w3,w0,w1],[2,4,7,6,13,1,3,25,26,5,28,27,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (5,6)) (RL (2,6)))) (RN (RN (RL (2,0)) (RL (7,6))) (RL (4,6)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w45,w15],[1,3,2]),([w46,w32],[1,3,5])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w2,w3,w15],[2,4,3,1,0]),([w46,w2,w3],[2,4,6,1,0]),([w2,w32,w0],[5,1,3,4,2,0]),([w45,w2,w0],[5,3,2,4,1,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w2,w3,w0],[1,6,2,5,4,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x3de03de03de03de03de03de03de03de
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s7_t : Tabs := (3,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (7,5))) (RN (RL (4,5)) (RL (4,12)))) (RN (RN (RL (2,0)) (RL (8,10))) (RN (RL (3,10)) (RL (8,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0:=[([w2,w3,w0,w1],[1,2,7,9,10,11,5,3,8,4,6])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s1_B s1_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x3fe03fe03fe03fe03fe03fe03fe03fe
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s4_B s4_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x1eee1eee1eee1eee1eee1eee1eee1eee
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s1_B s1_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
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
noncomputable def s11_G2x0:=[([w2,w3,w0],[1,2,4,3])]
noncomputable def s11_D2:=(BL s11_G2x0)
theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 63 (rfl)
def s12_T : Nat := 0x3defede03defede03defede03defede
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,8,24)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,7,[3,0,4,2]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xf000f000f000f000f000f000f000f00,4,[0,1,4]),(0xff000000ff000000ff000000ff,4,[1,0,2]),(0x5050505050505050505050505050505,4,[1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0x55550000555500005555000055550000,4,[1,2,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s5_B s5_L rfl,mkSlice (w:=16) s12_B s7_B s7_L rfl,mkSlice (w:=8) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s6_B s6_L rfl,mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,mkSlice (w:=8) s12_B s9_B s9_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=8) s12_B s4_B s4_L rfl,mkSlice (w:=16) s12_B s4_B s4_L rfl,mkSlice (w:=16) s12_B s2_B s2_L rfl,mkSlice (w:=5) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,3)]))) (RN (RL (0,[(0,0,3),(0,0,2)])) (RL (0,[(0,0,2),(0,0,3),(3,5,1)])))) (RN (RN (RL (6,[])) (RL (0,[(1,1,3)]))) (RN (RL (0,[(1,0,3),(0,4,2)])) (RL (0,[(3,1,2)]))))) (RN (RN (RN (RL (9,[])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(0,0,2),(2,1,4)])) (RL (0,[])))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,1)]))) (RL (0,[(3,0,3),(3,4,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,2,3)]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(3,0,1),(3,4,2)])))) (RN (RN (RL (4,[(0,1,2)])) (RL (0,[(1,1,3),(0,0,2)]))) (RL (0,[(1,0,3)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,3)]))) (RN (RL (0,[(0,0,3),(1,4,1)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(1,0,1)]))) (RL (0,[(3,0,3),(0,0,2),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,2,3)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(3,0,1)])))) (RN (RN (RL (7,[])) (RL (1,[(1,0,2)]))) (RN (RL (0,[(0,0,3),(1,1,4),(0,0,2)])) (RL (0,[(0,0,3),(3,4,1)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(0,4,2)]))) (RN (RL (0,[(0,0,2),(1,3,4)])) (RL (0,[(0,0,2),(1,1,4),(3,0,1)])))) (RN (RN (RL (0,[(0,0,2),(1,1,4)])) (RL (0,[(0,0,2),(0,0,1)]))) (RL (0,[(0,0,2),(3,0,3)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,2)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(0,0,2),(3,0,1)])))) (RN (RN (RL (5,[])) (RL (0,[(1,1,3),(2,0,2)]))) (RL (0,[(3,0,1),(0,0,2),(1,4,5)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(0,1,3)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (0,[(3,1,3)])) (RL (1,[(1,0,3)]))) (RL (0,[(0,0,2),(1,1,4),(3,0,3)])))))))
def s12_t : Tabs := (58,38,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (7,5)) (RL (12,0))) (RL (24,16))) (RN (RL (4,0)) (RL (20,16)))) (RN (RN (RN (RL (1,5)) (RL (17,21))) (RL (6,5))) (RN (RL (12,28)) (RL (18,16))))) (RN (RN (RN (RN (RL (13,29)) (RL (24,28))) (RL (20,28))) (RN (RL (1,0)) (RL (2,8)))) (RN (RN (RL (24,26)) (RL (11,27))) (RN (RL (13,8)) (RL (9,0)))))) (RN (RN (RN (RN (RN (RL (4,5)) (RL (23,21))) (RL (25,27))) (RN (RL (25,29)) (RL (10,8)))) (RN (RN (RN (RL (2,0)) (RL (20,21))) (RL (4,8))) (RN (RL (9,8)) (RL (1,8))))) (RN (RN (RN (RN (RL (13,5)) (RL (24,8))) (RL (2,16))) (RN (RL (25,28)) (RL (17,16)))) (RN (RN (RL (19,27)) (RL (10,26))) (RN (RL (12,8)) (RL (23,30))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w0,w33,w102,w12],[9,3,17,49,21,2,18,5,57,64]),([w3,w0,w12,w153,w28],[6,9,7,12,1,43])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w2,w3,w0,w12,w164],[2,1,10,7,39,11,69,40,6,32,42]),([w39,w3,w0,w12,w28],[1,6,2,12,16,4,8,40,70,39,32,42,46,0]),([w77,w0,w152,w1,w4],[58,3,4,21,8,11,46,18,13,15,45,42]),([w87,w2,w3,w0,w12,w1],[6,2,7,9,13,4,49,1,5,15,8,39,46]),([w87,w3,w0,w12,w1,w28],[6,7,9,4,23,2,49,5,1,16,15,8,39,40,46]),([w0,w33,w102,w1,w4],[58,57,3,5,36,9,8,45,22,21,61,0])]
noncomputable def s12_G5x1:=[([w3,w0,w15,w12,w1,w28],[6,5,7,2,12,49,1,3,43,39,40]),([w72,w3,w0,w12],[43,8,1,42,3,39,2,87]),([w2,w0,w33,w12],[49,3,1,2,39,5,17,9,55,0]),([w125,w2,w3,w0,w12,w1],[6,5,7,11,13,4,1,10,2,42,39,15,14,8,46]),([w3,w0,w12,w1,w28,w104],[6,7,5,12,2,53,1,9,8,13,39,49]),([w2,w3,w0,w12,w1,w104],[6,2,5,7,4,49,1,3,12,11,9,8]),([w2,w3,w0,w12,w162],[1,5,6,8,43,66,9,39,41,10]),([w38,w3,w0,w12,w28],[1,5,49,92,9,7,6,39,8,46])]
noncomputable def s12_D5:=(BN (BL s12_G5x0) (BL s12_G5x1))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1))
noncomputable def s12_G6x0:=[([w3,w0,w1,w28,w4],[39,12,52,8,23,6,9,1,46,2,50,48,43,40]),([w2,w3,w0,w1,w28,w4],[46,39,5,43,6,40,9,52]),([w2,w3,w0,w15,w12,w1,w4],[1,7,2,5,43,41,39,42,46,40,45]),([w3,w0,w147,w1,w4],[45,1,4,3,42,41,2,61]),([w2,w0,w33,w1,w4],[45,39,3,2,56,42,21,22,41,0]),([w2,w77,w0,w1,w4],[45,4,3,42,41,5,11,8,13,21,15,54,0]),([w82,w3,w0,w1,w4],[45,39,59,2,1,40,43,50,47,44]),([w2,w3,w0,w12,w1,w103],[39,7,11,10,41,2,6,1,60,13,35,46,43,42,0]),([w72,w3,w0,w1,w4],[41,43,1,2,96,42,39,40,0]),([w2,w3,w0,w1,w26],[40,39,41,3,1,2,63,7,44]),([w2,w3,w0,w1,w161],[40,39,41,3,1,2,76,7,44]),([w39,w2,w3,w0,w12],[42,2,1,3,40,68,7,19,10,39,0])]
noncomputable def s12_G6x1:=[([w2,w3,w20,w0,w12],[42,3,1,2,55,39,7,4,40,5,45,0]),([w3,w0,w12,w1,w28],[39,7,12,52,9,4,6,1,2,53,3,8,40,47,0]),([w2,w3,w0,w12,w1,w28],[39,7,10,40,1,52,9,6,53,4,46,43,0]),([w2,w3,w0,w15,w12,w1],[49,1,3,7,2,10,41,81,5,39,42,40,0]),([w25,w2,w3,w0,w12],[43,18,10,3,39,84,1,41,4,2]),([w38,w2,w3,w0,w12],[43,1,5,3,41,90,7,8,10,39,0]),([w82,w3,w0,w12,w1],[39,7,12,40,1,59,2,41,3,13,45,43]),([w2,w3,w0,w1,w103,w4],[46,39,11,6,60,2,41,42]),([w2,w3,w0,w1,w160],[41,43,1,2,89,39,44,47,48]),([w2,w3,w0,w1,w156],[40,42,1,2,67,39,47,44,50]),([w70,w2,w3,w0,w15,w1],[42,40,1,3,24,17,8,26,82,4,5])]
noncomputable def s12_D6:=(BN (BL s12_G6x0) (BL s12_G6x1))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LL s12_B s12_W s12_I5 s12_C6x1))
noncomputable def s12_G7x0:=[([w25,w2,w3,w0,w1,w4],[45,39,18,10,3,83,4,30,1,43,47,0]),([w38,w2,w3,w0,w1,w4],[41,43,1,5,88,3,4,31,48,47,39,44,0]),([w2,w3,w0,w15,w1,w4],[45,1,4,3,79,2,5,17,41,80,12,27,20,40,39,0]),([w73,w2,w3,w0,w1,w4],[41,39,3,2,1,71,6,4,40,5,28,20,33,19,50]),([w74,w2,w3,w0,w1,w4],[42,39,4,2,1,73,6,44,5,14,27,43,50]),([w2,w3,w0,w1,w9,w4],[40,1,5,41,85,4,3,9,8,86,30,39,6,20,48,44,0]),([w2,w3,w0,w12,w1,w4],[39,7,10,14,51,1,2,4,44,43,42,47,0]),([w46,w2,w3,w0,w1,w4],[45,19,13,1,41,42,54,11,2,5,15,4,48,0]),([w42,w2,w3,w0,w1,w4],[43,39,4,1,95,2,11,6,44,27,16,48,42]),([w2,w3,w20,w0,w1,w4],[41,39,56,3,45,2,1,4,22,42,47,0]),([w122,w2,w3,w0,w1,w4],[40,39,3,1,93,2,11,4,6,31,20,25,8,41,48])]
noncomputable def s12_G7x1:=[([w70,w2,w3,w0,w1],[14,26,1,5,2,16,74,44,8,19,3,24,43,4,42,47,39,51,0]),([w54,w2,w3,w0,w1,w4],[39,40,29,28,25,41,75,1,2,4,44,51]),([w39,w2,w3,w0,w1,w4],[40,42,1,2,62,3,4,33,50,47,39,44,0]),([w22,w2,w3,w0,w1,w4],[41,1,3,48,4,78,17,29,2,5,12,14,28,16,25,39,44]),([w31,w2,w3,w0,w1,w4],[45,18,8,23,1,4,43,77,40,5,2,15,9,50]),([w17,w2,w3,w0,w1,w4],[45,39,18,37,8,4,94,3,1,44,48]),([w2,w3,w0,w1,w7,w4],[41,2,1,40,65,3,4,11,19,42,6,20,22,39,10,44,0]),([w2,w3,w48,w0,w1,w4],[45,39,34,19,38,4,72,41,3,44]),([w2,w3,w0,w12,w1],[11,1,7,5,51,10,3,4,40,2,41,44,13,14,39,0])]
noncomputable def s12_D7:=(BN (BL s12_G7x0) (BL s12_G7x1))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1))
noncomputable def s12_G8x0:=[([w2,w3,w0,w1,w4],[11,6,9,17,13,91,4,1,24,44,2,3,5,14,26,16,0])]
noncomputable def s12_D8:=(BL s12_G8x0)
theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LL s12_B s12_W s12_I7 s12_C8x0)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearchT s12_B s12_I8 48 (rfl)
def s13_T : Nat := 0x8ea08ea08ea08ea08ea08ea08ea08ea
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s13_B s11_B s11_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,9,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (1,0)) (RL (1,9))) (RL (5,4))) (RN (RL (11,9)) (RL (6,14)))) (RN (RN (RL (6,4)) (RL (11,15))) (RN (RL (6,2)) (RL (11,10))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w2,w3,w0,w1],[1,2,3,4,7,9,6,8,5,10])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,8,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D0 : BTree StP := BL []
theorem s14_I0 : LevelNT true s14_T 0 s14_D0 := levelEmpty
noncomputable def s14_G1x0:=[([w77,w0],[1,2]),([w3,w137],[1,6])]
noncomputable def s14_D1:=(BL s14_G1x0)
theorem s14_C1x0 : K true s14_T s14_t 0 s14_D0 s14_G1x0 = true := rfl
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := (LL s14_B s14_W s14_I0 s14_C1x0)
noncomputable def s14_G2x0:=[([w22,w3,w0],[1,4,3]),([w46,w3,w0],[1,4,2,7,0]),([w3,w32,w0],[3,5,1,6,2,0]),([w40,w3,w0],[7,3,1])]
noncomputable def s14_D2:=(BL s14_G2x0)
set_option maxHeartbeats 0 in theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
noncomputable def s14_G3x0:=[([w2,w3,w0],[2,5,4,8,3,0])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 63 (rfl)
def s15_T : Nat := 0xefa0efa0efa0efa0efa0efa0efa0efa
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0x2ac02ac02ac02ac02ac02ac02ac02ac0
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[3,1,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s16_B s1_B s1_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0xafc0afc0afc0afc0afc0afc0afc0afc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s2_B s2_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0xaea0aea0aea0aea0aea0aea0aea0aea
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,8,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (9,8)) (RL (5,13)))) (RN (RN (RL (1,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,13))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w2,w3,w0,w1],[1,4,5,8,3,2,6,7])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 5 (rfl)
def s19_T : Nat := 0xeacaeacaeacaeacaeacaeacaeacaeaca
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,9,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (1,0)) (RL (14,10))) (RL (1,5))) (RN (RL (6,2)) (RL (6,12)))) (RN (RN (RL (1,2)) (RL (6,4))) (RN (RL (9,8)) (RL (13,5))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w2,w3,w0,w1],[1,3,6,8,5,2,4,7,9])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0xacacacacacacacacacacacacacacacac
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  intro s hs; cases hs
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,6,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D1 : BTree StP := BL []
theorem s20_I1 : LevelNT true s20_T 1 s20_D1 := levelEmpty
noncomputable def s20_G2x0:=[([w2,w3,w0],[2,4,5,1,3,6])]
noncomputable def s20_D2:=(BL s20_G2x0)
theorem s20_C2x0 : K true s20_T s20_t 1 s20_D1 s20_G2x0 = true := rfl
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := (LL s20_B s20_W s20_I1 s20_C2x0)
theorem s20_L : LowN true s20_R s20_T 3 := lowSearchT s20_B s20_I2 63 (rfl)
def s21_T : Nat := 0xaeafccc0aeafccc0aeafccc0aeafccc
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[1,0,3,4]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x30303030303030303030303030303030,4,[0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,4,2,3]),(0x33003300330033003300330033003300,4,[0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3]),(0xcccc0000cccc0000cccc0000cccc0000,3,[0,2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,4,2]),(0xf000f000f000f000f000f000f000f00,3,[0,1,4])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s13_B s13_L rfl,mkSlice (w:=4) s21_B s15_B s15_L rfl,mkSlice (w:=0) s21_B s16_B s16_L rfl,mkSlice (w:=4) s21_B s14_B s14_L rfl,mkSlice (w:=8) s21_B s17_B s17_L rfl,mkSlice (w:=5) s21_B s2_B s2_L rfl,mkSlice (w:=1) s21_B s8_B s8_L rfl,mkSlice (w:=8) s21_B s14_B s14_L rfl,mkSlice (w:=16) s21_B s18_B s18_L rfl,mkSlice (w:=18) s21_B s11_B s11_L rfl,mkSlice (w:=9) s21_B s2_B s2_L rfl,mkSlice (w:=0) s21_B s19_B s19_L rfl,mkSlice (w:=8) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (3,[])) (RL (3,[(0,0,2)]))) (RL (11,[]))) (RN (RN (RL (5,[])) (RL (5,[(1,0,1)]))) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (12,[])) (RL (0,[(2,1,2)]))) (RL (10,[]))) (RN (RL (8,[])) (RL (1,[(3,1,3)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (2,[(0,0,3)]))) (RL (4,[]))) (RN (RL (7,[])) (RL (1,[])))) (RN (RN (RN (RL (9,[])) (RL (1,[(0,1,3)]))) (RL (4,[(0,0,3)]))) (RN (RL (6,[])) (RL (2,[]))))))
def s21_t : Tabs := (21,33,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RN (RL (22,20)) (RL (10,8))) (RL (27,31))) (RN (RL (15,31)) (RL (25,28)))) (RN (RN (RL (2,1)) (RL (21,29))) (RN (RL (12,5)) (RL (3,1))))) (RN (RN (RN (RL (17,16)) (RL (2,18))) (RN (RL (12,9)) (RL (21,5)))) (RN (RN (RL (2,0)) (RL (25,24))) (RN (RL (21,20)) (RL (21,9)))))) (RN (RN (RN (RN (RL (22,18)) (RL (17,1))) (RN (RL (19,18)) (RL (6,5)))) (RN (RN (RL (22,30)) (RL (23,28))) (RN (RL (12,4)) (RL (25,29))))) (RN (RN (RN (RL (3,18)) (RL (21,28))) (RN (RL (12,8)) (RL (3,8)))) (RN (RN (RL (13,28)) (RL (27,29))) (RN (RL (17,9)) (RL (6,4))))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w3,w20,w0,w101,w4],[5,4,8,10,26,22,20,34,25,35]),([w17,w20,w0,w33,w4],[3,4,8,5,1,22,6,10,16,24,13,34]),([w17,w3,w20,w48,w4],[11,5,10,1,2,37,20,16,8,34]),([w75,w2,w0,w33,w4],[3,7,2,1,6,9,22,15,5,8,36]),([w3,w20,w0,w146,w4],[5,1,6,13,2,10,11,16,31,4,34]),([w3,w0,w101,w1,w4],[5,4,8,2,25,20,28,37,49,43,47])]
noncomputable def s21_D4:=(BL s21_G4x0)
set_option maxHeartbeats 0 in theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
noncomputable def s21_G5x0:=[([w72,w3,w20,w0,w4],[7,16,9,10,2,36,29,14,6,1,38,34,44,46,0]),([w2,w20,w0,w33,w4],[54,19,3,7,6,36,16,1,34,10,9,39,0]),([w2,w0,w33,w1,w4],[36,37,19,18,34,42,35,41,39]),([w17,w3,w48,w0,w1,w4],[5,13,3,1,6,11,37,34,23,18,8,0]),([w2,w3,w20,w48,w4],[36,15,1,6,12,38,7,34,4,0]),([w39,w17,w3,w0,w4],[5,1,15,10,8,21,11,17,13,4,45,2,52,16,37,53,48]),([w2,w0,w1,w163,w4],[37,3,39,2,19,9,15,24,42,36,47,35,41])]
noncomputable def s21_G5x1:=[([w75,w2,w3,w20,w0,w4],[1,3,7,9,14,15,36,38,5,13,8,12,46,40,0]),([w75,w2,w3,w0,w1,w4],[7,3,2,12,9,1,36,42,5,11,8,35,41]),([w17,w3,w20,w0,w1,w4],[5,10,4,8,2,45,18,26,13,34,35,37,51,0]),([w17,w3,w20,w0,w4],[50,5,13,10,4,1,8,46,20,16,37,11,2,48,45,0]),([w17,w3,w0,w12,w1,w4],[5,11,17,3,13,37,39,18,2,8,40,51]),([w2,w3,w20,w0,w4,w168],[7,3,2,1,6,9,21,36,5,15,8,17,14,38,46])]
noncomputable def s21_D5:=(BN (BL s21_G5x0) (BL s21_G5x1))
set_option maxHeartbeats 0 in theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s21_C5x1 : K true s21_T s21_t 4 s21_D4 s21_G5x1 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LN (LL s21_B s21_W s21_I4 s21_C5x0) (LL s21_B s21_W s21_I4 s21_C5x1))
noncomputable def s21_G6x0:=[([w2,w3,w20,w0,w4],[34,38,6,7,3,16,9,14,4,1,2,43,42,0]),([w17,w3,w0,w1,w4],[5,11,6,2,10,50,4,35,1,13,23,45,37,15,41,0]),([w111,w2,w3,w0,w1,w4],[36,32,38,14,40,34,12,4,2,17,35]),([w2,w3,w0,w1,w4,w167],[37,12,14,3,34,19,21,9,2,39,17,7,35,41]),([w42,w3,w0,w1,w4],[38,44,5,18,1,2,37,11,9,13,10,35,49,43]),([w2,w3,w0,w12,w1,w4],[39,2,3,7,44,17,18,1,12,42,27,15,4,35,47,36,40,0]),([w2,w3,w48,w0,w1,w4],[36,1,38,14,6,34,7,3,4,12,35,40,0]),([w2,w3,w20,w0,w1,w4],[36,1,9,34,3,38,42,7,4,43,35,40,0]),([w70,w2,w3,w0,w1,w4],[37,12,44,33,42,27,39,36,14,15,4,35,40,47]),([w39,w2,w3,w0,w4],[34,38,6,7,3,16,43,14,1,2,4,12,17,0]),([w120,w2,w3,w0,w1,w4],[37,30,21,3,34,19,9,2,6,39,35,41,40])]
noncomputable def s21_D6:=(BL s21_G6x0)
set_option maxHeartbeats 0 in theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_C6x0)
noncomputable def s21_G7x0:=[([w2,w3,w0,w1,w4],[3,7,18,2,6,9,12,34,41,1,10,23,14,35,43,11,4,39,0])]
noncomputable def s21_D7:=(BL s21_G7x0)
theorem s21_C7x0 : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := rfl
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LL s21_B s21_W s21_I6 s21_C7x0)
theorem s21_L : LowN true s21_R s21_T 8 := lowSearchT s21_B s21_I7 48 (rfl)
def s22_T : Nat := 0x256cada0256cada0256cada0256cada
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12),(4,2,18)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,2,4,0])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s5_B s5_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D6 : BTree StP := BL []
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := levelEmpty
noncomputable def s22_G7x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s22_D7:=(BL s22_G7x0)
theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearchT s22_B s22_I7 48 (rfl)
def s23_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := []
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  intro s hs; cases hs
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s23_t : Tabs := (0,8,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D0 : BTree StP := BL []
theorem s23_I0 : LevelNT true s23_T 0 s23_D0 := levelEmpty
noncomputable def s23_G1x0:=[([w139,w0],[1,2]),([w2,w132],[1,3,2])]
noncomputable def s23_D1:=(BL s23_G1x0)
theorem s23_C1x0 : K true s23_T s23_t 0 s23_D0 s23_G1x0 = true := rfl
theorem s23_I1 : LevelNT true s23_T 1 s23_D1 := (LL s23_B s23_W s23_I0 s23_C1x0)
noncomputable def s23_G2x0:=[([w2,w8,w0],[1,2,3,4,6,0]),([w92,w2,w0],[1,5,3]),([w2,w32,w0],[3,4,1]),([w45,w2,w0],[3,4,7,2,0])]
noncomputable def s23_D2:=(BL s23_G2x0)
set_option maxHeartbeats 0 in theorem s23_C2x0 : K true s23_T s23_t 1 s23_D1 s23_G2x0 = true := rfl
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := (LL s23_B s23_W s23_I1 s23_C2x0)
noncomputable def s23_G3x0:=[([w2,w3,w0],[1,2,4,6,8,5,0])]
noncomputable def s23_D3:=(BL s23_G3x0)
theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := rfl
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchT s23_B s23_I3 63 (rfl)
def s24_T : Nat := 0x3ec03ec03ec03ec03ec03ec03ec03ec
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s24_B s23_B s23_L rfl,mkSlice (w:=1) s24_B s4_B s4_L rfl,mkSlice (w:=0) s24_B s14_B s14_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2),(1,3,0)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (0,[(0,1,2)]))))
def s24_t : Tabs := (6,15,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,4))) (RN (RL (8,12)) (RL (9,13)))) (RN (RN (RL (8,0)) (RL (8,4))) (RN (RL (2,1)) (RL (6,14))))) (RN (RN (RN (RL (5,1)) (RL (8,1))) (RN (RL (5,13)) (RL (2,14)))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (8,10))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w2,w0,w33,w1],[1,2,4,3,10,11,18,20,16])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
noncomputable def s24_G4x0:=[([w2,w3,w20,w0,w1],[4,1,2,3,7,10,12,8,5,6,11,19,16,18,0]),([w2,w3,w0,w1,w7],[4,1,9,6,5,15,7,13,11,2,3,17,16]),([w39,w2,w3,w0,w1],[9,1,8,5,3,2,6,7,13,10,14,17,16]),([w73,w2,w3,w0,w1],[8,1,4,2,6,5,3,7,21,12,14,16])]
noncomputable def s24_D4:=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0:=[([w2,w3,w0,w1],[1,4,2,3,16,18,5,9,8,6,17,0])]
noncomputable def s24_D5:=(BL s24_G5x0)
theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 5 (rfl)
def s25_T : Nat := 0x8bf88bf88bf88bf88bf88bf88bf88bf8
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s23_B s23_L rfl,mkSlice (w:=1) s25_B s6_B s6_L rfl,mkSlice (w:=0) s25_B s20_B s20_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,2)]))) (RL (0,[(3,0,1),(3,3,2)]))) (RN (RL (0,[])) (RL (0,[(0,1,2)])))) (RN (RN (RL (2,[])) (RL (0,[(3,0,1)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,1,2),(1,3,0)])))))
def s25_t : Tabs := (9,19,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (11,10))) (RL (6,2))) (RN (RL (4,0)) (RL (4,2)))) (RN (RN (RN (RL (3,1)) (RL (8,10))) (RL (9,10))) (RN (RL (8,0)) (RL (3,10))))) (RN (RN (RN (RN (RL (15,13)) (RL (6,0))) (RL (8,1))) (RN (RL (11,14)) (RL (8,2)))) (RN (RN (RL (6,14)) (RL (4,1))) (RN (RL (8,12)) (RL (11,1)))))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w2,w3,w0,w155],[1,2,5,11,6,18,3,9,21,22,20]),([w2,w3,w0,w145],[1,3,2,4,12,24,21,20]),([w2,w3,w150,w1],[1,3,6,2,5,21,27])]
noncomputable def s25_D3:=(BL s25_G3x0)
set_option maxHeartbeats 0 in theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
noncomputable def s25_G4x0:=[([w2,w3,w0,w1,w7],[1,3,2,17,8,11,6,4,5,21]),([w86,w2,w3,w0,w1],[7,1,4,2,21,9,25,12,10,20,0]),([w2,w3,w0,w151,w1],[1,7,4,2,23,6,10,21,5,20]),([w2,w3,w0,w1,w49],[1,5,9,4,2,11,6,15,14,3,8,7,22,20]),([w44,w2,w3,w0,w1],[8,1,5,3,4,2,7,6,15,13,16,28,20]),([w2,w133,w3,w0,w1],[1,5,3,7,6,10,2,4,13,14,8,26,20,21,0]),([w83,w2,w3,w0,w1],[9,1,8,2,7,3,4,11,6,10,16,22,20]),([w73,w2,w3,w0,w1],[3,1,19,17,5,8,12,13,4,21])]
noncomputable def s25_D4:=(BL s25_G4x0)
set_option maxHeartbeats 0 in theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
noncomputable def s25_G5x0:=[([w2,w3,w0,w1],[22,3,2,5,1,7,4,9,8,20,21,0])]
noncomputable def s25_D5:=(BL s25_G5x0)
theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_C5x0)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchT s25_B s25_I5 5 (rfl)
def s26_T : Nat := 0xfb3ac000fb3ac000fb3ac000fb3ac
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,2,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,4,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x5050505050505050505050505050505,4,[1,4,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s26_B s24_B s24_L rfl,mkSlice (w:=0) s26_B s25_B s25_L rfl,mkSlice (w:=0) s26_B s17_B s17_L rfl,mkSlice (w:=1) s26_B s7_B s7_L rfl,mkSlice (w:=0) s26_B s4_B s4_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (4,[])) (RL (3,[]))) (RN (RL (1,[(0,0,1)])) (RL (1,[(1,1,2)])))) (RN (RN (RL (0,[])) (RL (3,[(1,1,2)]))) (RL (1,[(1,1,2),(0,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (1,[]))) (RL (2,[(3,0,3)]))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(1,1,2)]))) (RL (0,[(0,0,2),(1,1,2)])))))
def s26_t : Tabs := (13,19,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (15,14)) (RL (9,24))) (RL (16,0))) (RN (RL (5,1)) (RL (5,20)))) (RN (RN (RN (RL (7,21)) (RL (8,24))) (RL (12,24))) (RN (RL (5,21)) (RL (2,0))))) (RN (RN (RN (RN (RL (12,14)) (RL (12,4))) (RL (16,1))) (RN (RL (8,4)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (2,1))) (RN (RL (15,11)) (RL (12,20)))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D4 : BTree StP := BL []
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := levelEmpty
noncomputable def s26_G5x0:=[([w22,w3,w1,w7,w4],[12,11,4,6,2,10,1,26,20,27,5,13,3,25])]
noncomputable def s26_D5:=(BL s26_G5x0)
theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
noncomputable def s26_G6x0:=[([w22,w3,w0,w1,w4],[20,23,24,1,14,12,4,2,17,10,5,13,3,6,11,0]),([w2,w3,w0,w1,w7,w4],[20,7,2,1,15,32,31,21,9,8,3,16,30,0])]
noncomputable def s26_D6:=(BL s26_G6x0)
theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_C6x0)
noncomputable def s26_G7x0:=[([w2,w3,w0,w1,w4],[4,15,5,9,18,28,22,29,2,8,7,19,20,14,1,3,21,0])]
noncomputable def s26_D7:=(BL s26_G7x0)
theorem s26_C7x0 : K true s26_T s26_t 6 s26_D6 s26_G7x0 = true := rfl
theorem s26_I7 : LevelNT true s26_T 7 s26_D7 := (LL s26_B s26_W s26_I6 s26_C7x0)
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchT s26_B s26_I7 48 (rfl)
def s27_T : Nat := 0xeaefffc0eaefffc0eaefffc0eaefffc0
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,2,3,4])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s25_B s25_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D5 : BTree StP := BL []
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := levelEmpty
noncomputable def s27_G6x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s27_D6:=(BL s27_G6x0)
theorem s27_C6x0 : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := rfl
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LL s27_B s27_W s27_I5 s27_C6x0)
theorem s27_L : LowN true s27_R s27_T 7 := lowSearchT s27_B s27_I6 48 (rfl)
def s28_T : Nat := 0x2ca02ca02ca02ca02ca02ca02ca02ca
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s20_B s20_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,12,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,5))) (RL (9,11))) (RN (RN (RL (6,4)) (RL (7,10))) (RL (9,8)))) (RN (RN (RN (RL (6,2)) (RL (1,5))) (RL (3,11))) (RN (RN (RL (3,2)) (RL (6,14))) (RL (1,4))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D2 : BTree StP := BL []
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := levelEmpty
noncomputable def s28_G3x0:=[([w83,w2,w3,w0],[1,9,2,4,13]),([w3,w0,w15,w1],[3,6,5,1,8,4,2,9,7]),([w31,w3,w0,w1],[3,5,6,1,8,7,11,2])]
noncomputable def s28_D3:=(BL s28_G3x0)
set_option maxHeartbeats 0 in theorem s28_C3x0 : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := rfl
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_C3x0)
noncomputable def s28_G4x0:=[([w2,w3,w0,w1],[1,3,5,2,12,6,10,4,7,13,0])]
noncomputable def s28_D4:=(BL s28_G4x0)
theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
theorem s28_L : LowN true s28_R s28_T 5 := lowSearchT s28_B s28_I4 5 (rfl)
def s29_T : Nat := 0xaefeae00aefeae00aefeae00aefeae
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,3,2,4])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s28_B s28_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D4 : BTree StP := BL []
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := levelEmpty
noncomputable def s29_G5x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s29_D5:=(BL s29_G5x0)
theorem s29_C5x0 : K true s29_T s29_t 4 s29_D4 s29_G5x0 = true := rfl
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := (LL s29_B s29_W s29_I4 s29_C5x0)
theorem s29_L : LowN true s29_R s29_T 6 := lowSearchT s29_B s29_I5 48 (rfl)
def s30_T : Nat := 0x8f808f808f808f808f808f808f808f8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s30_B s11_B s11_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
noncomputable def s30_G3x0:=[([w2,w3,w0,w1],[1])]
noncomputable def s30_D3:=(BL s30_G3x0)
theorem s30_C3x0 : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LL s30_B s30_W s30_I2 s30_C3x0)
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchT s30_B s30_I3 5 (rfl)
def s31_T : Nat := 0x3ececec03ececec03ececec03ececec
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s31_B s24_B s24_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D5 : BTree StP := BL []
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := levelEmpty
noncomputable def s31_G6x0:=[([w2,w3,w0,w1,w4],[1])]
noncomputable def s31_D6:=(BL s31_G6x0)
theorem s31_C6x0 : K true s31_T s31_t 5 s31_D5 s31_G6x0 = true := rfl
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := (LL s31_B s31_W s31_I5 s31_C6x0)
theorem s31_L : LowN true s31_R s31_T 7 := lowSearchT s31_B s31_I6 48 (rfl)
def s32_T : Nat := 0xeefaeefaeefaeefaeefaeefaeefaeefa
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := []
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  intro s hs; cases hs
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s32_t : Tabs := (0,10,s32_C.map (mkCut true s32_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RL (1,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RN (RL (1,2)) (RL (4,8))) (RL (4,2))) (RN (RL (4,0)) (RL (10,8))))),RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D2 : BTree StP := BL []
theorem s32_I2 : LevelNT true s32_T 2 s32_D2 := levelEmpty
noncomputable def s32_G3x0:=[([w2,w3,w0,w1],[1,4,8,9,2,3,5,6,7,10])]
noncomputable def s32_D3:=(BL s32_G3x0)
theorem s32_C3x0 : K true s32_T s32_t 2 s32_D2 s32_G3x0 = true := rfl
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := (LL s32_B s32_W s32_I2 s32_C3x0)
theorem s32_L : LowN true s32_R s32_T 4 := lowSearchT s32_B s32_I3 5 (rfl)
def stop_T : Nat := 0xfd5caffead5ca000fd5caffead5ca
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,5,21),(5,16,48)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[0,2,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[1,0,4,5,2]),(0x33333333333333333333333333333333,8,[3,4,0,2,5]),(0x3030303030303030303030303030303,7,[4,0,5,3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[4,0,5,3]),(0xffffffff00000000ffffffff00000000,8,[1,0,2,3,4]),(0x55550000555500005555000055550000,6,[1,3,2,5]),(0xffff000000000000ffff00000000,6,[1,2,3,0]),(0xffffffff00000000ffffffff,7,[4,1,2,3,0]),(0x550055005500550055005500550055,5,[1,4,5,2]),(0x55555555000000005555555500000000,6,[1,3,2,4]),(0xffff000000000000ffff,6,[1,2,3,0]),(0x4040404040404040404040404040404,4,[3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[1,3,0,4,5]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4,5]),(0x55555555555555555555555555555555,7,[1,3,2,4,5]),(0x550000005500000055000000550000,4,[1,5,2]),(0x550055000000000055005500000000,4,[1,4,2]),(0xc0c0c0c000000000c0c0c0c,4,[4,0,3]),(0xf0f0f0f000000000f0f0f0f0,4,[1,4,3,0]),(0xf000f000f000f000f000f000f000f0,4,[1,0,4,5]),(0xa000a000a000a000a000a000a000a0,3,[1,4,5]),(0x3030000030300000303000003030000,4,[0,3,5]),(0x3030303000000000303030300000000,4,[0,4,3]),(0xff00ff0000000000ff00ff,4,[0,1,2,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=2) stop_B s5_B s5_L rfl,mkSlice (w:=32) stop_B s26_B s26_L rfl,mkSlice (w:=16) stop_B s24_B s24_L rfl,mkSlice (w:=32) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s27_B s27_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=32) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=2) stop_B s1_B s1_L rfl,mkSlice (w:=4) stop_B s29_B s29_L rfl,mkSlice (w:=9) stop_B s30_B s30_L rfl,mkSlice (w:=0) stop_B s31_B s31_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=32) stop_B s14_B s14_L rfl,mkSlice (w:=2) stop_B s3_B s3_L rfl,mkSlice (w:=4) stop_B s32_B s32_L rfl,mkSlice (w:=4) stop_B s18_B s18_L rfl,mkSlice (w:=5) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (1,[(0,0,4),(0,2,3),(0,1,2)]))) (RN (RL (0,[(1,1,2),(2,5,0)])) (RL (0,[(1,0,2),(2,3,4)])))) (RN (RN (RL (10,[(0,0,2),(1,1,2)])) (RL (1,[(1,1,4),(0,2,3)]))) (RN (RL (0,[(0,3,4),(1,0,5),(3,2,6)])) (RL (2,[(3,0,1)]))))) (RN (RN (RN (RL (9,[])) (RL (3,[(0,2,3)]))) (RN (RL (0,[(0,3,4),(1,2,5)])) (RL (3,[(1,1,3),(3,0,1)])))) (RN (RN (RL (5,[(1,2,3)])) (RL (1,[(0,3,4)]))) (RL (1,[(0,2,3),(1,4,5)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (6,[(3,1,3)]))) (RN (RL (15,[(0,3,4),(2,0,5)])) (RL (8,[(0,1,2)])))) (RN (RN (RL (16,[(0,0,2)])) (RL (3,[(0,0,3),(0,0,2)]))) (RL (4,[(3,1,3),(2,0,2)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,2),(2,0,3)]))) (RN (RL (3,[(0,0,1),(3,4,3)])) (RL (0,[(2,0,3),(0,3,4),(1,2,6)])))) (RN (RN (RL (5,[(1,1,4),(0,0,2)])) (RL (3,[(0,0,1),(0,0,2)]))) (RL (1,[(2,1,2),(3,5,4),(3,0,4)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(1,0,2),(1,0,3)]))) (RN (RL (1,[(0,2,3),(1,1,5),(0,2,6)])) (RL (0,[(1,0,2),(0,3,4),(1,0,6)])))) (RN (RN (RL (3,[])) (RL (2,[(1,1,2),(1,0,3),(1,0,2)]))) (RN (RL (7,[(0,0,1),(3,1,3)])) (RL (0,[(2,0,3),(1,5,2)]))))) (RN (RN (RN (RL (6,[(0,0,2)])) (RL (3,[(0,1,3)]))) (RN (RL (6,[(2,0,3)])) (RL (0,[(0,0,4),(1,5,2)])))) (RN (RN (RL (4,[(1,1,3)])) (RL (0,[(1,0,2),(0,3,4),(1,5,6)]))) (RL (0,[(3,2,4)]))))) (RN (RN (RN (RN (RL (12,[(0,1,2)])) (RL (3,[(3,1,3),(2,0,2)]))) (RN (RL (0,[(0,3,4),(1,0,1),(2,6,2)])) (RL (2,[(1,0,2),(0,1,4)])))) (RN (RN (RL (0,[(0,3,4)])) (RL (2,[(1,1,2),(1,0,3),(0,5,6),(1,0,2)]))) (RL (4,[(3,1,3),(0,0,2)])))) (RN (RN (RN (RL (10,[(0,0,2)])) (RL (0,[(3,3,4)]))) (RN (RL (0,[(1,0,2),(0,3,4)])) (RL (5,[(1,1,4),(2,5,3)])))) (RN (RN (RL (1,[(0,0,4),(0,2,3),(1,1,6)])) (RL (0,[(0,0,3)]))) (RL (2,[(1,0,2),(1,0,3),(0,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (3,[(1,1,3),(3,0,1),(0,0,2),(1,5,6)]))) (RN (RL (4,[(2,0,3)])) (RL (5,[(1,2,3),(1,5,1)])))) (RN (RN (RL (9,[(0,0,3)])) (RL (0,[(0,3,4),(1,0,5),(1,2,6)]))) (RN (RL (0,[(0,3,4),(2,0,5)])) (RL (0,[(1,0,2),(2,0,3),(0,3,4),(1,6,7)]))))) (RN (RN (RN (RL (6,[(0,0,2),(1,1,2)])) (RL (1,[(1,1,2)]))) (RN (RL (8,[(3,3,4)])) (RL (0,[(3,0,4)])))) (RN (RN (RL (7,[(1,1,3)])) (RL (4,[(1,1,3),(1,0,1),(0,5,3)]))) (RL (5,[(0,0,2),(1,1,4),(2,6,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,1,2),(0,3,5),(0,3,4)]))) (RN (RL (9,[(0,1,2),(3,0,3)])) (RL (17,[(0,0,2)])))) (RN (RN (RL (6,[(1,1,2)])) (RL (1,[(2,3,4)]))) (RL (3,[(2,0,2)])))) (RN (RN (RN (RL (20,[])) (RL (2,[(1,0,3),(0,1,5),(0,1,4)]))) (RN (RL (10,[(1,1,2)])) (RL (8,[(2,0,3)])))) (RN (RN (RL (4,[(1,1,3),(0,0,2)])) (RL (8,[(1,2,4)]))) (RL (1,[(3,0,4)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (3,[(2,1,3),(0,0,2)]))) (RN (RL (4,[(2,0,1)])) (RL (2,[(2,1,4)])))) (RN (RN (RL (4,[(0,0,2)])) (RL (0,[(3,2,3)]))) (RN (RL (1,[(0,0,4),(2,2,3)])) (RL (0,[(1,0,3),(2,5,2)]))))) (RN (RN (RN (RL (7,[(0,0,1)])) (RL (2,[(3,0,4)]))) (RN (RL (5,[(1,2,3),(2,5,4)])) (RL (0,[(3,0,3)])))) (RN (RN (RL (4,[(2,0,2)])) (RL (5,[(1,1,4),(2,0,4),(2,3,5)]))) (RL (4,[(1,1,3),(1,0,1)]))))) (RN (RN (RN (RN (RL (24,[])) (RL (3,[(0,0,3)]))) (RN (RL (5,[(1,1,2),(2,5,3)])) (RL (0,[(2,0,3),(0,3,4),(1,0,6),(3,2,7)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(0,2,3),(1,5,0)]))) (RL (18,[(3,0,1)])))) (RN (RN (RN (RL (7,[(0,0,1),(1,1,2)])) (RL (0,[(0,3,4),(1,2,5),(3,0,6)]))) (RN (RL (1,[(3,1,4)])) (RL (0,[(2,0,3),(0,3,4),(1,0,6)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(0,0,3),(1,5,2)]))) (RL (1,[(0,2,3),(3,0,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (4,[(2,1,3),(2,0,2)]))) (RN (RL (0,[(1,0,1),(1,0,2)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (1,[(0,2,3),(1,1,5)])) (RL (1,[(1,1,4),(2,2,3)]))) (RN (RL (7,[(3,2,3)])) (RL (0,[(2,0,3)]))))) (RN (RN (RN (RL (2,[])) (RL (3,[(3,1,3)]))) (RN (RL (4,[(0,0,2),(1,1,4)])) (RL (2,[(3,2,4)])))) (RN (RN (RL (9,[(0,1,2)])) (RL (0,[(1,1,2),(2,5,3),(0,3,4)]))) (RL (11,[(0,0,1)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (1,[(2,1,2),(0,2,3),(1,5,6),(2,0,6)]))) (RN (RL (2,[(1,0,3),(3,2,5)])) (RL (3,[(1,1,3),(2,0,2)])))) (RN (RN (RL (15,[])) (RL (0,[(1,2,3)]))) (RL (11,[(0,0,1),(1,1,2)])))) (RN (RN (RN (RL (7,[(1,1,2)])) (RL (1,[(0,0,4),(0,2,4),(0,2,3)]))) (RN (RL (6,[(3,2,3)])) (RL (0,[(2,0,3),(0,3,4)])))) (RN (RN (RL (3,[(1,1,3),(3,0,1),(0,0,2)])) (RL (3,[(0,0,1)]))) (RL (2,[(1,0,2),(1,0,3),(3,2,6)])))))) (RN (RN (RN (RN (RN (RL (22,[])) (RL (1,[(2,1,2),(0,2,3),(3,0,4)]))) (RN (RL (3,[(1,1,3)])) (RL (10,[(3,1,2)])))) (RN (RN (RL (2,[(0,1,4),(1,2,5)])) (RL (0,[(3,2,4),(1,5,0)]))) (RN (RL (6,[(0,0,2),(3,2,3)])) (RL (0,[(1,0,3),(0,5,4)]))))) (RN (RN (RN (RL (8,[])) (RL (2,[(3,0,1),(1,5,2)]))) (RN (RL (1,[(2,2,4)])) (RL (0,[(3,0,3),(3,1,2)])))) (RN (RN (RL (1,[(0,0,4),(0,2,3)])) (RL (5,[(2,0,4),(1,1,4),(2,6,3),(2,3,6)]))) (RL (1,[(0,2,3),(2,0,5),(0,1,2)]))))) (RN (RN (RN (RN (RL (23,[])) (RL (0,[(1,1,2),(0,3,5)]))) (RN (RL (4,[(1,1,3),(2,0,2)])) (RL (0,[(2,3,4),(1,0,1),(2,6,2)])))) (RN (RN (RL (5,[(0,0,2),(1,2,3)])) (RL (8,[(2,2,4)]))) (RL (2,[(0,1,4),(2,2,5)])))) (RN (RN (RN (RL (0,[])) (RL (7,[(3,1,2)]))) (RN (RL (7,[(3,1,3)])) (RL (4,[(0,0,2),(1,1,4),(0,0,5)])))) (RN (RN (RL (1,[(1,1,4)])) (RL (6,[(3,1,2)]))) (RL (0,[(1,0,2),(2,0,3),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (1,[(2,2,3),(3,0,4)]))) (RN (RL (8,[(1,3,4)])) (RL (2,[(1,0,2),(1,0,3),(2,1,4)])))) (RN (RN (RL (14,[(0,0,1)])) (RL (12,[(2,1,2)]))) (RN (RL (8,[(3,0,4),(3,3,4)])) (RL (0,[(2,0,3),(3,5,4)]))))) (RN (RN (RN (RL (11,[])) (RL (4,[(3,1,3)]))) (RN (RL (6,[(1,2,3)])) (RL (0,[(0,0,4)])))) (RN (RN (RL (9,[(0,0,3),(0,1,2)])) (RL (0,[(1,1,2),(2,5,3)]))) (RL (5,[(1,1,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (1,[(0,2,4)]))) (RN (RL (9,[(3,0,3)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (2,[(0,1,4)])) (RL (6,[(1,1,3)]))) (RL (11,[(1,1,2)])))) (RN (RN (RN (RL (1,[(0,0,4)])) (RL (0,[(1,2,3),(0,5,4)]))) (RN (RL (1,[(0,2,3),(3,5,4)])) (RL (1,[(0,0,4),(0,2,4)])))) (RN (RN (RL (1,[(0,0,4),(0,2,3),(1,5,6)])) (RL (0,[(1,0,2),(2,0,3),(0,3,4),(1,5,7)]))) (RL (1,[(2,1,2),(3,5,4),(0,2,3),(3,0,4)])))))) (RN (RN (RN (RN (RN (RL (21,[])) (RL (1,[(2,2,3)]))) (RN (RL (2,[(3,1,2),(0,1,4),(1,2,6)])) (RL (0,[(2,3,4)])))) (RN (RN (RL (13,[(2,3,4)])) (RL (0,[(3,2,3),(1,5,0)]))) (RN (RL (3,[(3,1,3),(0,0,2)])) (RL (5,[(1,1,3)]))))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,4),(0,3,4)]))) (RN (RL (3,[(0,0,1),(3,4,3),(0,0,2)])) (RL (2,[(2,1,2)])))) (RN (RN (RL (0,[(0,3,4),(1,0,5)])) (RL (0,[(0,0,3),(0,3,4)]))) (RL (2,[(0,1,4),(1,0,5)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,2,4),(0,2,3)]))) (RN (RL (6,[(0,0,2),(1,4,3)])) (RL (2,[(1,0,3),(0,1,5)])))) (RN (RN (RL (5,[(0,0,2)])) (RL (2,[(0,2,4)]))) (RL (5,[(1,1,4),(2,5,2)])))) (RN (RN (RN (RL (11,[(1,2,3)])) (RL (1,[(0,2,3),(2,0,5)]))) (RN (RL (3,[(1,1,3),(0,0,2)])) (RL (0,[(2,0,3),(0,3,4),(1,5,6)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(2,0,2)]))) (RL (1,[(2,1,2),(3,0,4)])))))))))
def stop_t : Tabs := (232,90,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (33,9))) (RL (23,52))) (RN (RN (RL (49,53)) (RL (25,18))) (RL (17,9)))) (RN (RN (RN (RL (21,20)) (RL (25,16))) (RL (33,37))) (RN (RN (RL (39,54)) (RL (48,0))) (RL (26,56))))) (RN (RN (RN (RN (RL (1,0)) (RL (51,56))) (RL (24,16))) (RN (RN (RL (8,4)) (RL (48,20))) (RL (24,20)))) (RN (RN (RN (RL (24,56)) (RL (39,37))) (RL (33,41))) (RN (RL (44,45)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (21,5)) (RL (47,43))) (RL (38,54))) (RN (RN (RL (40,56)) (RL (7,2))) (RL (25,57)))) (RN (RN (RN (RL (15,11)) (RL (48,2))) (RL (23,53))) (RN (RL (10,11)) (RL (40,32))))) (RN (RN (RN (RN (RL (6,2)) (RL (21,37))) (RL (3,11))) (RN (RN (RL (22,54)) (RL (48,52))) (RL (1,4)))) (RN (RN (RN (RL (48,32)) (RL (46,60))) (RL (33,32))) (RN (RL (17,16)) (RL (19,18))))))) (RN (RN (RN (RN (RN (RN (RL (12,13)) (RL (50,34))) (RL (38,36))) (RN (RN (RL (44,36)) (RL (40,41))) (RL (28,20)))) (RN (RN (RN (RL (21,53)) (RL (30,60))) (RL (47,55))) (RN (RN (RL (39,55)) (RL (38,62))) (RL (49,56))))) (RN (RN (RN (RN (RL (6,4)) (RL (23,55))) (RL (25,56))) (RN (RN (RL (48,56)) (RL (33,0))) (RL (40,36)))) (RN (RN (RN (RL (25,9)) (RL (44,60))) (RL (49,57))) (RN (RL (22,20)) (RL (51,55)))))) (RN (RN (RN (RN (RN (RL (7,5)) (RL (35,34))) (RL (3,9))) (RN (RN (RL (48,16)) (RL (50,58))) (RL (31,53)))) (RN (RN (RN (RL (15,13)) (RL (33,2))) (RL (44,13))) (RN (RL (27,11)) (RL (51,57))))) (RN (RN (RN (RN (RL (1,9)) (RL (28,60))) (RL (28,52))) (RN (RN (RL (7,11)) (RL (48,18))) (RL (47,63)))) (RN (RN (RN (RL (8,0)) (RL (23,54))) (RL (50,54))) (RN (RL (50,52)) (RL (12,5)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w8,w9,w65,w5],[5,4,42,15,6,2,22])]
noncomputable def stop_D3:=(BL stop_G3x0)
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w2,w100,w7,w5,w4],[4,5,1,17,9,40,10,7,93,19]),([w8,w9,w7,w5,w16],[9,6,1,4,42,2,142,7,17,103,0]),([w8,w9,w35,w5,w4],[5,4,2,30,17,10,37,52,9,20,15]),([w30,w55,w0,w9,w16],[4,1,7,6,16,8,3,2,272]),([w2,w8,w1,w65,w5],[5,4,16,15,26,6,1,2,24,42,104,0]),([w8,w35,w5,w4,w13],[6,2,3,4,17,33,10,30,9,25,20,5,37]),([w8,w9,w23,w7,w5],[5,23,15,9,4,6,10,17,214]),([w11,w9,w7,w5,w24],[17,1,9,4,6,5,42,32,33,23,100]),([w3,w0,w9,w65,w5],[6,7,66,5,2,42,4,15,55,1,22,0]),([w11,w8,w7,w5,w13],[6,17,4,1,25,5,7,33,10,31,16,15])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w30,w55,w2,w0,w1,w16],[4,1,9,7,12,16,14,8,2,11,49,95,97,103,105,0]),([w11,w99,w3,w0,w1,w5],[6,7,8,1,23,13,4,5,27,26,16,36,24,105,95]),([w2,w59,w1,w7,w5],[103,10,5,11,121,2,13,15,165]),([w2,w3,w1,w23,w5,w29],[4,5,8,17,18,23,1,6,36,11,40,96,97,98,95,94]),([w8,w7,w5,w4,w10,w13],[6,1,3,4,17,2,21,7,33,10,25,40,53,131,93,94,0]),([w14,w8,w9,w7,w5,w4],[5,4,2,13,109,20,1,6,62,23,15]),([w8,w0,w1,w9,w5,w16],[6,1,12,26,2,9,8,103,7,42,3,142,0]),([w30,w0,w1,w9,w16],[221,2,6,15,1,12,7,8,9,11,103,228,122,273,0]),([w11,w21,w3,w0,w5,w13],[4,7,1,6,8,10,13,2,3,25,33,90,159,97]),([w11,w27,w8,w1,w5,w10],[16,4,8,6,17,1,10,25,2,11,12,33,22,23,96]),([w3,w0,w1,w23,w5,w10],[1,6,8,10,9,18,4,38,11,36,33,25,92,101,96,97,107]),([w2,w100,w0,w1,w5,w4],[4,5,8,1,22,9,13,10,3,14,19,104,99,0])]
noncomputable def stop_G5x1:=[([w2,w8,w9,w26,w7,w5],[10,15,6,2,3,4,109,1,5,7,23]),([w8,w1,w62,w5,w4,w10],[6,22,17,9,8,2,1,11,30,33,10,25,13,92]),([w2,w8,w1,w62,w5,w4],[6,9,2,13,11,23,3,30,8,49,19,98,92,96,104]),([w2,w8,w1,w35,w5,w4],[5,4,16,1,20,3,30,51,31,24,43,14,15,96,92,0]),([w2,w8,w1,w23,w7,w5],[5,23,4,21,15,9,96,24,40,95,98,214,0]),([w88,w2,w8,w1,w5,w16],[9,8,4,16,26,6,103,1,11,12,22,92]),([w30,w2,w0,w1,w16,w109],[4,1,9,7,8,14,95,36,22,2,24,40,16,122,105]),([w2,w8,w7,w5,w4,w13],[4,22,2,1,3,6,10,21,40,5,7,52,19,20,53,93,103,0]),([w2,w8,w1,w7,w5,w16],[9,4,21,32,26,14,1,6,103,24,7,42,3,0]),([w11,w21,w8,w0,w1,w5],[3,10,4,27,13,1,12,25,6,9,8,7,33,21,16,96]),([w8,w1,w35,w5,w4,w10],[6,16,1,14,4,10,5,17,24,33,30,38,3,25,20,31,94,92,0]),([w47,w2,w8,w7,w5,w4],[1,4,40,3,21,5,9,17,2,16,7,52,19,98,93,96,0])]
noncomputable def stop_G5x2:=[([w110,w2,w3,w0,w1,w5],[5,4,1,8,15,6,9,22,11,25,36,66,17,104,105,91]),([w2,w9,w7,w5,w4,w24],[32,1,2,21,3,4,52,23,5,93,53,35,100,0]),([w11,w8,w1,w7,w5,w10],[4,21,17,1,6,10,9,3,14,25,24,7,33,16,38,31,104,100,0]),([w11,w8,w0,w1,w5,w13],[6,1,12,8,10,27,3,13,25,5,7,33,31,9,16,15,0]),([w55,w3,w0,w9,w5,w16],[6,7,17,16,4,26,140,8,2,0]),([w8,w9,w7,w5,w4,w10],[21,6,32,1,2,3,4,10,131,7,52,53,42,0]),([w8,w9,w23,w7,w4,w6],[5,10,19,4,9,20,30,15,34,100,211,0]),([w3,w0,w1,w4,w78,w10],[1,6,8,28,5,13,3,4,11,36,101,92,91]),([w11,w8,w9,w7,w5],[103,23,6,1,4,10,15,9,17,2,5,42,7,142,224,0]),([w2,w3,w0,w1,w5,w166],[5,4,1,8,22,6,9,13,11,23,36,15,91,105,101]),([w11,w0,w1,w9,w5,w24],[1,32,8,69,4,6,9,5,26,16,33,23,100,0]),([w11,w2,w1,w7,w5,w24],[1,21,32,4,9,14,23,5,96,3,26,33,52,24,95,0])]
noncomputable def stop_G5x3:=[([w3,w0,w9,w23,w7,w5],[6,10,5,15,9,24,4,8,39,2,27,1,100,101,0]),([w2,w3,w0,w1,w65,w5],[5,4,7,16,15,26,6,55,12,24,105,42,104,101,0]),([w11,w2,w8,w7,w5,w18],[4,17,1,9,21,14,40,5,42,3,22,38,7,52,24,95,98,0]),([w3,w0,w9,w35,w5,w4],[6,7,5,2,10,28,20,4,3,52,1,37,15,95,92,0]),([w3,w0,w9,w7,w5,w16],[6,9,24,8,42,2,4,221,39,7,58,140,0]),([w41,w2,w8,w1,w7,w5],[13,5,3,4,2,15,11,165,1,23,60,96,98]),([w2,w3,w0,w23,w5,w18],[4,1,22,8,40,6,95,11,92,57,36,13,91,105])]
noncomputable def stop_G5x4:=[([w37,w2,w3,w0,w1,w16],[9,6,26,22,17,14,11,12,31,96,58,5,105,92]),([w11,w3,w0,w7,w5,w13],[6,22,24,39,4,10,9,31,27,2,25,5,33,7,13,107,0]),([w3,w0,w35,w5,w4,w13],[6,7,28,2,4,10,3,5,33,1,38,9,25,20,37,95,92,0]),([w11,w37,w3,w0,w1,w10],[6,10,17,22,11,12,15,14,9,18,25,5,33,105]),([w8,w9,w66,w4,w6],[126,6,20,15,5,109,34,3,263,59,2,29]),([w19,w14,w8,w9,w7,w4],[5,2,13,19,30,20,4,15,1,3,32,62,92]),([w11,w3,w9,w7,w5,w29],[6,17,39,9,24,4,23,10,148,5,42,21]),([w2,w9,w7,w4,w24,w6],[32,1,3,35,2,54,29,93,5,91,92,100])]
noncomputable def stop_D5:=(BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BN (BL stop_G5x3) (BL stop_G5x4)))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LL stop_B stop_W stop_I4 stop_C5x2)) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)))
noncomputable def stop_G6x0:=[([w11,w2,w3,w0,w7,w5,w18],[4,9,11,22,18,14,40,95,5,42,31,84,57,12,13,96,105,91,97,0]),([w14,w2,w96,w3,w0,w1,w5],[4,18,13,1,28,8,6,93,23,91,2,3,11,36]),([w80,w3,w0,w1,w5,w4,w10],[4,1,8,28,18,6,10,3,5,92,11,36,33,17,25,20,31,94,97,99,91,0]),([w21,w3,w0,w5,w4,w10,w13],[6,7,17,3,4,8,10,28,93,33,25,2,16,37,0]),([w43,w3,w0,w1,w5,w4,w10],[12,11,2,28,10,3,6,38,9,1,33,55,25,92,107]),([w11,w8,w9,w7,w4,w6],[109,4,10,1,21,34,20,19,2,100,29,54,15,17,5,3,7,125,218,123,0]),([w11,w3,w0,w1,w5,w10,w13],[4,1,8,7,6,10,95,49,25,2,36,33,24,17,16,159,91,0]),([w85,w3,w0,w1,w5,w4,w10],[12,1,28,16,2,10,3,6,11,9,91,33,17,55,25,13,92]),([w112,w3,w0,w1,w5,w10,w13],[4,1,8,7,6,2,10,95,49,25,36,33,24,17,37,105,97,91]),([w57,w8,w9,w7,w4,w6],[126,15,20,30,123,6,5,100,109,1,7,3,117]),([w2,w3,w0,w1,w23,w5],[103,4,1,15,5,8,95,9,91,11,6,92,96,98,0])]
noncomputable def stop_G6x1:=[([w11,w3,w0,w1,w5,w10,w51],[6,16,1,8,4,10,103,11,25,2,9,7,312,92,162,91]),([w21,w2,w3,w0,w5,w4,w13],[4,1,8,2,3,7,6,10,93,57,13,16,105,95,0]),([w11,w2,w0,w1,w5,w24],[103,8,1,4,22,201,3,9,79,5,14,26,33,21,23,12,0]),([w21,w3,w0,w9,w5,w4,w10],[6,7,17,16,8,3,4,93,10,2,43,37,95]),([w14,w3,w0,w1,w5,w4,w10],[4,1,8,5,3,10,18,6,93,92,11,36,43,17,49,91,97,95,0])]
noncomputable def stop_G6x2:=[([w85,w2,w3,w0,w1,w5,w4],[9,12,11,13,28,23,3,6,2,1,55,19,92,91]),([w11,w8,w0,w1,w5,w10],[103,8,4,1,6,9,22,16,113,14,3,12,25,7,33,21,38,98,0]),([w14,w2,w8,w1,w7,w5,w4],[4,13,3,5,20,109,11,1,31,62,23,8,14,15,92,94,98,121,0]),([w2,w8,w1,w26,w7,w5],[5,15,4,21,3,23,92,244,9,245,109,53,93,2,1,24,7,40,98,96,0]),([w11,w8,w0,w1,w9,w5],[103,23,142,12,8,1,13,5,26,7,17,69,9,0]),([w27,w8,w1,w5,w4,w10],[8,191,30,16,12,3,10,9,17,94,38,14,2,11,33,25,23,92,192,0]),([w80,w2,w3,w0,w1,w5,w4],[4,8,1,5,3,22,6,20,11,28,92,104,13,31,36,43,15,98,105,99])]
noncomputable def stop_G6x3:=[([w17,w2,w8,w1,w7,w5],[103,23,14,2,121,5,4,3,17,11,13,7,15,98,165,96,0]),([w11,w2,w8,w1,w7,w5],[103,23,9,4,1,14,13,15,142,17,5,3,26,31,24,7,21,98,224,0]),([w127,w2,w3,w0,w1,w5,w4],[4,8,1,22,13,3,5,6,11,23,28,92,31,36,19,101,91,99]),([w2,w3,w0,w1,w5,w4,w78],[5,4,8,1,22,3,6,13,11,23,28,92,31,36,19,101,91,99,0]),([w11,w3,w0,w1,w5,w13],[6,7,22,1,12,10,140,8,278,13,31,9,122,2,27,25,5,24,16,159,0]),([w2,w8,w61,w7,w4,w6],[126,96,2,6,15,31,1,29,41,14,7,95,92,104,93]),([w2,w8,w63,w7,w4,w6],[126,15,6,109,17,100,14,21,1,2,5,7,95,104])]
noncomputable def stop_G6x4:=[([w2,w8,w0,w1,w5,w16],[103,9,8,26,4,1,3,16,6,22,32,12,56,14,7,113,21,0]),([w30,w2,w0,w1,w16],[96,163,4,1,8,14,7,16,12,9,11,228,97,0]),([w11,w90,w2,w3,w0,w1,w5],[4,22,9,7,13,14,23,1,18,6,105,5,26,11,58,12,103,96,91,0]),([w3,w0,w9,w66,w4,w6],[269,3,10,15,2,91,6,7,5,133,20,34,67,59,101,0]),([w2,w59,w1,w7,w4,w6],[123,15,2,21,10,19,100,5,109,20,91,166,25,13,0]),([w27,w2,w8,w1,w5,w4,w10],[8,4,3,17,16,6,10,192,1,11,191,12,43,22,26,94,0]),([w2,w99,w3,w0,w1,w5,w4],[6,7,8,27,13,3,23,1,4,28,105,16,36,19,92,91,97,99,0]),([w41,w2,w3,w0,w1,w7,w5],[13,4,2,5,15,11,103,95,12,178,98,0]),([w2,w8,w7,w4,w18,w6],[121,9,94,19,6,5,2,22,3,1,91,7,92,100,98,93]),([w8,w0,w1,w5,w4,w10,w13],[12,1,3,6,8,10,27,17,22,7,33,2,64,16,25,13,131,93,94,92,147,111,0]),([w19,w14,w3,w0,w9,w7,w4],[4,5,13,19,2,24,20,93,8,3,6,39,100,117,95,0]),([w2,w3,w0,w1,w5,w16,w109],[4,1,9,8,7,6,26,95,22,14,36,24,17,16,122,0])]
noncomputable def stop_G6x5:=[([w3,w0,w1,w9,w5,w16],[140,12,11,2,26,17,8,9,317,7,103,122,6,42,0]),([w2,w8,w0,w1,w5,w4,w13],[4,1,27,22,3,8,10,6,13,2,5,7,12,43,14,16,19,20,93,103,92,147,109,0]),([w2,w59,w0,w1,w5],[103,10,5,113,2,12,1,13,21,105,101,94,0]),([w2,w3,w0,w1,w5,w16,w170],[4,9,8,1,16,103,6,31,11,22,25,17,7,96,92]),([w8,w1,w7,w5,w4,w10],[121,5,53,3,2,11,10,6,17,94,38,92,7,33,14,25,109,93,151,96,0]),([w2,w8,w1,w7,w5,w4,w10],[4,21,32,3,1,6,10,109,121,24,7,43,51,26,151,94,92,0]),([w11,w21,w3,w0,w1,w5],[95,11,4,13,1,2,63,9,16,297,10,190,105,27,25,6,8,18,0]),([w14,w2,w3,w0,w1,w26,w5],[6,13,8,3,1,5,66,18,4,28,93,11,36,92,91,102])]
noncomputable def stop_G6x6:=[([w47,w2,w8,w0,w1,w5,w4],[8,13,3,4,1,22,5,9,98,2,96,7,12,43,14,19,93,92,123,0]),([w2,w8,w9,w7,w5,w4],[131,10,4,1,3,2,21,32,23,20,215,5,7,15,109,217,103,123,0]),([w2,w0,w1,w9,w5,w4,w24],[1,32,8,27,3,4,43,23,170,5,52,12,35,95,113,100,0]),([w11,w21,w3,w0,w1,w5,w10],[4,1,7,6,10,14,95,12,11,105,25,2,8,33,17,91,0]),([w21,w8,w0,w1,w5,w4,w10],[4,1,14,38,3,6,16,27,98,8,5,7,12,33,21,2,81,25,13,94,92,93,0]),([w2,w8,w1,w7,w4,w68],[94,2,3,13,5,4,96,20,100,11,14,7,1,104,92,93,95]),([w81,w3,w0,w1,w4,w10],[103,3,2,10,16,1,6,39,11,28,12,17,37,9,92,33,30]),([w2,w8,w9,w26,w7,w4,w6],[20,6,2,10,15,109,126,1,7,34,117,0]),([w8,w0,w1,w9,w5,w4,w10],[12,1,8,27,32,3,10,6,131,7,43,2,16,38,49,26,113,111,0]),([w34,w8,w1,w7,w5,w4],[109,94,4,5,23,3,2,13,11,14,20,7,1,15,92,98,96])]
noncomputable def stop_G6x7:=[([w55,w2,w3,w0,w1,w5,w16],[4,1,9,26,7,6,16,56,95,14,8,12,11,17,97,0]),([w11,w30,w0,w1,w9,w5],[148,7,39,69,10,4,11,6,15,122,163,1,3,5,12,13,208,103,0]),([w21,w2,w8,w0,w1,w5,w4],[2,4,1,14,13,3,16,6,98,5,8,27,81,7,12,43,21,19,92,104,93,0]),([w2,w8,w1,w23,w7,w4,w6],[5,19,13,4,96,1,98,100,93,41,91,211,95,92,104,0]),([w2,w1,w7,w5,w4,w24],[121,9,32,21,3,4,43,94,5,2,1,23,14,150,92,52,24,35,93,106,0]),([w27,w2,w8,w1,w5,w4],[94,8,37,3,4,17,23,51,9,2,14,30,1,12,11,35,92,103,130,0])]
noncomputable def stop_G6x8:=[([w11,w3,w0,w1,w5,w18,w13],[4,1,2,11,12,7,13,6,95,105,56,5,57,17,8,190]),([w14,w8,w9,w7,w4,w6],[126,30,15,20,2,34,5,3,1,212,29,109,19,62,47,41,0]),([w41,w2,w3,w0,w1,w5],[103,2,13,17,11,6,5,116,178,91,4,95]),([w2,w8,w1,w7,w4,w69],[98,94,5,96,2,6,23,41,7,14,40,91,104,93]),([w2,w8,w7,w5,w4,w18],[121,9,22,4,3,21,51,94,5,2,1,40,11,14,93,92,7,52,19,219,0]),([w27,w8,w1,w4,w10,w6],[98,94,8,37,30,34,17,205,1,9,11,91]),([w3,w0,w9,w23,w7,w4,w6],[6,15,10,24,35,100,2,8,107,91,44,45,0]),([w2,w3,w0,w1,w4,w78,w6],[5,4,8,3,19,1,22,34,92,47,41,11,36,28,115,132])]
noncomputable def stop_G6x9:=[([w3,w0,w9,w7,w5,w4,w10],[6,18,24,8,27,3,10,93,4,39,52,38,2,50,58,95,0]),([w11,w3,w0,w1,w7,w5,w10],[4,11,18,14,10,9,103,31,95,25,105,104,162,91,97,0]),([w2,w3,w0,w1,w23,w7,w5],[4,9,15,18,5,11,103,91,95,96,98,0]),([w11,w2,w3,w1,w7,w5,w29],[6,9,18,48,11,14,23,12,96,31,5,26,40,95,105,98,97,0]),([w19,w14,w2,w8,w1,w7,w4],[13,15,30,11,20,19,5,109,31,1,62,8,92,104,0]),([w2,w3,w0,w1,w35,w5,w4],[5,4,16,7,20,3,6,28,92,91,31,12,43,15,104,98,105,97,101,0]),([w19,w2,w8,w9,w7,w4],[131,10,4,1,42,15,123,2,23,20,286,3,5,7,222,220,0]),([w41,w2,w8,w1,w7,w4,w6],[2,19,13,6,5,15,20,100,98,166,91,93,95,0]),([w11,w2,w8,w0,w1,w5,w18],[4,32,1,9,22,3,14,13,12,5,56,69,38,7,79,40,16,95,103,98,0]),([w37,w3,w0,w1,w4,w10],[94,3,2,10,18,92,22,9,6,12,14,101,17,11,30,116,0]),([w2,w3,w0,w1,w62,w5,w4],[6,7,9,13,28,23,3,11,2,4,36,8,19,92,91,94,104,0])]
noncomputable def stop_G6x10:=[([w14,w3,w0,w9,w7,w5,w4],[4,5,13,3,2,24,93,8,20,6,39,31,100,117,95,0]),([w2,w3,w0,w1,w7,w5,w16],[4,9,26,14,18,11,103,31,95,42,96,92,97,0]),([w88,w2,w3,w0,w1,w5,w16],[8,4,9,26,103,16,7,6,96,1,21,22,92,97,0]),([w2,w3,w0,w7,w5,w4,w13],[4,2,24,8,3,10,18,93,5,39,57,6,13,21,22,103,95,0]),([w8,w9,w7,w4,w36,w6],[126,6,109,21,255,1,2,34,32,3,54,42,29,7,100,0]),([w11,w3,w0,w1,w9,w5,w29],[6,8,17,58,31,27,2,23,9,10,103,5,26,48,7,148,0]),([w2,w3,w0,w9,w26,w7,w5],[4,66,10,93,24,3,8,5,28,39,0]),([w2,w8,w9,w7,w5,w4,w6],[4,32,1,2,21,3,123,29,5,7,53,10,93,126,100,125,0])]
noncomputable def stop_G6x11:=[([w2,w3,w0,w1,w5,w4,w165],[6,1,16,2,28,3,9,10,11,12,22,23,55,17,35,100]),([w47,w2,w3,w0,w7,w5,w4],[4,9,24,8,22,10,93,5,2,39,57,13,94,95,105,104,92,0]),([w2,w8,w1,w7,w4,w105],[109,94,4,5,23,3,2,20,11,14,7,104,1,92,96,98]),([w52,w2,w8,w1,w7,w5],[2,96,23,92,6,5,3,11,21,109,13,15,1,19,48,94,98]),([w2,w8,w64,w7,w4,w6],[109,94,15,14,13,2,5,6,91,44,7,17,92,98,95]),([w8,w1,w7,w4,w10,w6],[98,121,2,94,5,6,25,7,14,17,91,96]),([w34,w8,w1,w7,w4,w6],[109,94,15,4,14,13,2,5,20,11,7,104,92,95]),([w2,w8,w1,w66,w4,w6],[98,96,5,6,16,1,3,13,34,15,47,59,104,93,91,102,0])]
noncomputable def stop_G6x12:=[([w3,w0,w1,w35,w5,w4,w10],[7,6,16,28,12,10,3,5,38,92,33,25,20,31,94,101,105,97,0]),([w11,w2,w3,w0,w1,w5,w79],[6,31,22,17,11,14,9,13,12,23,5,26,58,7,16,15,96,105,91,103,0]),([w2,w8,w9,w50,w7,w4,w6],[3,6,29,15,123,2,1,19,91,7,30,92,117]),([w2,w3,w9,w7,w5,w4,w29],[6,8,48,2,18,3,24,23,10,4,28,5,50,35,95,215,100,0]),([w11,w3,w0,w9,w7,w5],[103,10,6,15,24,8,4,9,140,58,2,5,42,148,0]),([w11,w27,w3,w0,w1,w5,w10],[6,16,7,8,10,4,103,25,2,1,21,9,97,94,92,162,91,0]),([w2,w1,w7,w4,w24,w6],[121,9,94,35,32,2,5,14,21,1,150,92,91,107,0]),([w11,w37,w2,w3,w0,w1,w5],[6,22,17,11,9,14,18,31,12,15,5,58,66,96,105,103,91,0]),([w3,w0,w7,w5,w4,w10,w13],[6,24,8,28,4,10,27,18,3,22,93,39,33,38,2,25,50,94,0]),([w3,w0,w1,w62,w5,w4,w10],[7,6,8,28,9,10,3,12,38,11,2,33,25,13,92,0]),([w2,w0,w1,w9,w4,w24,w6],[3,1,43,32,35,8,27,23,91,107,64,5,16,49,65,99,101,0]),([w37,w2,w3,w0,w1,w4,w10],[10,6,22,3,17,20,11,4,18,46,92,94,116,101,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BN (BN (BL stop_G6x8) (BN (BL stop_G6x9) (BL stop_G6x10))) (BN (BL stop_G6x11) (BL stop_G6x12))))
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
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10))) (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12))))
noncomputable def stop_G7x0:=[([w34,w8,w0,w1,w5,w4],[94,111,4,1,2,23,13,8,12,3,5,10,7,21,14,15,96,0]),([w41,w2,w3,w0,w1,w7,w4,w6],[2,15,20,5,98,100,91,107,104,11,92,179,0]),([w53,w2,w8,w1,w7,w4,w6],[109,94,29,34,41,54,11,5,3,92,7,14,13,10,75,98,126,104,129,96]),([w2,w0,w1,w5,w4,w24],[94,113,22,32,9,2,43,4,74,8,3,1,170,21,14,12,35,99,150,108,0]),([w3,w0,w1,w9,w5,w4,w10],[93,1,4,27,38,8,122,7,2,287,10,14,6,24,3,101,92,172,99,0]),([w126,w2,w3,w0,w1,w4,w6],[94,93,2,6,11,45,14,95,5,44,41,92,108,97]),([w3,w0,w1,w5,w4,w10,w51],[94,3,16,6,9,8,141,17,92,10,12,14,2,11,33,7,25,23,91,128,105,174,99,0]),([w2,w3,w0,w1,w5,w4,w10,w51],[6,16,3,1,8,94,10,4,174,11,141,43,17,7,26,92,128,91,103,0])]
noncomputable def stop_G7x1:=[([w2,w3,w0,w1,w7,w4,w69],[98,96,2,94,5,6,20,93,11,91,106,97,104,0]),([w2,w3,w0,w1,w5,w16],[97,17,314,22,101,14,18,4,63,7,26,11,95,96,9,8,12,6,56,92,0]),([w14,w2,w3,w0,w1,w26,w4,w6],[6,8,1,20,5,15,93,91,10,18,30,11,34,97,102,110,0]),([w2,w3,w0,w7,w5,w4,w18],[94,9,3,4,46,116,40,2,92,93,12,14,5,11,57,13,19,91,0]),([w21,w3,w0,w1,w5,w4,w10],[188,17,6,7,37,4,14,10,27,124,187,38,3,18,2,8,25,94,92,93,0]),([w2,w59,w0,w1,w4,w6],[100,111,45,12,1,119,5,29,16,25,21,17,15,19,13,114,125,0]),([w52,w2,w3,w0,w1,w7,w5],[96,93,92,2,12,5,11,15,91,3,19,268,94,97,102,0]),([w3,w0,w1,w7,w4,w10,w6],[98,94,2,38,116,5,11,6,3,25,91,92,128,93,99,107,0]),([w37,w2,w3,w0,w1,w4,w6],[94,2,15,18,17,14,11,5,6,177,46,9,12,92,30,132,91,108])]
noncomputable def stop_G7x2:=[([w19,w2,w3,w0,w9,w7,w4],[95,168,42,10,4,93,8,24,20,3,5,15,292,0]),([w8,w0,w1,w5,w4,w10],[94,113,22,17,12,6,2,16,3,10,5,7,33,21,38,14,25,151,111,99,96,0]),([w2,w8,w0,w1,w5,w4,w10],[94,111,4,1,8,3,16,10,51,12,6,113,151,7,43,21,26,0]),([w3,w0,w1,w5,w4,w10,w13],[1,6,3,8,122,7,12,10,27,124,253,38,14,2,93,24,16,25,94,92,99,0]),([w2,w3,w0,w1,w5,w4,w10,w13],[4,1,3,22,7,6,8,93,10,122,36,43,24,17,16,105,95,0]),([w30,w2,w0,w1,w9,w5,w4],[186,122,175,4,1,10,7,12,13,11,20,208,8,3,15,95,149,0]),([w11,w30,w2,w0,w1,w5],[96,163,1,8,4,10,97,11,12,13,14,9,105,100,0]),([w14,w2,w130,w3,w0,w1,w4,w6],[6,19,8,1,5,77,18,28,95,91,15,13,11,92]),([w19,w14,w2,w3,w0,w1,w7,w4],[6,13,15,11,18,5,20,19,12,93,31,195,130,92,231,0])]
noncomputable def stop_G7x3:=[([w43,w2,w3,w0,w1,w5,w4],[103,2,12,11,10,3,17,22,16,9,6,13,14,92,55,15,225,169,99,97,0]),([w81,w2,w3,w0,w1,w5,w4],[103,141,30,17,9,11,12,13,3,2,20,14,92,5,55,15,134,135,102,0]),([w2,w3,w0,w1,w5,w4,w18,w79],[5,12,3,2,17,11,14,94,13,22,9,105,57,19,91,210,117,182,97,93]),([w2,w3,w0,w1,w5,w4,w13],[93,4,1,22,122,7,10,271,6,13,27,2,8,3,5,24,16,96,92,105,95,0]),([w2,w8,w0,w1,w4,w18,w6],[94,29,113,9,1,19,3,32,91,22,60,105,7,93,100,98,126,0]),([w47,w2,w3,w0,w1,w5,w4],[93,105,48,8,1,4,14,249,10,68,9,22,2,24,13,3,96,95,92,0])]
noncomputable def stop_G7x4:=[([w2,w3,w0,w1,w5,w4,w51],[92,172,16,2,3,9,23,6,37,8,12,14,103,5,1,11,10,30,7,35,91,115,264,134,124,130,0]),([w2,w3,w0,w9,w50,w7,w4,w6],[6,28,95,24,8,98,20,19,34,39,15,117,0]),([w14,w2,w3,w0,w1,w5,w4],[93,199,4,18,13,3,1,68,46,6,17,91,92,31,11,95,97,194,0]),([w14,w3,w0,w9,w7,w4,w6],[98,15,20,6,2,5,24,28,8,34,100,93,29,19,39,31,47,95,212,102,0]),([w2,w8,w0,w1,w4,w68],[94,100,3,10,4,96,2,5,12,1,14,13,7,21,99,104,101,0]),([w21,w2,w3,w0,w1,w5,w4],[93,11,4,27,16,187,1,14,13,3,10,173,6,8,2,18,96,92,124,95,0]),([w21,w2,w3,w0,w1,w5,w4,w10],[6,1,3,16,7,4,10,93,188,8,12,43,11,17,14,124,91,95,0])]
noncomputable def stop_G7x5:=[([w27,w3,w0,w1,w4,w10,w6],[98,94,38,8,37,6,2,7,30,9,202,101,97,92,128,91,0]),([w2,w3,w0,w9,w7,w5,w4,w6],[4,2,18,24,8,95,3,46,93,5,44,39,98,100,160,92,0]),([w90,w2,w3,w0,w1,w5,w4],[94,105,27,9,46,3,13,6,248,23,1,7,11,4,22,19,96,98,101,92,0]),([w2,w3,w0,w1,w67,w5,w4],[92,133,8,10,4,1,2,9,11,12,13,39,3,28,20,167,27,5,7,15,134,100,97]),([w2,w8,w0,w1,w63,w4,w6],[100,125,14,5,13,29,111,119,1,91,7,110,102,0]),([w2,w3,w0,w1,w66,w4,w6],[98,96,15,5,6,16,7,91,34,3,93,97,112,0]),([w3,w0,w9,w7,w4,w36,w6],[91,209,20,9,3,2,24,8,18,6,42,133,67,29,34,107,101,0]),([w2,w8,w0,w1,w61,w4,w6],[96,125,14,2,9,1,6,17,29,8,45,15,91,7,101,104,94,99,0]),([w2,w3,w0,w1,w7,w4,w105],[93,94,2,6,3,20,5,11,14,96,91,92,106,102,110,104,0])]
noncomputable def stop_G7x6:=[([w2,w8,w0,w1,w9,w5,w4],[131,149,3,10,12,2,8,60,1,32,64,7,23,15,111,113,219,119,0]),([w2,w3,w0,w64,w7,w4,w6],[94,93,45,11,5,6,91,95,104,114,0]),([w2,w3,w0,w1,w23,w4,w6],[96,95,4,9,10,15,8,5,11,20,100,1,65,91,93,0]),([w34,w3,w0,w1,w7,w4,w6],[94,93,12,2,14,5,11,95,40,92,91,200,97,0]),([w14,w2,w96,w3,w0,w1,w4,w6],[6,18,13,1,5,10,19,93,91,8,2,11,34,100,164,98,0])]
noncomputable def stop_G7x7:=[([w2,w8,w1,w26,w7,w4,w6],[121,9,53,20,15,6,10,298,5,2,102,310,91,109,1,7,93,98,96,0]),([w11,w8,w0,w1,w9,w4,w6],[100,125,12,19,1,10,8,119,111,27,5,3,44,7,0]),([w2,w8,w1,w7,w5,w4],[5,129,23,3,21,131,1,4,2,17,144,10,9,92,20,136,13,24,7,14,93,109,217,121,0])]
noncomputable def stop_G7x8:=[([w11,w3,w0,w1,w9,w5],[140,12,11,13,216,8,17,58,10,9,103,27,2,5,26,122,0]),([w3,w0,w15,w1,w5,w4,w10],[92,172,16,3,2,10,9,99,6,12,39,141,1,11,91,128,124,101,0]),([w17,w2,w8,w1,w7,w4,w6],[109,10,6,2,19,21,17,123,100,5,15,20,125,25,7,98,91,96,106,118,166,0]),([w11,w2,w8,w1,w7,w4,w6],[123,96,4,1,9,10,19,13,15,125,5,31,61,7,20,98,118,136,91,218,93,0]),([w58,w2,w8,w1,w7,w4,w6],[109,94,26,67,41,125,92,2,5,44,7,14,40,104,118,98,0]),([w2,w8,w0,w1,w4,w107],[94,111,4,1,2,23,8,12,144,96,44,7,21,40,104]),([w17,w2,w8,w0,w1,w5],[103,10,4,1,113,3,5,14,2,12,13,7,23,21,96,101,0]),([w11,w2,w8,w0,w1,w5],[103,4,1,8,10,9,3,22,14,12,13,5,26,7,23,21,17,101,142,96,113,0]),([w11,w3,w0,w1,w5,w10],[4,8,1,313,18,101,10,97,9,7,103,3,14,11,25,12,6,95,17,22,91,0]),([w57,w2,w8,w1,w7,w4,w6],[98,109,15,20,21,6,123,5,100,1,7,14,102,106,91,118,0])]
noncomputable def stop_G7x9:=[([w2,w3,w0,w9,w26,w7,w4,w6],[6,13,2,24,93,8,15,98,20,30,39,34,117,0]),([w2,w3,w0,w63,w7,w4,w6],[100,91,93,6,95,11,2,5,60,14,110,0]),([w3,w0,w1,w4,w10,w51,w6],[98,94,16,141,30,1,9,11,25,7,2,92,91,128,99]),([w2,w3,w0,w1,w4,w13,w6],[98,95,28,1,22,6,8,7,93,91,3,10,70,16,105,108,120]),([w8,w0,w1,w9,w4,w36,w6],[111,209,10,6,2,3,1,9,8,45,125,126,26,29,7,32,64,25,147,91,101,265,0]),([w2,w8,w0,w1,w9,w5,w4,w6],[4,1,32,8,27,3,60,119,29,92,5,7,12,111,98,95,100,125,113,0]),([w2,w3,w0,w61,w7,w4,w6],[100,91,93,8,6,24,95,2,14,114,0]),([w37,w2,w3,w0,w1,w5,w4],[94,2,3,6,22,17,11,5,116,20,92,46,12,9,88,15,96,182,101,102,0])]
noncomputable def stop_G7x10:=[([w2,w3,w0,w15,w1,w5,w4,w18],[6,28,1,9,22,13,3,2,11,12,92,55,5,91,57,7,17,19,103,210,171,97,262,107]),([w2,w3,w0,w1,w23,w7,w4,w6],[5,6,15,20,9,11,91,100,93,96,98,92,104,0]),([w34,w8,w0,w1,w4,w6],[94,111,4,1,45,15,14,13,12,2,5,7,21,17,104,97,125,0]),([w2,w3,w0,w1,w5,w4,w79],[94,2,3,6,22,5,116,17,13,92,46,12,23,9,11,14,19,20,91,96,101,105,0]),([w98,w3,w0,w1,w9,w4,w6],[98,93,2,6,1,35,91,34,3,7,10,41,100,101]),([w2,w76,w8,w0,w1,w4,w6],[98,94,19,6,119,1,8,47,7,21,37,93,91,102,113,96]),([w14,w2,w3,w0,w1,w7,w5,w4],[4,13,3,5,18,11,20,93,199,31,14,92,194,91,116,102,95,0]),([w2,w3,w0,w1,w5,w4,w18,w13],[4,1,3,2,11,14,12,13,93,7,6,105,57,17,8,91,173,95,97,0]),([w3,w0,w1,w4,w10,w13,w6],[98,122,41,7,28,34,8,3,2,10,91,93,27,80,64,16,25,95,128,94])]
noncomputable def stop_G7x11:=[([w14,w2,w8,w1,w7,w4,w6],[98,19,13,6,21,5,1,17,164,3,100,31,47,62,53,54,102,121,93,95,91,118,96,92,0]),([w21,w3,w0,w1,w4,w10,w6],[98,28,1,6,311,7,16,91,3,2,93,8,27,10,80,73,95,124]),([w8,w0,w1,w4,w10,w6],[94,113,25,12,1,37,6,2,8,98,7,21,14,117,119,0]),([w2,w8,w0,w1,w4,w10,w6],[98,94,119,8,6,1,16,111,7,21,91,102]),([w2,w0,w1,w4,w24,w6],[94,113,35,9,4,1,2,14,32,16,8,12,170,21,150,132,0]),([w19,w14,w2,w3,w0,w1,w4],[95,195,18,93,4,13,19,1,6,15,68,31,3,2,8,11,91,102,130]),([w19,w2,w8,w1,w7,w4],[5,145,23,26,136,9,109,19,1,4,2,15,193,20,30,13,3,24,7,21,130,98,129,222,121,0]),([w47,w2,w3,w0,w1,w4,w6],[98,95,28,8,1,22,6,93,7,2,91,106,3,108,105,102]),([w3,w0,w1,w7,w5,w4,w10],[94,3,2,6,18,10,5,116,92,38,12,14,11,33,93,25,128,124,99,96,0]),([w2,w3,w0,w1,w7,w5,w4,w10],[4,3,18,11,10,93,94,51,92,116,43,14,124,128,96,95,0]),([w115,w2,w3,w0,w1,w4,w6],[98,104,2,28,30,47,1,91,95,7,6,173]),([w27,w2,w3,w0,w1,w5,w4,w10],[8,6,3,7,94,16,10,51,4,180,92,1,184,43,26,128,0])]
noncomputable def stop_G7x12:=[([w19,w43,w2,w3,w0,w1,w4],[220,288,15,10,12,2,35,9,30,11,17,19,37,16,133,91,3,97,167,130]),([w41,w2,w3,w0,w1,w4,w6],[100,93,10,4,2,19,13,11,95,5,179,25,17,91,0]),([w17,w2,w3,w0,w1,w7,w5],[103,4,3,27,15,116,5,14,95,11,91,12,275,96,94,98,0]),([w11,w2,w3,w0,w1,w7,w5],[103,4,9,15,14,95,11,18,31,91,5,96,3,26,97,98,0]),([w2,w8,w1,w7,w5,w4,w6],[121,9,94,32,4,2,3,5,144,1,123,92,24,7,14,71,93,98,106,96,136,0]),([w21,w2,w3,w0,w1,w4,w6],[98,95,28,1,16,6,7,93,91,2,8,73,3,10,70,112]),([w3,w0,w1,w9,w4,w10,w6],[98,95,28,2,1,6,91,7,3,99,10,70,100,112,97]),([w2,w8,w1,w7,w4,w36,w6],[98,96,21,6,9,1,32,3,26,13,25,5,7,54,95,136,91,100,109,102,92,0]),([w42,w2,w8,w1,w7,w4,w6],[98,109,21,1,6,26,23,3,2,41,96,126,5,61,7,95,100,304]),([w56,w2,w8,w1,w7,w4,w6],[98,123,94,6,1,54,32,53,2,5,76,7,93,104,100,91]),([w2,w3,w0,w1,w26,w7,w5],[92,259,5,15,4,27,3,9,30,91,93,11,18,12,234,229,102,0]),([w124,w2,w3,w0,w1,w4,w6],[95,104,28,117,8,30,91,59,1,105,7,6,99,97,120,112])]
noncomputable def stop_G7x13:=[([w2,w8,w9,w7,w4,w6],[143,3,15,10,20,32,30,126,1,2,21,34,109,29,54,5,7,125,91,118,123,213,0]),([w2,w8,w0,w1,w4,w69],[94,96,2,23,4,16,1,5,98,32,8,12,13,10,7,99,21,14,103,104,0]),([w14,w2,w3,w0,w1,w5,w4,w6],[4,8,1,5,3,18,95,47,92,93,91,11,36,49,100,104,94,97,164,102,0]),([w2,w3,w0,w7,w4,w18,w6],[94,91,29,6,116,5,19,11,22,3,92,93,0]),([w84,w2,w8,w0,w1,w4,w6],[98,96,2,14,6,13,9,1,19,29,7,21,59,16,95,91,102,94,104,99]),([w52,w2,w8,w1,w7,w4,w6],[109,2,6,21,20,15,5,96,102,54,29,34,126,196,48,17,136,91,92,0]),([w43,w2,w3,w0,w1,w5,w4,w6],[9,12,11,16,29,28,34,3,1,169,92,100,117,55,10,91,225]),([w19,w2,w8,w0,w1,w9,w4],[131,168,26,119,12,2,23,13,8,15,3,1,5,7,98,111,0]),([w14,w2,w3,w0,w1,w50,w4,w6],[19,8,1,34,18,28,5,95,20,91,92,11]),([w89,w2,w8,w1,w4,w6],[96,16,2,14,35,45,4,13,98,34,29,102,12,11,117,100,205,92]),([w27,w3,w0,w1,w5,w4,w10],[94,3,8,37,6,10,9,38,14,2,92,12,184,1,7,33,25,23,128,105,180,0])]
noncomputable def stop_G7x14:=[([w57,w3,w0,w9,w7,w4,w6],[98,93,15,24,20,100,3,95,8,69,117,0]),([w2,w8,w1,w50,w7,w4,w6],[196,29,14,54,15,5,30,20,94,123,1,19,98,242,7,91,95,102,0]),([w19,w2,w3,w0,w1,w67,w4],[133,4,10,1,8,130,2,9,13,285,11,12,15,39,296,30,20,27,5,66,7,19,289,100,92]),([w123,w2,w3,w0,w1,w4,w6],[93,96,91,1,6,8,19,37,34,3,7,97,112,117,120]),([w76,w3,w0,w15,w1,w4,w6],[92,91,15,16,6,1,47,101,2,28,11,68,30,227,106,39,99,112]),([w2,w3,w1,w7,w5,w4,w29],[94,2,3,17,18,6,5,23,116,10,92,14,154,48,9,11,40,35,203,0]),([w11,w3,w0,w9,w7,w4,w6],[100,10,35,4,8,18,133,20,2,24,181,107,5,44,15,91,299,0]),([w11,w2,w3,w0,w1,w5,w18],[95,12,11,63,1,13,3,14,307,97,4,22,78,56,9,58,96,91,0])]
noncomputable def stop_G7x15:=[([w2,w3,w0,w9,w7,w5,w4],[93,149,4,8,3,24,20,27,18,46,98,5,50,186,95,0]),([w2,w3,w0,w1,w9,w5,w4,w29],[6,3,27,8,17,23,28,2,10,48,46,4,64,5,36,85,7,16,35,95,295,216,97,96,92,94,100,0]),([w2,w3,w0,w1,w7,w4,w68],[94,93,2,6,14,5,11,96,91,92,107,100,102,97,101,104,0]),([w11,w2,w3,w0,w1,w5,w29],[103,8,6,201,9,17,78,18,14,26,48,98,97,96,92,105,95,0]),([w2,w8,w0,w1,w64,w4,w6],[94,125,2,9,17,111,1,14,91,44,7,110,60,15,101,104,0]),([w2,w97,w8,w0,w1,w4,w6],[98,19,111,1,8,6,240,41,45,3,5,94,7,21,104,97,102,91]),([w2,w8,w0,w1,w5,w4,w18],[94,2,3,9,4,1,32,22,144,51,12,113,13,93,60,7,74,19,103,0]),([w27,w2,w3,w0,w1,w5,w4],[94,3,8,37,6,23,51,9,14,2,7,92,12,1,30,35,96,103,105,97,130,0]),([w3,w0,w15,w1,w4,w10,w6],[92,91,16,99,1,6,101,39,11,127,3,28,128,146,106,97,112]),([w34,w3,w0,w1,w7,w5,w4],[93,94,12,2,13,3,5,23,14,20,11,92,96,91,200,97,95,0]),([w114,w2,w3,w0,w1,w4,w6],[98,96,2,19,6,31,91,1,34,3,93,7])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BL stop_G7x7) (BL stop_G7x8)))) (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BL stop_G7x12))) (BN (BL stop_G7x13) (BN (BL stop_G7x14) (BL stop_G7x15)))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12))) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)))))
noncomputable def stop_G8x0:=[([w2,w3,w0,w148,w1,w4,w6],[100,97,9,4,3,5,102,16,2,99,17,62,12,110,108,120,101]),([w2,w8,w0,w1,w5,w4],[129,2,16,23,3,4,9,22,32,111,1,10,8,13,12,14,113,7,21,15,99,144,138,0]),([w2,w3,w0,w1,w4,w169],[129,110,9,99,10,4,1,11,2,12,13,115]),([w14,w2,w3,w0,w1,w7,w4,w6],[98,236,19,13,6,18,5,3,102,155,15,20,93,68,31,91,116,92,95,0]),([w2,w3,w0,w142,w1,w4,w6],[93,97,9,27,102,39,14,4,17,48,16,110,3,19,108,120])]
noncomputable def stop_G8x1:=[([w19,w2,w3,w0,w1,w7,w4],[145,9,139,26,30,93,18,15,5,13,20,27,11,19,4,116,3,226,197,91,102,129,130,96,0]),([w2,w3,w0,w1,w9,w5,w4],[93,4,1,10,8,183,3,27,13,17,46,149,99,2,5,24,158,101,97,0]),([w17,w2,w3,w0,w1,w5],[101,10,274,1,16,97,3,28,5,13,2,11,4,18,9,12,103,95,0]),([w11,w2,w3,w0,w1,w5],[101,4,1,8,10,308,13,63,11,3,14,18,17,22,97,26,96,9,12,95,0]),([w42,w2,w3,w0,w1,w7,w4,w6],[98,93,11,50,161,18,2,6,5,3,26,97,61,10,95,110,96,306,0]),([w56,w2,w3,w0,w1,w7,w4,w6],[95,94,91,11,18,6,2,5,3,93,86,97,104,300,99,0]),([w116,w2,w3,w0,w1,w4,w6],[93,157,9,29,11,3,17,16,19,4,34,45,97,112,99,108]),([w2,w3,w0,w1,w4,w107],[99,110,137,12,11,10,246,9,96,2,1,50,40,106,115,0])]
noncomputable def stop_G8x2:=[([w2,w3,w0,w1,w154,w4,w6],[107,143,3,101,11,9,8,99,4,44,32,108,97,112]),([w2,w3,w0,w1,w63,w4,w6],[107,97,12,11,14,27,281,5,110,2,1,99,100,102,101,0]),([w17,w2,w8,w0,w1,w4,w6],[100,10,111,119,17,4,60,16,2,12,1,3,5,25,7,21,15,19,13,96,108,118,0]),([w11,w2,w8,w0,w1,w4,w6],[100,119,8,4,1,96,10,12,5,17,3,9,61,7,21,15,19,13,118,138,99,0]),([w58,w2,w8,w0,w1,w4,w6],[94,111,26,77,41,45,12,1,2,10,5,44,7,21,14,13,20,104,118,100,0]),([w2,w3,w1,w7,w4,w106,w6],[93,127,5,102,35,11,29,3,18,106,67,97,42,13,110,114,92]),([w11,w3,w0,w1,w9,w4,w6],[107,4,101,1,99,8,243,27,9,2,5,3,44,100,24,35,10,97,0]),([w91,w2,w3,w0,w1,w9,w4,w6],[98,122,15,82,45,1,7,28,101,104,100,36,24,153,156,117,106]),([w2,w3,w0,w1,w61,w4,w6],[107,14,101,4,1,319,8,99,27,9,10,24,35,96,102,112,0]),([w2,w8,w0,w1,w4,w108,w6],[96,111,4,1,5,118,60,14,32,37,29,19,7,12,53,16,97,138,94,0]),([w31,w2,w3,w1,w7,w4,w6],[133,106,51,14,15,2,107,102,11,54,7,127,67,9,83,29,114,101,92]),([w2,w3,w0,w1,w50,w7,w4,w6],[94,29,19,18,34,198,5,102,20,15,91,95,9,11,267,235,0])]
noncomputable def stop_G8x3:=[([w2,w3,w0,w15,w1,w5,w4],[129,99,10,8,4,22,1,14,2,11,92,9,103,154,97,251,17,91,101,100,0]),([w2,w3,w0,w1,w7,w4,w36,w6],[98,96,9,18,6,11,3,26,31,34,93,91,25,5,97,102,110,139,223,106,107,92,0]),([w2,w3,w0,w1,w7,w5,w4,w6],[94,116,9,4,3,18,5,11,95,2,14,92,137,71,106,102,91,134,127,99,93,139,0]),([w52,w2,w3,w0,w1,w7,w4,w6],[96,93,12,2,102,18,15,5,29,11,20,198,270,13,139,92,177,0]),([w2,w3,w0,w1,w4,w18,w6],[97,9,171,1,137,13,2,11,19,4,91,5,22,95,3,94,46,102,112,108,105,0])]
noncomputable def stop_G8x4:=[([w117,w2,w3,w0,w1,w4,w6],[95,102,27,8,93,4,7,9,87,3,10,100,1,36,49,65,108,97,120,99,112]),([w89,w2,w3,w0,w1,w4,w6],[96,99,4,2,16,7,45,14,35,102,29,12,34,13,117,120,108,202,92,0]),([w2,w3,w0,w1,w158,w4,w6],[104,110,9,34,3,7,12,11,2,28,59,45,95,10,13,1,0]),([w34,w3,w0,w1,w5,w4],[97,99,4,1,189,9,13,16,23,11,2,18,94,10,12,93,101,0]),([w2,w3,w0,w1,w4,w68],[99,110,318,1,18,9,16,101,4,2,11,94,12,115,107,0]),([w2,w3,w0,w9,w7,w4,w6],[143,3,10,15,93,2,18,8,4,24,50,20,95,29,91,114,132,160,0]),([w30,w2,w0,w1,w5,w4],[154,97,9,4,10,1,2,13,3,11,12,16,8,14,175,15,99,129,250,0]),([w2,w3,w0,w1,w4,w29,w6],[94,97,9,6,35,102,16,14,2,8,12,98,17,48,112,108,120])]
noncomputable def stop_G8x5:=[([w54,w2,w8,w0,w1,w4,w6],[113,157,9,10,118,13,12,17,14,2,19,111,93,8,7,21,0]),([w53,w2,w8,w0,w1,w4,w6],[94,111,113,4,1,29,5,12,7,21,75,96,104,134,0]),([w54,w2,w3,w0,w15,w1,w4,w6],[91,157,10,99,8,19,1,6,16,13,14,9,2,102,11,34,41,45,97,127,100,107,101,92,315,309]),([w3,w0,w1,w5,w4,w10],[97,17,146,9,16,3,10,6,7,11,38,2,14,94,12,18,8,124,25,99,0]),([w2,w3,w0,w1,w5,w4,w10],[97,17,99,146,8,18,4,7,10,51,94,124,6,11,3,12,101,0])]
noncomputable def stop_G8x6:=[([w2,w3,w0,w1,w26,w7,w4,w6],[116,233,9,30,10,50,102,27,15,20,12,5,93,91,11,230,232,0]),([w17,w2,w3,w0,w1,w7,w4,w6],[93,100,10,12,95,2,5,19,11,13,15,20,276,102,25,96,106,114,91,0]),([w11,w2,w3,w0,w1,w7,w4,w6],[93,96,4,10,95,11,9,19,31,13,15,20,100,5,61,102,114,91,139,0]),([w58,w2,w3,w0,w1,w7,w4,w6],[95,94,26,12,93,2,5,11,14,92,44,40,127,102,104,106,114,91,266,97,0]),([w2,w3,w0,w1,w9,w67,w4,w6],[98,93,11,15,20,8,6,95,100,1,91,64,2,3,153,117,185,156]),([w2,w3,w0,w1,w64,w4,w6],[107,110,11,9,303,2,45,99,101,4,5,44,1,94,112,108,102,0]),([w57,w2,w3,w0,w1,w7,w4,w6],[100,91,93,15,11,20,95,5,102,3,239,114,155,0]),([w2,w3,w0,w1,w157,w4,w6],[96,97,4,7,5,11,37,12,28,2,3,6,91,46,110,1,19,132,0]),([w2,w3,w0,w1,w5,w4,w18],[97,17,171,9,22,137,7,2,4,13,94,3,93,12,46,38,11,72,19,105,91,0])]
noncomputable def stop_G8x7:=[([w2,w3,w0,w15,w1,w5,w4,w6],[92,99,22,1,4,2,101,3,11,12,167,9,14,112,5,44,127,134,102,100,135,124,97,91,107,0]),([w19,w2,w3,w0,w1,w9,w4],[95,99,10,4,1,8,283,26,13,3,27,2,5,24,107,168,0]),([w2,w3,w0,w143,w1,w4,w6],[94,95,29,110,9,48,41,10,102,16,3,49,40,108,120,115]),([w2,w3,w0,w1,w5,w4,w29],[94,2,3,18,6,97,10,17,9,72,48,8,12,14,203,23,35,174,134,135,106,0]),([w2,w3,w0,w15,w1,w9,w4,w6],[100,3,10,107,4,8,1,99,45,15,160,29,2,24,41,156,152,322,158,206,277]),([w74,w2,w3,w0,w1,w9,w4,w6],[98,13,99,1,8,35,6,7,46,3,34,100,110,2,96,36,24,41,153,97,156,101,158,117,0]),([w71,w2,w8,w0,w1,w4,w6],[94,204,32,47,15,118,2,51,12,30,3,95,41,16,8,13,7,21,49,119,0]),([w38,w2,w8,w0,w1,w4,w6],[100,3,10,111,4,1,118,16,2,59,15,32,8,29,7,12,21,101,104,94]),([w2,w131,w3,w0,w1,w4,w6],[104,110,101,4,3,1,28,8,16,82,47,7,36,24,91,108,120,114,99,0]),([w2,w97,w3,w0,w1,w4,w6],[93,97,63,8,7,4,258,18,3,19,9,1,110,108,106,102,0])]
noncomputable def stop_G8x8:=[([w84,w2,w3,w0,w1,w4,w6],[93,11,4,27,321,19,16,10,9,41,18,96,14,95,29,99,112,98,97,108,102,0]),([w2,w3,w0,w1,w4,w69],[99,110,320,1,10,9,16,13,11,4,2,18,94,12,115,93,0]),([w43,w2,w3,w0,w1,w4,w6],[100,3,10,152,12,2,11,16,30,17,15,37,59,169,55,9,280,102,97,112,0]),([w14,w2,w3,w0,w1,w4,w6],[238,3,10,18,19,93,13,6,5,1,91,8,95,31,47,50,185,102,83,97,112,108,155,0])]
noncomputable def stop_G8x9:=[([w42,w2,w8,w0,w1,w4,w6],[111,161,113,10,4,2,5,3,12,1,13,61,7,21,26,96,100,0]),([w56,w2,w8,w0,w1,w4,w6],[94,119,1,4,14,59,2,9,37,32,12,98,10,76,7,21,111,113,99,0]),([w19,w2,w3,w0,w15,w1,w4],[145,101,8,99,10,4,13,1,16,11,19,9,2,252,3,197,130,254,97,0]),([w19,w2,w8,w0,w1,w4],[145,9,2,23,26,8,119,30,12,1,138,19,111,13,10,3,7,21,193,134,113,0]),([w2,w8,w0,w1,w4,w36,w6],[96,111,8,6,1,10,3,147,12,13,9,16,204,25,7,21,14,26,100,97,106,118,138,0]),([w3,w0,w1,w9,w4,w36,w6],[99,6,7,10,223,8,237,31,27,14,101,1,13,107,9,26,29,91,24,122,97,0]),([w2,w8,w1,w7,w4,w6],[5,15,13,106,14,29,118,32,1,4,30,21,136,9,10,20,102,24,7,34,53,213,0])]
noncomputable def stop_G8x10:=[([w2,w3,w0,w141,w1,w4,w6],[100,101,4,14,1,99,2,16,102,9,44,62,12,13,106,107,108]),([w2,w3,w0,w140,w1,w4,w6],[96,101,4,3,2,19,1,11,13,9,102,44,100,16,108,120,107]),([w2,w3,w0,w149,w1,w4,w6],[94,99,12,41,2,9,102,16,101,110,44,67,6,108,120]),([w3,w0,w1,w4,w10,w6],[97,146,1,16,2,3,10,14,6,7,11,8,94,12,18,124,112,25,101,0]),([w2,w3,w0,w1,w4,w10,w6],[101,4,1,8,146,99,18,98,7,94,3,6,91,124,112,102,97,0]),([w71,w2,w3,w0,w15,w1,w4,w6],[91,92,15,16,17,101,11,6,39,28,30,100,5,29,227,127,102,141,241,207,112,107,0]),([w53,w2,w3,w0,w1,w7,w4,w6],[94,93,29,34,18,10,92,96,5,97,11,89,129,102,104,0]),([w2,w98,w3,w0,w1,w4,w6],[96,97,99,4,1,8,31,16,7,36,91,24,3,35,110,108,120,114,0]),([w118,w2,w3,w0,w1,w4,w6],[96,99,4,10,176,2,14,102,34,22,19,29,1,7,12,13,120,108,92]),([w2,w3,w0,w1,w67,w4,w6],[143,3,10,9,102,8,29,181,152,4,15,133,1,5,11,49,65,97,112,107,100,155,108,92,0]),([w2,w3,w0,w1,w9,w5,w4,w6],[95,4,1,14,8,158,99,183,46,17,27,2,3,44,24,101,105,153,92,104,98,100,0])]
noncomputable def stop_G8x11:=[([w2,w8,w0,w1,w5,w4,w6],[94,113,9,22,4,32,1,2,8,119,3,12,7,21,14,71,144,99,111,108,138,0]),([w2,w8,w0,w1,w9,w4,w6],[143,3,10,293,2,12,8,20,118,1,111,15,29,113,32,7,49,65,107,291,119,99,101,131,0]),([w2,w3,w0,w1,w7,w5,w4],[129,2,10,3,18,93,5,4,20,116,137,9,11,92,13,154,14,15,139,96,97,99,0]),([w34,w3,w0,w1,w4,w6],[99,97,1,12,16,9,189,11,2,18,107,112,94,101,0]),([w2,w76,w3,w0,w1,w4,w6],[95,110,50,256,47,3,8,1,7,15,101,4,94,108,102,99,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5))) (BN (BN (BN (BL stop_G8x6) (BL stop_G8x7)) (BL stop_G8x8)) (BN (BL stop_G8x9) (BN (BL stop_G8x10) (BL stop_G8x11)))))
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
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7)) (LL stop_B stop_W stop_I7 stop_C8x8)) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)))))
noncomputable def stop_G9x0:=[([w2,w3,w0,w1,w7,w4,w6],[127,2,3,10,6,114,15,20,18,11,5,139,50,106,9,102,99,97,112,0]),([w2,w3,w0,w1,w5,w4],[5,135,1,8,10,3,13,99,2,14,4,97,9,11,18,17,22,129,137,12,115,0]),([w31,w2,w3,w0,w1,w4,w6],[99,106,8,51,14,101,7,2,6,1,9,32,21,127,107,114,0]),([w17,w2,w3,w0,w1,w4,w6],[99,97,17,46,4,10,279,11,27,18,9,3,5,2,25,100,12,110,101,108,106,114,107,0]),([w11,w2,w3,w0,w1,w4,w6],[99,1,8,4,101,316,63,10,11,18,35,19,13,3,9,61,12,96,97,106,114,115,107,0]),([w58,w2,w3,w0,w1,w4,w6],[99,110,41,45,302,26,4,11,115,5,2,18,112,10,12,94,108,106,114,132,107,0]),([w91,w2,w3,w0,w1,w4,w6],[110,106,47,3,45,15,1,7,2,115,101,11,14,127,261,0]),([w54,w2,w3,w0,w1,w4,w6],[97,9,17,257,13,8,114,10,14,27,18,99,4,19,56,157,108,0]),([w53,w2,w3,w0,w1,w4,w6],[97,99,4,1,9,16,247,11,2,18,112,94,12,115,135,93,0]),([w2,w3,w0,w1,w4,w108,w6],[99,4,1,114,27,260,10,50,14,97,56,9,5,96,11,41,40,110,106,115,0]),([w2,w3,w0,w1,w4,w106,w6],[99,127,2,18,6,10,3,16,5,17,56,106,13,97,110,9,48,114,115,0])]
noncomputable def stop_G9x1:=[([w19,w2,w3,w0,w1,w4],[9,27,4,1,8,290,10,15,99,115,26,13,11,19,18,145,3,226,12,97,135,0]),([w2,w3,w0,w1,w4,w36,w6],[99,4,1,8,10,284,18,3,13,63,97,7,11,14,26,110,9,25,12,96,108,93,106,114,132,115,0]),([w2,w8,w0,w1,w4,w6],[106,2,3,10,16,4,15,13,1,9,138,30,37,32,8,12,14,118,21,120,115,0]),([w2,w3,w0,w1,w9,w4,w6],[6,1,3,10,95,294,2,8,20,114,15,99,4,27,143,29,7,97,24,49,65,112,101,93,0]),([w42,w2,w3,w0,w1,w4,w6],[99,97,4,1,16,305,10,27,11,5,3,18,9,2,61,12,161,26,132,93,110,0]),([w56,w2,w3,w0,w1,w4,w6],[101,4,1,3,16,301,14,5,112,99,2,11,18,97,9,12,115,94,95,0]),([w2,w3,w0,w15,w1,w4,w6],[106,3,10,16,2,15,13,6,99,8,1,206,9,11,14,152,127,102,100,97,112,101,0]),([w74,w2,w3,w0,w1,w4,w6],[97,106,31,37,10,1,3,13,7,2,8,35,11,99,127,56,176,0]),([w71,w2,w3,w0,w1,w4,w6],[110,47,41,207,15,50,3,114,2,8,115,101,4,108,106,94,0]),([w2,w3,w0,w1,w5,w4,w6],[97,9,17,22,135,8,3,7,4,11,101,5,2,112,18,14,137,12,94,115,108,106,99,0]),([w38,w2,w3,w0,w1,w4,w6],[99,1,4,101,16,3,282,10,114,27,18,8,2,100,106,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w2,w3,w0,w1,w4,w6],[5,120,1,16,15,13,3,10,2,6,115,11,37,106,7,114,8,9,12,18,17,14,30,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (4457192504350154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 82220689415003838164879173304899018
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨1, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨5, by omega⟩ ⟨21, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨21, by omega⟩ ⟨53, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨1, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨5, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨21, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨53, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127309__k13

theorem PEqualNP.Outside.V_meta_127309__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4457192504350154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4457192504350154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127309__k13.Main.upper, PEqualNP.Outside.V_meta_127309__k13.LB.lower⟩
