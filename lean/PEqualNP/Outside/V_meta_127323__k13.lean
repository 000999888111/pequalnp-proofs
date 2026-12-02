import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127323__k13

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

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Transfer


namespace Cof0
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xfafafafafafafafafafafafafafafafa
def w6:=0xffccffccffccffccffccffccffccffcc
def w7:=0xcccc0000cccc0000cccc0000cccc0000
def w8:=0xf000f000f000f000f000f000f000f00
def w9:=0xf0f00000f0f00000f0f00000f0f00000
def w10:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w11:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w12:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w13:=0x33003300330033003300330033003300
def w14:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w15:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w16:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w17:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w18:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w19:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w20:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w21:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w22:=0x55445544554455445544554455445544
def w23:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w24:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w25:=0x44444444444444444444444444444444
def w26:=0x3030f0f03030f0f03030f0f03030f0f0
def w27:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w28:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w29:=0xf5c4f5c4f5c4f5c4f5c4f5c4f5c4f5c4
def w30:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w31:=0x3f003f003f003f003f003f003f003f00
def w32:=0x55005500550055005500550055005500
def w33:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w34:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w35:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w36:=0x32323232323232323232323232323232
def w37:=0x3300ffcc3300ffcc3300ffcc3300ffcc
def w38:=0xf000f000f000f000f000f000f000f000
def w39:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w40:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w41:=0xf0cffcc0f0cffcc0f0cffcc0f0cffcc
def w42:=0xc0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c4
def w43:=0xf500f500f500f500f500f500f500f500
def w44:=0x30303030303030303030303030303030
def w45:=0x50505050505050505050505050505050
def w46:=0xf0ccf0ccf0ccf0ccf0ccf0ccf0ccf0cc
def w47:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w48:=0xf300f300f300f300f300f300f300f300
def w49:=0xfafa0000fafa0000fafa0000fafa0000
def w50:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w51:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w52:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w53:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w54:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w55:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w56:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w57:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w58:=0xf5f4f5f4f5f4f5f4f5f4f5f4f5f4f5f4
def w59:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w60:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w61:=0xee00ee00ee00ee00ee00ee00ee00ee
def w62:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w63:=0xa080a080a080a080a080a080a080a08
def w64:=0x54545454545454545454545454545454
def w65:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w66:=0xf3f30000f3f30000f3f30000f3f30000
def w67:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w68:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w69:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w70:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w71:=0xf000f000f000f000f000f000f000f0
def w72:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w73:=0x4040404040404040404040404040404
def w74:=0x4cc04cc04cc04cc04cc04cc04cc04cc
def w75:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w76:=0x33223322332233223322332233223322
def w77:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w78:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w79:=0xddccddccddccddccddccddccddccddcc
def w80:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w81:=0xfefefefefefefefefefefefefefefefe
def w82:=0x3232fafa3232fafa3232fafa3232fafa
def w83:=0x33303330333033303330333033303330
def w84:=0xbabababababababababababababababa
def w85:=0xc0cc0000c0cc0000c0cc0000c0cc0000
def w86:=0xf3f03300f3f03300f3f03300f3f03300
def w87:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w88:=0xfffafffafffafffafffafffafffafffa
def w89:=0x5000500050005000500050005000500
def w90:=0x5040504050405040504050405040504
def w91:=0xc000c000c000c000c000c000c000c00
def w92:=0xc00cccc0c00cccc0c00cccc0c00cccc
def w93:=0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def w94:=0x3f0c3f0c3f0c3f0c3f0c3f0c3f0c3f0c
def w95:=0x45444544454445444544454445444544
def w96:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w97:=0xc5c4c5c4c5c4c5c4c5c4c5c4c5c4c5c4
def w98:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w99:=0xccff0000ccff0000ccff0000ccff0000
def w100:=0xcfcc0f0ccfcc0f0ccfcc0f0ccfcc0f0c
def w101:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w102:=0xf0c00000f0c00000f0c00000f0c00000
def w103:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w104:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w105:=0xfe00fe00fe00fe00fe00fe00fe00fe00
def w106:=0xc00cc000c00cc000c00cc000c00cc
def w107:=0x3000300030003000300030003000300
def w108:=0x3020302030203020302030203020302
def w109:=0x404cccc0404cccc0404cccc0404cccc
def w110:=0x5fa05fa05fa05fa05fa05fa05fa05fa
def w111:=0xa000a000a000a000a000a000a000a00
def w112:=0xc00cc000c00cc000c00cc000c00cc00
def w113:=0x3000f0f03000f0f03000f0f03000f0f0
def w114:=0x33023302330233023302330233023302
def w115:=0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a
def w116:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w117:=0x55545554555455545554555455545554
def w118:=0x88888888888888888888888888888888
def w119:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w120:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w121:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w122:=0xc0c40000c0c40000c0c40000c0c40000
def w123:=0xc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc
def w124:=0xcc04cc04cc04cc04cc04cc04cc04cc04
def w125:=0xcdcccdcccdcccdcccdcccdcccdcccdcc
def w126:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w127:=0xf0f30000f0f30000f0f30000f0f30000
def w128:=0xf3003300f3003300f3003300f3003300
def w129:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0
def w130:=0xfa08fa08fa08fa08fa08fa08fa08fa08
def w131:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w132:=0xff04ff04ff04ff04ff04ff04ff04ff04
def w133:=0xff0cffccff0cffccff0cffccff0cffcc
def w134:=0xff54ff54ff54ff54ff54ff54ff54ff54
def w135:=0xffc4ffc4ffc4ffc4ffc4ffc4ffc4ffc4
def w136:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w137:=0xa000a000a000a000a000a000a000a
def w138:=0xc000c000c000c000c000c000c000c
def w139:=0xcc0cc000cc0cc000cc0cc000cc0cc
def w140:=0x3e003e003e003e003e003e003e003e
def w141:=0x440044004400440044004400440044
def w142:=0xc800c800c800c800c800c800c800c8
def w143:=0xea00ea00ea00ea00ea00ea00ea00ea
def w144:=0x2020202020202020202020202020202
def w145:=0x4044444040444440404444404044444
def w146:=0x5045544050455440504554405045544
def w147:=0x504f5c40504f5c40504f5c40504f5c4
def w148:=0xa08aa880a08aa880a08aa880a08aa88
def w149:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a
def w150:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w151:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c
def w152:=0xd0cddcc0d0cddcc0d0cddcc0d0cddcc
def w153:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w154:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w155:=0xf0ccfcc0f0ccfcc0f0ccfcc0f0ccfcc
def w156:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w157:=0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc
def w158:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w159:=0x11001100110011001100110011001100
def w160:=0x22222222222222222222222222222222
def w161:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w162:=0x31003100310031003100310031003100
def w163:=0x3100f5c43100f5c43100f5c43100f5c4
def w164:=0x3130f5f03130f5f03130f5f03130f5f0
def w165:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w166:=0x330c33cc330c33cc330c33cc330c33cc
def w167:=0x3330fff03330fff03330fff03330fff0
def w168:=0x3c3cfcfc3c3cfcfc3c3cfcfc3c3cfcfc
def w169:=0x3e003e003e003e003e003e003e003e00
def w170:=0x3f0cffcc3f0cffcc3f0cffcc3f0cffcc
def w171:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w172:=0x40cc40cc40cc40cc40cc40cc40cc40cc
def w173:=0x44004400440044004400440044004400
def w174:=0x44f444f444f444f444f444f444f444f4
def w175:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w176:=0x55045504550455045504550455045504
def w177:=0x55045544550455445504554455045544
def w178:=0x55405540554055405540554055405540
def w179:=0x55505550555055505550555055505550
def w180:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w181:=0x8a888a888a888a888a888a888a888a88
def w182:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w183:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w184:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w185:=0xab00ab00ab00ab00ab00ab00ab00ab00
def w186:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w187:=0xaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeee
def w188:=0xaf00af00af00af00af00af00af00af00
def w189:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w190:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w191:=0xba00ba00ba00ba00ba00ba00ba00ba00
def w192:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w193:=0xbfaabfaabfaabfaabfaabfaabfaabfaa
def w194:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w195:=0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0
def w196:=0xc800c800c800c800c800c800c800c800
def w197:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w198:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w199:=0xcd00cd00cd00cd00cd00cd00cd00cd00
def w200:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w201:=0xcfce0f0acfce0f0acfce0f0acfce0f0a
def w202:=0xcfcecfcecfcecfcecfcecfcecfcecfce
def w203:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w204:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w205:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w206:=0xea00ea00ea00ea00ea00ea00ea00ea00
def w207:=0xecececececececececececececececec
def w208:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w209:=0xeeee0000eeee0000eeee0000eeee0000
def w210:=0xf030f030f030f030f030f030f030f030
def w211:=0xf050f050f050f050f050f050f050f050
def w212:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w213:=0xf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3cc
def w214:=0xf3f23322f3f23322f3f23322f3f23322
def w215:=0xf3f2f3f2f3f2f3f2f3f2f3f2f3f2f3f2
def w216:=0xf444f444f444f444f444f444f444f444
def w217:=0xf504f504f504f504f504f504f504f504
def w218:=0xf5c40000f5c40000f5c40000f5c40000
def w219:=0xfabafabafabafabafabafabafabafaba
def w220:=0xfac0fac0fac0fac0fac0fac0fac0fac0
def w221:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w222:=0xfb00fb00fb00fb00fb00fb00fb00fb00
def w223:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w224:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w225:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w226:=0xfd00fd00fd00fd00fd00fd00fd00fd00
def w227:=0xff02ff02ff02ff02ff02ff02ff02ff02
def w228:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w229:=0xff32ff32ff32ff32ff32ff32ff32ff32
def w230:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w231:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w232:=0xfff00000fff00000fff00000fff00000
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w3,w207,w1],[3,2,6,5,1]),([w78,w2,w1],[1,2,5,6]),([w3,w2,w212],[1,2,4,3,6]),([w3,w2,w203],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w17,w44,w3],[1,2,9]),([w3,w190,w2],[2,1,3,4,5]),([w3,w34,w1],[1,4,3,5,6]),([w2,w55,w1],[1,2,4,6,5]),([w175,w3,w1],[1,2,4,3]),([w161,w2,w1],[1,2,4,3]),([w3,w2,w80],[1,4,3,2,6]),([w36,w3,w1],[3,4,1,2]),([w64,w2,w1],[1,2,3,4]),([w118,w33,w1],[6,5,7]),([w11,w45,w2],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w119,w3,w2,w1],[3,4,1,6,2,8,5,0]),([w11,w3,w2,w1],[3,4,2,6,5,1,0]),([w45,w3,w2,w1],[4,3,1,5,2,6,0]),([w3,w2,w1,w5],[4,3,1,8,6,2,5,0]),([w44,w3,w2,w1],[2,1,3,5,4,6,0]),([w3,w2,w1,w16],[1,2,9,3,6,4,5,0]),([w3,w12,w2,w1],[1,2,3,6,9,5,4,0]),([w17,w3,w2,w1],[1,2,4,6,5,3,0]),([w118,w3,w2,w1],[5,6,2,4,3,1,0]),([w3,w2,w33,w1],[6,5,2,4,1,3,0]),([w160,w3,w2,w1],[5,6,1,4,3,2,7,0]),([w25,w3,w2,w1],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w3,w2,w1],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x98989898989898989898989898989898
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (4,5)) (RL (4,0))) (RL (4,6))) (RN (RL (3,2)) (RL (3,1)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w36,w3],[3,1,2]),([w64,w2],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w3,w2,w16],[1,2,5,4,0]),([w44,w3,w2],[2,1,3]),([w3,w2,w5],[4,3,2,5,0]),([w45,w3,w2],[4,3,1])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w2,w1],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w3,w2,w1],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x9a809a809a809a809a809a809a809a8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=1) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(1,3,2)]))) (RL (0,[(0,0,2)]))) (RN (RN (RL (0,[(2,0,1),(3,3,2)])) (RL (1,[(3,1,2)]))) (RL (0,[(1,0,2),(2,3,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,2)]))) (RL (0,[(2,0,1)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(3,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2),(1,3,1)]))) (RL (0,[(2,0,2)]))) (RN (RL (1,[(1,0,2),(2,3,1)])) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(3,0,2)]))) (RL (0,[(1,0,1)]))) (RN (RL (1,[(1,1,2),(2,3,0)])) (RL (0,[(1,1,2)]))))))
def s4_t : Tabs := (21,27,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (8,10)) (RL (7,6))) (RN (RL (5,1)) (RL (11,1)))) (RN (RN (RL (8,0)) (RL (7,10))) (RL (11,12)))) (RN (RN (RN (RL (3,1)) (RL (3,15))) (RN (RL (11,15)) (RL (8,4)))) (RN (RN (RL (8,9)) (RL (5,13))) (RL (11,2))))) (RN (RN (RN (RN (RL (5,4)) (RL (3,0))) (RN (RL (3,2)) (RL (7,13)))) (RN (RN (RL (7,15)) (RL (11,10))) (RL (8,1)))) (RN (RN (RN (RL (8,12)) (RL (5,0))) (RL (11,9))) (RN (RN (RL (11,13)) (RL (8,2))) (RL (11,6)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w43,w104],[2,1])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w78,w43,w16],[5,8,3]),([w64,w43,w16],[5,8,2,1,35]),([w43,w16,w30],[3,1,2,28,0]),([w11,w104,w0],[2,5,13,1,29,0]),([w11,w16,w134],[1,3,2,10,35])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w3,w1,w16,w226],[10,5,6,2,1,3,4]),([w11,w64,w16,w0],[5,8,12,10,9,1,2,3,0]),([w40,w3,w16,w0],[8,1,2,7,3,28,30]),([w117,w1,w16,w0],[2,7,6,1,4,8,3,35]),([w3,w1,w104,w0],[8,1,5,6,7,29,30,0]),([w3,w67,w16,w0],[2,1,3,6,10,15,28,32]),([w78,w1,w81,w0],[5,6,2,12,18,4]),([w3,w1,w16,w134],[5,6,13,1,8,4,29,0]),([w3,w185,w1,w16],[2,7,6,5,9])]
noncomputable def s4_G3x1:=[([w40,w3,w2,w70],[2,3,7,11,4,1,26,6,28]),([w35,w11,w16,w0],[1,3,13,2,6,5,16,28]),([w108,w40,w3,w0],[2,7,6,1,3,8,30,33]),([w114,w3,w1,w0],[2,7,1,4,6,8,30,33]),([w108,w3,w1,w0],[2,7,6,1,4,3,8,33]),([w11,w3,w43,w16],[1,3,6,10,8,28]),([w62,w8,w3,w16],[7,2,4,3,8,1,41]),([w11,w16,w0,w30],[1,3,14,13,10,2,5,0])]
noncomputable def s4_G3x2:=[([w11,w78,w16,w0],[8,5,7,6,29,0]),([w35,w11,w8,w2],[3,1,2,4,21,28,29]),([w11,w3,w16,w70],[1,3,6,5,13,32]),([w35,w8,w3,w16],[1,3,5,8,2,31]),([w8,w3,w69,w16],[2,8,5,22,7,1]),([w3,w1,w16,w227],[10,6,7,2,1,4,8,3,28]),([w3,w103,w16,w0],[2,7,1,3,8,28]),([w3,w43,w16],[2,8,5,1,3,34,0]),([w8,w52,w3,w16],[5,8,1,12,7]),([w3,w1,w215,w0],[10,2,7,9,4,1,8,30]),([w180,w2,w1,w0],[1,10,4,2,3,9,8,29])]
noncomputable def s4_G3x3:=[([w2,w1,w43,w30],[1,4,3,2,10,9,28,0]),([w3,w43,w16,w0],[2,1,3,13,16,5,28,0]),([w111,w3,w16,w0],[1,3,2,13,8,14,5,32]),([w120,w3,w16,w0],[1,3,5,2,8,13,16,28]),([w114,w3,w1,w70],[2,7,4,11,6,30,33]),([w184,w1,w16,w0],[2,7,5,6,4])]
noncomputable def s4_D3:=(BN (BN (BL s4_G3x0) (BL s4_G3x1)) (BN (BL s4_G3x2) (BL s4_G3x3)))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1)) (LN (LL s4_B s4_W s4_I2 s4_C3x2) (LL s4_B s4_W s4_I2 s4_C3x3)))
noncomputable def s4_G4x0:=[([w3,w2,w1,w70],[2,1,4,6,7,11,3,31,17,44,0]),([w40,w3,w2,w1,w0],[1,2,7,6,3,31,40,29,0]),([w137,w3,w2,w1,w0],[3,1,4,2,7,10,9,11,5,6,31]),([w183,w3,w2,w1,w0],[12,11,5,6,4,1,2]),([w11,w3,w2,w1,w43],[1,3,4,2,31,10,9,20,29,0])]
noncomputable def s4_G4x1:=[([w52,w3,w1,w16,w0],[8,1,12,5,10,7,6,2,14,4,3,28,0]),([w35,w3,w1,w16,w0],[8,1,3,5,7,2,6,15,4,28,0]),([w64,w3,w1,w16,w0],[5,6,8,7,2,1,18,9,28,30,29,0]),([w11,w3,w16,w0],[1,3,5,6,8,2,28,30,0]),([w3,w1,w16,w0,w30],[8,1,3,7,6,14,2,4,5,31,0]),([w3,w1,w16,w81,w0],[6,5,10,2,7,9,38,29,0]),([w32,w3,w1,w16,w0],[8,1,3,10,6,7,5,2,15,4,34,0]),([w107,w3,w1,w16,w0],[2,7,6,5,9,8,3,25,43,48])]
noncomputable def s4_G4x2:=[([w3,w2,w1,w67,w0],[2,1,6,10,3,4,15,27,29,32,28,0]),([w3,w2,w1,w221,w0],[2,5,6,10,1,12,8,4,45]),([w11,w2,w1,w0,w30],[1,4,3,6,2,14,10,17,21,5,29,28,0]),([w3,w1,w69,w16,w0],[10,8,22,7,5,2,9,1,6,24,3,28,30,0]),([w52,w3,w2,w1,w21],[1,11,4,12,10,2,3,7,9,34]),([w35,w3,w2,w1,w21],[1,3,4,5,11,6,2,29,9,28]),([w35,w11,w2,w1,w0],[3,1,4,7,2,5,15,28,29,0]),([w3,w2,w1,w0,w70],[2,3,4,7,1,11,19,5,31,30,29,0])]
noncomputable def s4_G4x3:=[([w62,w3,w1,w16,w0],[7,2,8,5,3,6,4,1,25,28,30,0]),([w78,w3,w1,w16,w0],[5,6,8,7,2,1,4,28,30,29,0]),([w144,w3,w1,w16,w0],[5,6,10,2,7,1,18,4,39,0])]
noncomputable def s4_G4x4:=[([w11,w8,w3,w2,w0],[1,3,4,6,9,2,19,29,28,0]),([w35,w2,w1,w5,w0],[3,1,9,5,2,10,29,13,4,16,28]),([w35,w32,w2,w1,w0],[1,4,3,9,5,8,29,0]),([w111,w3,w2,w1,w0],[12,10,5,1,4,9,7,11,14,3,32,0]),([w3,w2,w1,w43],[2,1,4,3,9,34,32,29,0]),([w120,w3,w2,w1,w0],[3,9,1,4,5,6,2,0]),([w76,w3,w1,w0],[10,11,6,1,7,4,23,9,17,29,30,33,0]),([w11,w3,w2,w1,w70],[1,6,3,4,2,7,11,20,32,28,0]),([w35,w52,w2,w1,w0],[1,4,3,9,11,12,29]),([w3,w2,w1,w103,w0],[2,3,7,1,6,5,9,4,0]),([w3,w1,w16,w0,w136],[10,7,8,6,2,1,4,24,5,42,41,0])]
noncomputable def s4_G4x5:=[([w3,w2,w1,w43,w0],[2,1,4,3,9,15,5,29,28,0]),([w8,w52,w3,w2,w1],[1,5,9,12,6,10,3,4,7,2,28,29,0]),([w40,w3,w2,w0],[2,1,6,4,7,3,40,29,28,8,31,0]),([w28,w3,w2,w1,w0],[7,3,2,1,9,4,8,29]),([w8,w3,w16,w0],[2,7,3,1,8,6,28,30,0]),([w35,w8,w3,w2,w1],[1,3,9,7,2,6,5,4,31,29,0]),([w52,w2,w1,w0,w30],[1,4,11,12,3,2,10,9,5,29,0]),([w8,w3,w2,w0,w21],[2,3,1,7,10,28]),([w3,w2,w1,w20,w0],[2,1,9,11,12,5,29,10,7,3])]
noncomputable def s4_D4:=(BN (BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BL s4_G4x2)) (BN (BN (BL s4_G4x3) (BL s4_G4x4)) (BL s4_G4x5)))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LL s4_B s4_W s4_I3 s4_C4x2)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x3) (LL s4_B s4_W s4_I3 s4_C4x4)) (LL s4_B s4_W s4_I3 s4_C4x5)))
noncomputable def s4_G5x0:=[([w3,w2,w1,w0,w21],[2,1,10,3,11,6,4,28,7,23,43,9,29,0]),([w3,w1,w16,w0],[2,7,5,6,28,1,3,8,30,0]),([w52,w3,w2,w1,w0],[1,4,11,12,5,10,2,3,9,36,29,7,14,28,37,0]),([w35,w3,w2,w1,w0],[1,4,3,9,7,5,37,29,2,15,8,28,36,0]),([w11,w3,w2,w1,w0],[1,5,3,6,4,2,28,38,29,0]),([w3,w2,w1,w0,w30],[1,4,29,6,7,46,9,14,2,8,3,31,5,28,37,0]),([w32,w3,w2,w1,w0],[1,4,3,9,10,6,29,47,7,5,2,15,8,34,36,0]),([w3,w2,w1,w5,w0],[1,5,3,29,11,9,2,28,39,4,0]),([w8,w3,w2,w1,w0],[2,3,7,1,9,6,28,42,4,29,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w3,w2,w1,w0],[2,1,4,5,6,30,9,7,3,28,8,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x18b818b818b818b818b818b818b818b8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D4 : BTree StP := BL []
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := levelEmpty
noncomputable def s5_G5x0:=[([w3,w2,w1,w0],[1])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0xacacacacacacacacacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w3,w2,w1],[2,4,5,1,3,6])]
noncomputable def s6_D2:=(BL s6_G2x0)
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0xead8ead8ead8ead8ead8ead8ead8ead8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,2,0])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,2)]))))
def s7_t : Tabs := (5,15,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (14,12)) (RL (4,12))) (RN (RL (9,1)) (RL (7,5)))) (RN (RN (RL (4,5)) (RL (13,5))) (RN (RL (14,10)) (RL (7,2))))) (RN (RN (RN (RL (3,1)) (RL (9,12))) (RN (RL (9,8)) (RL (4,1)))) (RN (RN (RL (3,2)) (RL (6,2))) (RL (4,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w3,w2,w211,w0],[1,2,4,5,9,3,16]),([w45,w2,w5,w0],[1,2,6,4,3,10,17]),([w3,w2,w103,w0],[3,2,11,6,1,12,7,17]),([w3,w2,w20,w5],[2,1,3,10,4,8,12,7]),([w36,w3,w1,w0],[3,1,2,5,9,4]),([w76,w3,w1,w0],[2,1,4,8,5,10,6,11]),([w36,w3,w5,w0],[5,1,2,3,4,10,12,7,17]),([w28,w3,w2,w1],[3,2,1,6,11,16]),([w28,w3,w2,w5],[1,2,10,3,8,6,7,20])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w3,w2,w5,w0],[1,9,2,12,3,5,7,19,10,4,18,0]),([w3,w2,w1,w0,w21],[3,2,1,4,11,6,7,5,16]),([w45,w3,w2,w1,w0],[1,2,9,5,3,8,4,15,0]),([w35,w3,w2,w1,w0],[2,1,8,6,9,5,10,7,16,0]),([w45,w3,w2,w0],[2,1,5,9,12,6,4,7,19,18,0]),([w119,w3,w2,w1,w0],[13,5,1,11,8,4,3,14,6,2,18]),([w11,w3,w2,w1,w0],[2,1,5,9,4,8,3,15,19]),([w3,w2,w1,w0,w30],[1,8,2,7,6,10,16,9,17,0]),([w71,w3,w2,w1,w0],[4,13,3,1,5,2,11,6,7,16]),([w3,w2,w1,w5,w0],[2,5,1,9,3,14,4,8,17,16,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w3,w2,w1,w0],[3,1,2,8,9,17,5,6,7,16,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x28a028a028a028a028a028a028a028a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (9,8)) (RL (9,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RN (RL (1,5)) (RL (3,11))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w3,w2,w1,w0],[1,4,5,6,2,3,7,8])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def stop_T : Nat := 0x3a04fac43a04fac43a04fac43a04fac4
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,6,22)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[3,0,2,1]),(0x55555555555555555555555555555555,6,[2,3,1,4]),(0xffff0000ffff0000ffff0000ffff,6,[3,2,1,0]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,3,1]),(0xf0f00000f0f00000f0f00000f0f,4,[0,3,1]),(0x55550000555500005555000055550000,5,[2,3,1]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[3,1,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0x88888888888888888888888888888888,3,[3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,2,0,4]),(0x50505050505050505050505050505050,3,[3,1,4]),(0xff000000ff000000ff000000ff000000,3,[0,2,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,mkSlice (w:=16) stop_B s1_B s1_L rfl,mkSlice (w:=5) stop_B s3_B s3_L rfl,mkSlice (w:=10) stop_B s3_B s3_L rfl,mkSlice (w:=3) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=4) stop_B s3_B s3_L rfl,mkSlice (w:=24) stop_B s3_B s3_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,0,3),(2,0,3)]))) (RL (5,[(2,0,2)]))) (RN (RL (0,[(1,1,2),(3,0,3)])) (RL (0,[(1,0,3),(2,4,1),(1,2,5)])))) (RN (RN (RN (RL (3,[(1,1,2),(2,3,0)])) (RL (4,[(1,0,2),(2,3,1)]))) (RL (2,[(1,0,3),(2,4,1)]))) (RN (RL (1,[(1,1,2),(0,2,3)])) (RL (0,[(1,1,2),(2,0,2),(0,5,3)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,1),(2,4,3)]))) (RL (0,[(3,0,3)]))) (RN (RL (5,[(2,0,1)])) (RL (0,[(3,2,3),(2,0,2),(2,0,3)])))) (RN (RN (RN (RL (2,[(1,0,2),(3,1,4)])) (RL (0,[(3,2,3),(0,0,3)]))) (RL (3,[(1,0,2),(2,3,1)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(0,0,3),(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,2),(1,0,3),(0,4,5)]))) (RL (0,[(1,0,3)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(0,0,3),(1,0,3),(3,4,5)])))) (RN (RN (RN (RL (0,[(2,0,2),(1,4,3)])) (RL (0,[(1,1,2),(3,0,4),(2,3,5)]))) (RL (0,[(1,1,2),(1,0,3),(2,0,2)]))) (RN (RL (2,[(1,0,2),(0,3,4)])) (RL (0,[(1,2,3),(0,4,0)]))))) (RN (RN (RN (RN (RL (4,[(1,1,2)])) (RL (0,[(2,0,1),(1,4,2)]))) (RL (0,[(2,1,2),(1,0,3),(2,5,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(1,0,1),(2,4,2),(2,3,5)])))) (RN (RN (RL (0,[(1,0,3),(2,0,2)])) (RL (1,[(0,0,2),(1,4,1)]))) (RN (RL (0,[(1,1,2),(3,0,4)])) (RL (0,[(1,1,3),(2,4,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(0,3,4)]))) (RL (0,[(2,0,3)]))) (RN (RL (0,[(1,1,2),(2,0,3)])) (RL (0,[(3,1,3),(1,4,2)])))) (RN (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(3,1,3),(3,4,0)]))) (RL (2,[(2,0,3),(3,4,2)]))) (RN (RL (2,[(1,2,3)])) (RL (0,[(2,1,2),(1,0,3),(3,4,5)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,1),(1,4,3)]))) (RL (0,[(2,0,2),(2,0,3)]))) (RN (RL (1,[(0,0,3),(3,4,2)])) (RL (0,[(1,1,2),(1,0,3),(0,4,5),(2,0,2)])))) (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,3),(2,1,2)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(1,1,3),(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,1,2),(1,0,3),(2,0,2),(3,6,3)]))) (RL (2,[(2,0,3)]))) (RN (RL (3,[(1,0,2)])) (RL (0,[(3,2,3),(3,4,0)])))) (RN (RN (RN (RL (0,[(1,0,3),(2,0,2),(3,5,3)])) (RL (1,[(1,0,2)]))) (RL (0,[(1,1,2),(2,0,3),(2,0,2)]))) (RN (RL (2,[(1,0,2),(3,0,2)])) (RL (2,[(0,2,3)]))))) (RN (RN (RN (RN (RL (3,[(3,1,2)])) (RL (0,[(3,2,3),(2,0,2)]))) (RL (1,[(1,1,2),(0,4,3)]))) (RN (RL (1,[(3,1,2),(0,2,3)])) (RL (0,[(2,0,3),(1,0,2)])))) (RN (RN (RL (0,[(1,1,2),(3,2,3)])) (RL (0,[(2,1,2),(1,4,3)]))) (RN (RL (0,[(1,2,3)])) (RL (2,[(0,1,2),(3,4,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,0,3),(1,4,2)]))) (RL (0,[(1,1,2),(0,2,3),(3,0,3)]))) (RN (RL (1,[(2,1,2)])) (RL (0,[(1,0,3),(0,4,1),(0,2,4)])))) (RN (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(3,1,3)]))) (RL (2,[(2,0,3),(1,4,2)]))) (RN (RL (0,[(1,0,3),(2,1,2)])) (RL (0,[(1,1,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(2,4,2)]))) (RL (0,[(0,0,3)]))) (RN (RL (1,[(1,1,2),(0,4,0)])) (RL (0,[(1,0,3),(2,4,2),(0,1,5)])))) (RN (RN (RL (2,[(2,0,2)])) (RL (2,[(2,2,3)]))) (RN (RL (0,[(1,0,2)])) (RL (2,[(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2),(1,0,3),(2,0,2),(3,6,3),(0,4,5)]))) (RL (0,[(1,1,2),(2,0,2)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(3,2,3),(1,4,0)])))) (RN (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(1,2,3),(2,4,0)]))) (RL (0,[(2,0,3),(2,1,2)]))) (RN (RL (2,[(3,1,3),(1,0,2),(3,4,5)])) (RL (0,[(0,0,3),(3,0,3)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2)])) (RL (0,[(1,1,2),(3,3,4)]))) (RL (1,[(0,0,2),(3,4,1)]))) (RN (RL (0,[(1,1,2),(0,0,3)])) (RL (5,[(0,0,1)])))) (RN (RN (RL (0,[(2,0,2),(3,4,3)])) (RL (5,[(0,0,2)]))) (RN (RL (0,[(2,0,3),(1,4,2)])) (RL (0,[(1,0,2),(0,4,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2),(1,0,1),(2,5,2),(2,3,6)]))) (RL (1,[(0,0,3),(0,0,1)]))) (RN (RL (1,[(0,1,2)])) (RL (0,[(0,0,3),(1,0,3)])))) (RN (RN (RN (RL (4,[(1,1,2),(2,3,0)])) (RL (0,[(3,1,3),(1,4,0)]))) (RL (4,[(1,0,2)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(3,0,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (3,[(1,1,2)])) (RL (0,[(2,0,1),(3,4,3)]))) (RL (0,[(1,0,2),(2,4,3)]))) (RN (RL (3,[(3,0,2)])) (RL (0,[(1,1,3)])))) (RN (RN (RL (0,[(1,0,3),(2,4,1)])) (RL (1,[(0,0,3)]))) (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (0,[(1,0,3),(0,1,4)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,0,1),(0,4,3)]))) (RL (0,[(2,0,2),(0,4,3)]))) (RN (RL (2,[(1,0,2),(3,3,4)])) (RL (0,[(3,2,3),(2,0,3)])))) (RN (RN (RN (RL (0,[(1,0,3),(2,4,2)])) (RL (1,[(0,2,3),(0,4,0)]))) (RL (4,[(3,0,2)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(1,1,3),(2,4,0)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,2),(3,2,3),(0,0,3)]))) (RL (2,[(1,0,3)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(1,1,2),(2,0,2),(3,5,3)])))) (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(1,1,2),(3,2,3),(3,5,0)]))) (RN (RL (0,[(3,1,3),(0,0,3)])) (RL (0,[(2,1,3)])))))))))
def stop_t : Tabs := (153,64,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (13,3))) (RN (RL (25,17)) (RL (13,5)))) (RN (RN (RL (2,0)) (RL (28,20))) (RN (RL (14,30)) (RL (6,30))))) (RN (RN (RN (RL (2,10)) (RL (2,4))) (RN (RL (27,31)) (RL (13,8)))) (RN (RN (RL (18,19)) (RL (27,26))) (RN (RL (11,10)) (RL (28,31)))))) (RN (RN (RN (RN (RL (7,3)) (RL (13,20))) (RN (RL (12,5)) (RL (15,31)))) (RN (RN (RL (12,8)) (RL (15,3))) (RN (RL (18,26)) (RL (18,4))))) (RN (RN (RN (RL (2,3)) (RL (27,17))) (RN (RL (28,24)) (RL (18,8)))) (RN (RN (RL (12,4)) (RL (11,8))) (RN (RL (11,3)) (RL (29,21))))))) (RN (RN (RN (RN (RN (RL (29,31)) (RL (7,23))) (RN (RL (2,1)) (RL (7,4)))) (RN (RN (RL (7,5)) (RL (28,22))) (RN (RL (14,4)) (RL (14,22))))) (RN (RN (RN (RL (9,1)) (RL (12,20))) (RN (RL (28,30)) (RL (13,19)))) (RN (RN (RL (15,30)) (RL (25,31))) (RN (RL (6,4)) (RL (29,30)))))) (RN (RN (RN (RN (RL (6,22)) (RL (11,1))) (RN (RL (2,8)) (RL (9,4)))) (RN (RN (RL (14,10)) (RL (28,21))) (RN (RL (25,24)) (RL (2,16))))) (RN (RN (RN (RL (18,22)) (RL (6,0))) (RN (RL (18,16)) (RL (9,5)))) (RN (RN (RL (27,30)) (RL (9,0))) (RN (RL (28,26)) (RL (6,23)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D1 : BTree StP := BL []
theorem stop_I1 : LevelNT true stop_T 1 stop_D1 := levelEmpty
noncomputable def stop_G2x0:=[([w42,w220,w4],[2,18,1,28])]
noncomputable def stop_D2:=(BL stop_G2x0)
theorem stop_C2x0 : K true stop_T stop_t 1 stop_D1 stop_G2x0 = true := rfl
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := (LL stop_B stop_W stop_I1 stop_C2x0)
noncomputable def stop_G3x0:=[([w63,w15,w37,w0],[10,5,1,13,12,8,2,66]),([w122,w42,w5,w0],[1,8,6,14,4,5,75,70]),([w15,w7,w29,w0],[12,1,8,13,5,2,4,66]),([w2,w9,w68,w21],[18,2,7,4,23,67,171]),([w18,w1,w68,w4],[3,2,18,4,1,198,67]),([w8,w15,w37,w3],[5,3,8,27,71,66,67,65]),([w37,w1,w58,w0],[10,5,8,12,13,6,70,66,65]),([w15,w3,w7,w46],[8,1,13,3,10,27]),([w14,w53,w5,w0],[9,14,1,3,7,12,68])]
noncomputable def stop_G3x1:=[([w42,w5,w135,w4],[1,4,2,5,6,28,17,68,0]),([w31,w42,w5,w4],[8,1,6,17,5,70,68]),([w163,w1,w29,w0],[8,6,5,12,13,16,73]),([w27,w7,w46,w1],[1,3,13,8,18,2,24,65]),([w140,w93,w5,w4],[18,4,5,17,2,9,12,13,209]),([w11,w14,w8,w13],[1,7,12,11,76]),([w8,w37,w22,w1],[1,5,8,3,6,67,66,65,71]),([w8,w2,w9,w29],[1,2,44,11,12,23,18,8,81]),([w37,w1,w29,w0],[8,13,12,1,4,5,6,66]),([w27,w18,w24,w4],[18,2,3,8,1,13])]
noncomputable def stop_G3x2:=[([w169,w93,w5,w4],[18,4,5,17,9,2,10,60,13]),([w11,w15,w37,w0],[1,12,13,8,10,2,66]),([w147,w2,w1,w0],[1,11,6,5,12,44,69,67]),([w14,w13,w5,w21],[1,7,9,10,6,76]),([w2,w66,w130,w0],[18,2,28,5,14,8,67]),([w14,w166,w3,w1],[5,1,11,3,29,12,65,69])]
noncomputable def stop_D3:=(BN (BL stop_G3x0) (BN (BL stop_G3x1) (BL stop_G3x2)))
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x1 : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x2 : K true stop_T stop_t 2 stop_D2 stop_G3x2 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN (LL stop_B stop_W stop_I2 stop_C3x0) (LN (LL stop_B stop_W stop_I2 stop_C3x1) (LL stop_B stop_W stop_I2 stop_C3x2)))
noncomputable def stop_G4x0:=[([w63,w15,w2,w0,w39],[10,19,14,1,12,7,5,18,8,2,4,66,72]),([w3,w42,w1,w135,w4],[1,11,2,5,6,28,8,17,71,69,0]),([w63,w15,w7,w0,w6],[5,2,1,13,12,8,18,4,19,66,0]),([w51,w1,w5,w0,w4],[4,1,3,16,14,13,66,12,65]),([w27,w18,w1,w6,w4],[3,1,13,11,19,5,2,8,44,18,67,0]),([w11,w8,w2,w9,w6],[7,2,1,8,44,11,12,23,6,9,76,149,0]),([w31,w22,w1,w6,w4],[11,1,5,2,10,13,8,3,18,81,67]),([w3,w2,w1,w213,w4],[1,3,20,2,8,13,65,67,73,80,74])]
noncomputable def stop_G4x1:=[([w18,w1,w5,w6,w4],[4,3,7,2,5,6,11,199,68,67,0]),([w2,w1,w217,w0,w4],[11,1,10,5,2,3,17,23,80]),([w2,w24,w58,w0,w4],[6,37,2,1,12,8,7,17,68,66]),([w63,w15,w7,w2,w0],[5,13,1,8,12,10,18,2,14,4,19,66]),([w2,w9,w5,w6,w21],[2,44,1,7,76,9,20,3,23,149,0]),([w31,w27,w1,w6,w4],[3,1,5,2,18,8,13,24,10,30,71]),([w22,w18,w1,w6,w4],[11,1,13,8,6,5,17,3,10,72,71,67]),([w14,w13,w3,w1,w21],[1,7,11,12,9,6,3,65,76,0]),([w8,w15,w3,w7,w6],[7,5,8,3,27,13,1,19,10,65,68,0])]
noncomputable def stop_G4x2:=[([w97,w1,w0,w4],[81,6,12,5,8,84,67,69,65]),([w26,w3,w2,w67,w0],[9,7,6,10,12,3,1,35,31,5,68,67,69]),([w164,w3,w2,w1,w0],[9,7,12,6,10,8,16,35,31,68,67,69]),([w14,w83,w3,w1,w0],[7,11,3,1,5,10,9,6,72,68]),([w26,w3,w79,w1,w0],[7,10,5,4,8,6,21,3,18,68,67,65]),([w27,w2,w102,w24,w0],[18,2,7,4,3,12,1,65,66,75]),([w26,w3,w2,w57,w0],[9,7,5,10,15,1,3,71,67]),([w10,w11,w7,w1,w6],[7,8,5,4,12,19,6,2,13,39,65,75,66]),([w8,w2,w1,w29,w4],[2,4,6,8,81,12,67,65,84,0]),([w97,w23,w1,w0,w4],[12,1,13,8,81,84,67,6]),([w26,w22,w2,w1,w0],[5,35,1,10,4,8,3,7,16,81,67])]
noncomputable def stop_G4x3:=[([w75,w26,w3,w2,w0],[7,5,15,10,8,11,3,1,18,29,67,68]),([w17,w3,w2,w54,w0],[1,7,27,15,8,3,10,70,68,65]),([w26,w77,w3,w1,w0],[10,1,6,9,4,21,8,3,5,7,67,65]),([w17,w8,w3,w7,w6],[1,13,3,5,8,27,9,6,19,10,65,169]),([w22,w7,w24,w0],[84,13,12,2,66,8,4,65])]
noncomputable def stop_G4x4:=[([w2,w9,w1,w68,w0],[18,2,5,1,14,3,16,4,75,67,0]),([w2,w1,w86,w5,w0],[9,2,5,35,66,75,12]),([w22,w2,w102,w24,w0],[1,2,6,4,12,7,3,5,81,72,66]),([w15,w37,w3,w0],[8,1,5,3,13,65,66,89,76,0]),([w41,w3,w2,w24,w0],[4,1,3,11,7,5,68,20,72,66]),([w14,w15,w3,w2,w0],[12,1,7,15,5,68,10,3]),([w11,w37,w1,w0,w6],[13,8,1,12,24,4,2,39,66,75,0]),([w97,w2,w1,w0,w4],[6,12,81,8,67,84,69,65,66])]
noncomputable def stop_G4x5:=[([w3,w7,w1,w47,w6],[1,3,5,13,8,10,27,6,19,39,65]),([w10,w26,w3,w1,w6],[1,4,8,5,6,15,21,7,3,65,73,66]),([w3,w2,w201,w1,w0],[1,10,8,31,15,9,67,16,74,80,73]),([w7,w1,w58,w0,w6],[12,1,2,8,13,4,10,37,6,66,118,0]),([w13,w2,w9,w5,w21],[7,1,4,9,10,2,35,6,23,68,151,0]),([w11,w14,w19,w1,w0],[9,14,1,12,29,7,3,2,5,6,19,68]),([w31,w22,w2,w1,w4],[1,5,11,17,8,10,81,3,69]),([w110,w2,w1,w0,w4],[1,9,2,3,16,4,14,18,67]),([w11,w8,w13,w2,w9],[7,1,9,12,11,8,23,2,35,151,68,0]),([w51,w3,w2,w9,w1],[6,1,26,4,3,5,12,7,42,11,8,65,66]),([w27,w2,w46,w1,w4],[1,3,13,2,5,8,33,71,75,65,0]),([w7,w2,w1,w58,w0],[5,12,13,8,10,14,6,2,4,11,75,66])]
noncomputable def stop_G4x6:=[([w8,w2,w1,w68,w4],[18,4,2,5,3,16,27,66,171,70,67,0]),([w11,w14,w13,w1,w0],[1,7,11,12,5,3,9,14,6,76,0]),([w10,w17,w7,w5,w0],[7,3,16,1,2,4,13,66]),([w110,w2,w1,w20,w4],[10,3,2,16,4,14,9,66]),([w3,w23,w46,w1,w4],[22,6,1,3,13,8,5,27,65]),([w11,w41,w2,w1,w0],[5,2,44,1,11,7,3,66,12,68,0])]
noncomputable def stop_G4x7:=[([w162,w1,w29,w0,w4],[11,8,18,5,17,2,13,20,66,74,118]),([w3,w18,w9,w1,w6],[1,4,3,11,6,41,7,14,5,8,72,68]),([w3,w18,w1,w56,w6],[1,3,13,6,41,11,5,8,72,69]),([w13,w1,w29,w0,w4],[11,1,8,13,14,4,6,2,66,118]),([w26,w22,w1,w0,w6],[4,8,7,21,10,1,3,81,18,6,66,65]),([w15,w3,w100,w0,w6],[1,5,8,21,4,3,7,30,10,15,76,66,65])]
noncomputable def stop_G4x8:=[([w10,w34,w1,w20,w4],[4,7,2,3,16,14,66]),([w19,w1,w29,w0,w4],[11,4,18,14,8,12,65,13,66]),([w2,w9,w1,w29,w0],[2,6,14,12,5,81,18,8,4,67,0]),([w26,w27,w1,w0,w6],[1,4,8,21,18,30,7,3,10,19,65,66]),([w15,w3,w2,w100,w0],[1,10,5,15,8,7,16,76,71,67]),([w31,w3,w42,w1,w4],[1,11,8,6,10,17,28,68,71,65,0]),([w51,w3,w9,w1,w0],[2,9,1,4,3,12,7,8,65,66]),([w2,w1,w58,w0,w39],[10,6,14,19,11,1,2,8,4,66,68])]
noncomputable def stop_G4x9:=[([w12,w5,w0,w132,w4],[14,10,2,1,4,12,5,67,18,28]),([w2,w1,w68,w21,w4],[18,2,4,7,16,5,3,27,67,68,0]),([w42,w5,w0,w4],[8,1,6,2,4,14,70,67,196,0]),([w10,w82,w3,w1,w0],[13,8,10,9,15,3,6,1,66,69,65]),([w15,w3,w2,w46,w4],[8,6,1,5,72,65,67,0]),([w3,w2,w1,w214,w0],[1,3,11,7,9,5,6,65,73]),([w15,w31,w3,w6,w4],[1,11,8,13,30,5,2,3,10,76,71]),([w3,w18,w24,w6,w4],[1,3,13,11,6,5,8,17,72,68,71,0])]
noncomputable def stop_G4x10:=[([w14,w13,w3,w19,w1],[7,3,11,1,9,29,12,20,65,73]),([w2,w9,w5,w0,w50],[10,2,1,14,4,7,23,67,132]),([w14,w3,w34,w1,w0],[9,5,1,3,11,2,6,18,7,31,67]),([w15,w26,w3,w0,w6],[1,5,4,8,21,10,3,7,30,15,76,66,65]),([w3,w18,w1,w39,w6],[1,3,13,11,6,5,8,15,17,72,70])]
noncomputable def stop_G4x11:=[([w10,w28,w12,w5,w4],[9,4,6,3,2,14,1,7,12,28,66]),([w10,w82,w1,w5,w0],[10,9,6,16,3,1,4,2,8,13,45,66]),([w15,w31,w3,w2,w4],[11,1,5,4,3,13,10,38,76,71]),([w10,w115,w5,w0,w4],[2,3,8,12,9,6,17,68,66,65]),([w2,w66,w5,w0,w50],[10,1,2,14,4,7,28,67,0]),([w14,w3,w19,w1,w133],[1,11,2,5,3,7,6,15,69,0]),([w15,w37,w3,w1,w0],[10,1,5,24,76,66,65,71,0]),([w15,w26,w3,w2,w0],[1,5,10,15,8,4,7,3,16,68,67,72]),([w15,w3,w18,w6,w4],[1,11,8,13,15,5,41,3,6,10,72,67]),([w14,w8,w13,w3,w1],[1,7,3,5,9,2,76,12,72,65,0])]
noncomputable def stop_G4x12:=[([w10,w3,w12,w20,w4],[4,7,8,2,25,66,18,3,65]),([w7,w1,w29,w0],[84,12,13,2,8,6,5,4,66,65,0]),([w2,w24,w29,w0,w4],[6,2,11,1,8,7,17,66,68,84]),([w95,w12,w0,w4],[81,12,18,5,10,67,2,65])]
noncomputable def stop_G4x13:=[([w17,w2,w130,w0,w4],[5,1,14,8,10,2,4,18,67,65,0]),([w11,w18,w1,w6,w4],[4,7,11,6,2,5,3,13,8,17,67,65,68]),([w146,w41,w2,w1,w0],[12,2,5,1,34,7,3,10,16,6,11,20,74]),([w10,w14,w13,w3,w1],[1,12,7,11,3,42,65,69,119]),([w112,w14,w13,w3,w1],[1,3,29,11,12,20,65,73]),([w113,w3,w2,w57,w0],[9,7,5,10,15,1,3,71,67]),([w25,w12,w20,w0,w4],[8,13,25,2,4,67,5,10,65]),([w15,w2,w29,w0,w4],[11,2,1,8,13,5,14,20,4,66,0]),([w8,w27,w2,w24,w4],[7,18,2,5,3,8,27,1,68,65,0]),([w11,w15,w7,w2,w0],[13,8,1,5,12,10,2,14,4,19,66,68]),([w14,w3,w53,w1,w0],[9,1,12,6,29,15,65,3,5,68,0])]
noncomputable def stop_G4x14:=[([w14,w34,w1,w5,w0],[9,5,19,2,3,67,7,31,11,68]),([w14,w40,w3,w2,w0],[3,11,6,1,29,31,9,19]),([w14,w177,w2,w1,w0],[7,6,12,5,1,11,3,10]),([w11,w51,w1,w0,w4],[4,1,8,12,14,13,6,18,66,65]),([w11,w15,w2,w0,w39],[1,12,13,10,8,2,5,14,4,66,70]),([w8,w94,w3,w2,w4],[7,10,11,1,23,13,65,70,54,68,71,67]),([w8,w22,w2,w24,w4],[1,6,8,7,3,72,84,66,67])]
noncomputable def stop_G4x15:=[([w12,w124,w5,w0,w4],[5,17,10,16,1,28,12,18,68,70,65]),([w7,w2,w1,w29,w0],[12,13,5,8,6,14,11,2,4,75,66]),([w11,w15,w7,w0,w6],[1,12,13,8,5,10,2,4,19,66,68,0]),([w8,w3,w18,w60,w4],[7,1,3,11,32,13,8,6,68,65,70]),([w8,w3,w2,w129,w4],[7,9,11,2,1,23,13,66,68,70]),([w3,w54,w1,w0,w6],[7,3,1,21,10,8,18,15,69,65,68,70])]
noncomputable def stop_G4x16:=[([w14,w2,w5,w0,w21],[1,7,19,3,14,2,4,68,177,0]),([w2,w1,w29,w21,w4],[2,4,7,11,6,12,67,8,23,17,66,84,68]),([w37,w22,w1,w0],[1,8,10,27,13,3,65,66,5,81,0]),([w3,w7,w46,w1,w6],[1,3,13,8,5,6,27,39,65,68,0]),([w14,w13,w1,w5,w0],[9,14,5,2,7,1,3,6,12,76,0]),([w3,w85,w18,w1,w6],[1,3,13,11,6,8,15,79,72])]
noncomputable def stop_G4x17:=[([w14,w36,w1,w5,w0],[5,19,9,2,67,10,1,12,68]),([w41,w2,w1,w5,w0],[5,44,2,3,1,76,7,12,66,75]),([w53,w2,w9,w5,w0],[6,4,1,12,3,9,20,23,35,7,67,68,177,0]),([w11,w14,w8,w2,w0],[7,1,12,11,19,14,8,2,68,0]),([w13,w170,w3,w1,w0],[7,3,11,1,9,20,65,73,66]),([w7,w1,w29,w0,w6],[12,2,1,8,13,4,6,66,84,75,0]),([w11,w2,w1,w86,w0],[9,5,2,1,7,35,12,3,66,68]),([w8,w37,w3,w1,w6],[13,8,1,3,5,27,24,39,65,68,0])]
noncomputable def stop_G4x18:=[([w14,w19,w1,w5,w0],[9,14,2,19,1,3,29,5,12,6,7,68]),([w109,w19,w1,w5,w0],[9,14,2,19,1,3,29,12,6,7,70,66]),([w3,w42,w7,w1,w0],[1,11,8,6,4,66,19,68,65,73]),([w106,w14,w13,w3,w1],[1,12,7,11,3,69,119,0]),([w10,w12,w20,w5,w4],[4,9,3,2,14,7,8,13,66,65])]
noncomputable def stop_G4x19:=[([w14,w36,w3,w1,w0],[7,5,3,6,9,2,12,10,1,67,68]),([w14,w76,w3,w1,w0],[1,11,3,7,5,6,10]),([w17,w168,w3,w2,w0],[1,7,6,5,68]),([w14,w22,w2,w1,w0],[7,6,12,5,1,11,3,10]),([w12,w5,w0,w59,w4],[14,10,2,1,5,12,67,18,28,4,70,68]),([w73,w12,w20,w0,w4],[14,5,2,10,4,13,8,18,67,65]),([w2,w1,w218,w29,w0],[11,2,6,8,1,5,14,18,3,4,118,80]),([w41,w3,w19,w1,w0],[1,9,3,12,29,7,65,5,66]),([w8,w27,w7,w1,w6],[7,3,5,8,27,13,1,10,24,18,19,65,0]),([w14,w3,w23,w1,w0],[3,1,22,7,12,9,8,65,2,68,69]),([w92,w3,w23,w1,w0],[8,1,22,7,12,9,3,2,70,69,65])]
noncomputable def stop_G4x20:=[([w72,w12,w5,w0,w4],[4,10,2,18,14,65,12,13,67]),([w10,w3,w7,w1,w20],[2,7,8,9,15,10,3,13,66,69,65]),([w27,w2,w24,w9,w0],[18,2,7,3,4,12,1,65,75,66]),([w41,w27,w2,w1,w0],[2,4,1,3,11,7,5,18,20,66,75,65]),([w10,w3,w54,w1,w0],[1,3,7,21,9,15,27,8,69,65]),([w3,w18,w54,w1,w0],[9,1,3,7,15,8,10,27,43,65,80,69]),([w93,w5,w0,w4],[40,9,2,5,4,103,67,148,65,0]),([w17,w34,w20,w0,w4],[18,16,7,14,4,1,66,5,13]),([w152,w3,w2,w1,w0],[22,7,3,6,5,11,67,2,74,73,80])]
noncomputable def stop_G4x21:=[([w14,w3,w98,w1,w0],[9,1,3,11,6,29,2,19,5,65]),([w155,w3,w23,w1,w0],[3,1,22,12,76,7,2,71,67,65]),([w92,w3,w18,w1,w0],[11,3,1,7,6,69,5,70,80,65]),([w14,w3,w18,w1,w0],[11,3,1,7,6,69,5,68,72,65]),([w90,w12,w0,w4],[5,4,81,18,2,10,67,12,14,65]),([w74,w12,w5,w0,w4],[9,5,17,3,2,7,13,8,1,68]),([w10,w7,w1,w20,w5],[4,9,10,2,3,16,7,13,8,66,65]),([w3,w122,w42,w1,w0],[1,11,6,8,4,18,19,5,70,67,80,65,0]),([w14,w3,w19,w1,w128],[1,5,2,3,11,7,65]),([w41,w22,w2,w1,w0],[1,2,4,12,5,7,3,10,11,20,72,67]),([w3,w100,w1,w0,w6],[1,8,4,21,7,30,76,10,15,66,65]),([w139,w3,w18,w1,w0],[11,3,1,7,6,79,65,72])]
noncomputable def stop_G4x22:=[([w61,w12,w5,w0,w4],[4,10,2,18,9,52,12,13,35,65,68,67]),([w74,w7,w1,w5,w0],[10,2,5,9,3,16,1,13,4,11,66]),([w74,w3,w7,w1,w0],[10,1,11,13,8,2,66,69]),([w8,w22,w7,w1,w6],[1,8,13,3,5,27,6,18,10,65,84,0]),([w22,w2,w24,w9,w0],[1,12,4,2,6,7,67,5,72,66,81]),([w8,w3,w54,w1,w6],[7,3,1,8,10,5,21,78,18]),([w3,w18,w7,w1,w6],[1,3,13,11,6,5,8,15,39,72,68]),([w148,w41,w2,w1,w0],[3,2,5,11,4,1,7,18,19,20,67,75])]
noncomputable def stop_G4x23:=[([w72,w12,w5,w4],[14,153,18,2,10,67,4,12,65]),([w10,w28,w7,w1,w5],[9,4,10,2,3,16,7,1,45,12]),([w11,w51,w2,w1,w4],[6,26,1,11,13,8,66,75,55,67]),([w2,w1,w29,w0,w39],[11,1,6,2,8,13,14,4,66,118]),([w41,w13,w3,w1,w0],[1,11,3,7,69,72,18,20,76,66])]
noncomputable def stop_D4:=(BN (BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BN (BL stop_G4x3) (BL stop_G4x4)))) (BN (BN (BL stop_G4x5) (BL stop_G4x6)) (BN (BL stop_G4x7) (BL stop_G4x8)))) (BN (BN (BN (BN (BL stop_G4x9) (BL stop_G4x10)) (BN (BL stop_G4x11) (BL stop_G4x12))) (BN (BL stop_G4x13) (BN (BL stop_G4x14) (BL stop_G4x15)))) (BN (BN (BN (BL stop_G4x16) (BL stop_G4x17)) (BL stop_G4x18)) (BN (BN (BL stop_G4x19) (BL stop_G4x20)) (BN (BL stop_G4x21) (BN (BL stop_G4x22) (BL stop_G4x23)))))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x7 : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x8 : K true stop_T stop_t 3 stop_D3 stop_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x9 : K true stop_T stop_t 3 stop_D3 stop_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x10 : K true stop_T stop_t 3 stop_D3 stop_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x11 : K true stop_T stop_t 3 stop_D3 stop_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x12 : K true stop_T stop_t 3 stop_D3 stop_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x13 : K true stop_T stop_t 3 stop_D3 stop_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x14 : K true stop_T stop_t 3 stop_D3 stop_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x15 : K true stop_T stop_t 3 stop_D3 stop_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x16 : K true stop_T stop_t 3 stop_D3 stop_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x17 : K true stop_T stop_t 3 stop_D3 stop_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x18 : K true stop_T stop_t 3 stop_D3 stop_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x19 : K true stop_T stop_t 3 stop_D3 stop_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x20 : K true stop_T stop_t 3 stop_D3 stop_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x21 : K true stop_T stop_t 3 stop_D3 stop_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x22 : K true stop_T stop_t 3 stop_D3 stop_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x23 : K true stop_T stop_t 3 stop_D3 stop_G4x23 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LN (LL stop_B stop_W stop_I3 stop_C4x3) (LL stop_B stop_W stop_I3 stop_C4x4)))) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LL stop_B stop_W stop_I3 stop_C4x6)) (LN (LL stop_B stop_W stop_I3 stop_C4x7) (LL stop_B stop_W stop_I3 stop_C4x8)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x9) (LL stop_B stop_W stop_I3 stop_C4x10)) (LN (LL stop_B stop_W stop_I3 stop_C4x11) (LL stop_B stop_W stop_I3 stop_C4x12))) (LN (LL stop_B stop_W stop_I3 stop_C4x13) (LN (LL stop_B stop_W stop_I3 stop_C4x14) (LL stop_B stop_W stop_I3 stop_C4x15)))) (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x16) (LL stop_B stop_W stop_I3 stop_C4x17)) (LL stop_B stop_W stop_I3 stop_C4x18)) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x19) (LL stop_B stop_W stop_I3 stop_C4x20)) (LN (LL stop_B stop_W stop_I3 stop_C4x21) (LN (LL stop_B stop_W stop_I3 stop_C4x22) (LL stop_B stop_W stop_I3 stop_C4x23)))))))
noncomputable def stop_G5x0:=[([w2,w1,w68,w0,w4],[66,5,18,2,3,16,4,14,197,65,74,69,73,0]),([w10,w28,w2,w1,w5,w4],[4,5,2,6,3,1,16,14,66,9,12,28,69,65,0]),([w23,w1,w5,w0,w4],[67,5,2,4,3,1,16,13,27,66,14,70,18,12]),([w28,w2,w1,w20,w0,w4],[9,3,16,2,14,4,10,67]),([w40,w2,w5,w0,w4],[67,9,6,1,2,8,4,17,66,14,68,70,74,0]),([w40,w3,w2,w9,w0],[71,6,2,9,1,8,3,11,145,31,23,67,65,0]),([w2,w1,w5,w105,w4],[67,9,6,2,7,4,3,16,14,66,13,12,65,75]),([w10,w13,w1,w5,w0,w4],[4,1,3,13,16,14,2,6,12,78,66,0]),([w2,w67,w5,w0,w4],[66,6,12,4,9,2,13,67,17,14,68,70,74]),([w27,w12,w1,w0,w6,w4],[4,1,11,5,22,13,18,66,30,33,32,19,24,67,117,71,65,0]),([w3,w12,w2,w47,w0,w4],[1,6,4,7,11,3,37,8,65,67,33,59,68])]
noncomputable def stop_G5x1:=[([w65,w2,w1,w5,w0,w4],[9,2,25,1,3,21,13,4,12,66,68,70]),([w8,w2,w1,w5,w6,w4],[4,2,1,3,5,77,149,16,6,9,8,67,66,65,0]),([w2,w57,w5,w0,w4],[67,9,5,2,3,1,13,4,27,14,66,68]),([w125,w1,w5,w0,w4],[67,9,6,2,7,4,3,16,17,66,13,14,12,65]),([w3,w123,w1,w0,w4],[66,11,6,1,8,13,17,67,69,73,80]),([w11,w8,w2,w9,w0],[2,1,7,19,9,67,8,14,68,12,11,23,134,0]),([w172,w3,w2,w1,w0,w4],[1,11,13,8,6,2,17,66,78,68,69]),([w143,w2,w55,w1,w0,w4],[9,3,14,2,16,4,1,10,12,5,28,66,69]),([w3,w2,w46,w1,w0,w4],[1,3,2,79,8,65,69,78,67,74])]
noncomputable def stop_G5x2:=[([w154,w3,w2,w1,w0,w4],[7,3,10,5,4,11,2,67,18,8,68,73,65]),([w3,w12,w1,w0,w59,w4],[1,4,22,11,10,5,67,18,32,65,68,70,0]),([w72,w2,w1,w5,w0,w4],[2,4,3,7,10,16,14,65,18,12,13,66,0]),([w2,w199,w1,w5,w0,w4],[9,4,6,3,7,16,10,66,2,24,12,13,17,65,68,70]),([w10,w36,w1,w5,w0,w4],[4,6,3,9,2,16,7,14,10,66,1,12,13,78,65]),([w2,w1,w20,w88,w4],[9,2,4,1,3,16,66,28,14,7,13,67,8,48,0]),([w74,w3,w2,w1,w0,w4],[1,11,13,8,6,2,17,66,68,73,69,0]),([w10,w3,w18,w1,w0,w4],[3,4,1,11,13,78,2,8,65,87]),([w117,w2,w1,w0,w4],[71,65,6,11,10,2,66,8,17]),([w91,w3,w2,w1,w6,w4],[1,3,13,6,5,11,20,2,8,17,87,71,69,66,65,0]),([w10,w3,w2,w1,w48,w4],[3,4,1,11,13,6,36,2,8,17,65,69,0]),([w8,w22,w2,w1,w6,w4],[1,2,8,5,3,63,72,65,6,33,10,35,69,71,0]),([w15,w3,w7,w2,w0],[66,15,8,4,1,65,89,10,77,72,0]),([w8,w3,w23,w1,w6,w4],[1,3,22,13,41,8,77,27,2,87,65,67,0]),([w3,w18,w1,w6,w4],[1,11,4,5,6,3,13,87,71,34,69,66,72,0]),([w3,w18,w2,w1,w6,w4],[1,3,13,11,6,87,5,69,71,65,0]),([w3,w2,w46,w1,w6,w4],[1,3,2,5,6,8,7,17,72,33,87,65,69,0]),([w158,w3,w2,w0,w4],[65,7,9,68,1,10,70,74,66,69,72]),([w95,w23,w1,w0,w4],[66,12,5,4,10,8,2,13,27,67,1,65,74,0])]
noncomputable def stop_G5x3:=[([w196,w2,w1,w5,w0,w4],[4,9,6,3,16,10,1,13,2,24,11,17,66,68,65,70]),([w10,w19,w1,w5,w0,w4],[4,3,16,1,14,13,66,2,12,65]),([w2,w9,w5,w0,w21],[2,9,1,7,19,4,3,68,67,14,23,134,0]),([w74,w2,w1,w5,w0,w4],[6,4,7,3,1,16,2,9,66,11,13,17,68,70,0]),([w3,w2,w1,w20,w49,w0],[9,2,7,25,5,67,132,8,69,66,68]),([w22,w12,w1,w0,w6,w4],[4,11,7,5,22,66,10,33,81,32,6,71,104,67,84,0]),([w8,w3,w18,w1,w6,w4],[1,3,7,15,87,77,6,8,65,69,67,79,0]),([w3,w18,w23,w1,w0,w4],[1,3,4,67,8,65,6,69,11,71,87,77,76,78])]
noncomputable def stop_G5x4:=[([w156,w3,w2,w0,w4],[67,65,7,6,10,2,13,17,68,18,73,66]),([w32,w2,w1,w59,w4],[67,65,1,7,11,10,2,8,28,13,19]),([w34,w2,w1,w20,w0,w4],[16,14,7,18,3,4,5,1,66,8,13,24,67,0]),([w73,w2,w1,w20,w0,w4],[14,5,10,3,2,16,4,13,18,8,7,67,65,0]),([w18,w1,w5,w0,w4],[79,67,1,7,78,11,3,66,176,0]),([w18,w2,w1,w5,w0,w4],[6,7,3,1,79,67,78,36,11,66,176,0]),([w123,w1,w5,w0,w4],[67,9,6,2,1,13,4,3,16,17,14,66,11]),([w11,w2,w1,w6,w21,w4],[4,1,2,27,11,13,77,16,67,9,20,8,23,68,0]),([w31,w3,w2,w1,w6,w4],[1,3,13,11,5,76,8,77,69,87,142,0]),([w116,w3,w2,w0,w4],[66,6,1,68,7,5,65,70]),([w3,w2,w1,w48,w66,w0],[1,3,2,9,11,71,69,65,67,8]),([w157,w3,w2,w1,w0,w4],[1,3,2,76,8,65,69,77,74,67]),([w15,w3,w2,w0,w39],[66,15,72,1,10,12,4,77,65,89,0]),([w95,w2,w1,w0,w4],[67,65,6,12,10,2,4,8,17,68,74,69,66,73,0])]
noncomputable def stop_G5x5:=[([w2,w101,w1,w5,w0,w4],[9,2,4,7,3,16,14,65,12,13,67]),([w3,w2,w1,w105,w4],[65,67,9,7,6,12,2,13,8,80,66]),([w2,w1,w5,w0,w132,w4],[10,14,1,3,2,16,4,67,12,5,28,65,69,0]),([w19,w2,w1,w20,w5,w4],[14,3,5,9,6,10,16,4,7,2,66,24,8,13,65]),([w10,w2,w1,w20,w5,w4],[4,2,3,16,14,7,9,5,66,6,8,13,65,0]),([w2,w9,w1,w20,w5,w0],[9,2,5,14,4,67,16,1,68,174]),([w3,w34,w2,w9,w1,w0],[1,5,9,4,3,11,31,67,6,23,38,75,68,0]),([w10,w3,w2,w1,w20,w4],[4,7,8,22,25,15,5,66,2,3,67,69,65,0]),([w3,w125,w1,w0,w4],[65,67,7,6,12,13,8,66,68,69,73,74]),([w178,w3,w2,w1,w60,w4],[9,12,22,21,7,6,13,17,2,65,68,70,74,67]),([w31,w3,w1,w6,w4],[76,1,11,10,5,3,4,9,69,34,8,87,66,77,0]),([w8,w27,w2,w1,w6,w4],[1,2,3,13,5,8,19,27,44,33,18,65,67,0]),([w22,w2,w38,w1,w0,w4],[10,4,8,2,25,3,67,65,71,82,81])]
noncomputable def stop_G5x6:=[([w61,w2,w1,w5,w0,w4],[2,14,7,3,10,16,4,65,18,12,13,67,0]),([w31,w3,w2,w1,w30,w4],[3,9,6,8,10,1,28,24,65,5,69,75,68,70]),([w191,w84,w2,w1,w0,w4],[2,9,12,4,3,67,5,8,65,68,70]),([w51,w3,w1,w0,w4],[65,3,4,13,8,165,69,6,1,67,74,68,66,0]),([w15,w3,w7,w0,w6],[1,12,2,5,66,8,4,13,89,30,10,15,65,77,0]),([w181,w23,w1,w0,w4],[66,19,12,4,8,18,27,71,65,75,67])]
noncomputable def stop_G5x7:=[([w28,w19,w2,w1,w5,w4],[4,9,10,3,16,14,1,2,5,24,12,28,66,69]),([w10,w11,w7,w1,w0],[78,13,2,12,8,111,4,65,5,3,114,0]),([w11,w13,w7,w2,w1,w0],[1,13,11,8,5,6,24,14,4,9,26,114,66]),([w171,w3,w2,w1,w0,w4],[1,11,9,6,8,4,66,71,19,24,65,69,73,80])]
noncomputable def stop_G5x8:=[([w2,w1,w5,w0,w50,w4],[10,1,16,2,5,76,67,12,7,70,101,0]),([w19,w2,w9,w1,w5,w0],[9,6,14,1,4,29,10,19,2,5,20,16,7,68,67,155,0]),([w19,w2,w1,w49,w5,w0],[14,3,1,16,4,29,9,6,2,10,12,13,7,66,0]),([w10,w2,w9,w1,w5,w0],[2,6,4,1,7,14,19,79,9,5,26,16,67,180]),([w10,w2,w1,w49,w5,w0],[4,3,1,7,16,14,2,9,6,12,13,66,78]),([w28,w3,w2,w9,w1,w0],[9,1,2,4,3,12,10,5,67,23,65,75]),([w28,w3,w2,w1,w49,w0],[9,1,12,4,2,5,66,75,10,23,65,68,67]),([w3,w42,w2,w1,w0,w4],[1,11,6,66,173,71,65,73,69,0]),([w3,w2,w1,w66,w0,w50],[1,12,10,4,2,5,67,23,65,71,68,0]),([w17,w8,w3,w7,w2,w0],[1,7,4,8,10,11,15,65,68,67,0])]
noncomputable def stop_G5x9:=[([w2,w9,w1,w5,w0,w6],[2,5,1,14,3,7,76,20,9,16,4,6,114,67,0]),([w11,w2,w1,w0,w39,w6],[1,11,13,8,2,5,114,20,9,6,66,143,70,0]),([w40,w3,w7,w2,w1,w0],[1,6,9,4,8,66,10,65,19,2,68,145,0]),([w94,w3,w1,w0,w6,w4],[4,11,7,22,77,30,66,10,33,32,26,65,76]),([w10,w3,w12,w47,w0,w4],[4,1,13,3,6,65,8,33,15,11,32,68]),([w3,w7,w24,w0,w6],[1,77,66,12,8,13,2,4,18,24,10,6,65,0]),([w3,w12,w2,w80,w0,w4],[1,5,17,37,12,11,8,28,32,67,66,68]),([w2,w1,w29,w0,w6,w4],[11,14,1,8,13,2,5,20,6,4,66,74,179,0]),([w11,w7,w1,w0,w6],[77,13,12,113,8,1,2,4,24,10,6,66,78,0]),([w3,w2,w102,w24,w0,w6],[1,2,5,4,3,7,12,20,9,6,76,72,66,89,0]),([w167,w3,w2,w1,w0],[65,7,8,10,9,70,1,12,21,15,49,27,74,67])]
noncomputable def stop_G5x10:=[([w26,w3,w2,w1,w0,w30],[10,9,4,8,21,6,1,67,3,19,7,31,5,65]),([w36,w2,w9,w1,w5,w0],[5,6,9,4,67,68,1,16,35,129,75,0]),([w11,w15,w2,w0,w4],[67,5,1,10,2,13,12,4,14,19,68,141,66,0]),([w3,w2,w1,w129,w0,w4],[1,11,13,9,2,5,4,65,23,66,68,69,73,0]),([w3,w2,w9,w1,w0,w50],[1,10,12,2,4,5,67,65,11,23,71,68,0]),([w10,w26,w3,w2,w1,w0],[1,4,8,7,21,72,9,5,3,46,6,26,66,79,0]),([w3,w7,w2,w1,w57,w0],[1,15,11,7,5,9,66,71,2,68,65,140,69,0])]
noncomputable def stop_G5x11:=[([w13,w2,w9,w1,w5,w0],[9,5,7,1,14,3,2,6,10,26,16,4,68,150,67,0]),([w11,w19,w7,w2,w1,w0],[1,12,13,8,14,4,11,24,6,20,9,65,66,78]),([w3,w42,w1,w0,w4],[71,6,1,4,11,8,173,67,68,65,5,73,0]),([w3,w7,w2,w1,w67,w0],[7,6,9,25,10,15,12,66,2,75,73,69,0]),([w26,w3,w2,w1,w0,w6],[1,4,8,7,5,21,76,3,46,20,9,6,72,66,85,129,0]),([w3,w53,w2,w9,w1,w0],[1,6,12,4,9,67,68,5,20,71,65,136,72,0])]
noncomputable def stop_G5x12:=[([w25,w2,w1,w20,w0,w4],[8,25,5,1,13,10,2,3,4,67,18,65,0]),([w72,w2,w1,w5,w4],[67,6,2,10,7,16,14,3,4,66,13,18,12,65,75,0]),([w2,w1,w20,w0,w88,w4],[9,2,4,3,16,14,8,5,7,13,67,0]),([w10,w11,w7,w2,w1,w0],[7,8,11,1,14,4,9,13,2,6,26,66,0]),([w11,w14,w2,w1,w0],[6,5,12,1,7,11,4,2,68,14,107,3,19,0]),([w77,w3,w12,w1,w0,w4],[6,1,22,11,13,66,32,17,147,67,68,70,69]),([w13,w3,w19,w2,w9,w1],[7,11,4,12,1,29,20,38,6,3,26,9,8,65,80,66,0]),([w13,w3,w9,w1,w0,w6],[7,4,3,1,12,10,2,9,76,20,72,26,66,0]),([w10,w3,w7,w1,w47,w0],[7,4,1,3,65,8,78,13,79,0])]
noncomputable def stop_G5x13:=[([w75,w3,w2,w38,w0,w4],[7,10,4,5,2,67,11,68,1,65,18,23,70]),([w17,w7,w2,w5,w0],[1,13,6,5,14,16,3,66,4,70,10,95,0]),([w142,w2,w1,w5,w0,w4],[4,9,2,3,16,19,5,10,7,12,1,28,17,68,66,70]),([w124,w2,w1,w5,w0,w4],[6,10,1,3,5,213,9,65,70,12,19,67,0]),([w10,w3,w12,w1,w6,w4],[7,4,5,11,22,6,15,66,33,26,32,17,65,87,68,119]),([w3,w2,w9,w1,w69,w0],[1,9,2,3,12,71,65,69,67,8]),([w10,w26,w3,w1,w0],[79,10,15,1,7,4,21,8,2,9,6,5,3,76,0]),([w26,w13,w3,w2,w1,w0],[1,4,8,7,10,5,9,21,3,76,6,26,140,66,65,0])]
noncomputable def stop_G5x14:=[([w61,w3,w12,w1,w0,w4],[18,4,10,22,11,65,67,9,32,153,0]),([w61,w3,w2,w38,w1,w4],[10,1,4,3,13,15,65,8,9,38,67,153,69]),([w2,w80,w5,w0,w4],[67,6,1,8,10,2,3,4,16,17,5,14,66,74]),([w3,w2,w1,w216,w0,w4],[1,22,3,5,10,8,17,28,12,32,73,80,67,74]),([w19,w1,w5,w0,w6,w4],[4,3,1,16,14,9,13,10,2,12,6,24,65,66,0]),([w14,w3,w2,w1,w16,w0],[6,1,5,7,3,12,68,2,11,71])]
noncomputable def stop_G5x15:=[([w75,w3,w7,w2,w1,w0],[15,7,5,4,10,11,66,68,18,2,159,65,0]),([w2,w1,w5,w0,w59,w4],[10,14,1,3,2,16,5,67,12,7,28,4,65,68,70,0]),([w2,w1,w5,w222,w0,w4],[9,2,14,3,16,1,13,4,11,67]),([w2,w1,w20,w30,w4],[66,1,8,9,2,67,69,7,3,13,15,75]),([w3,w2,w9,w1,w20,w0],[9,2,7,4,3,25,67,5,8,132,68]),([w26,w32,w3,w2,w1,w0],[9,25,8,10,21,6,7,69,3,1,5,35,31,67,68,0]),([w31,w3,w193,w2,w1,w4],[10,3,4,24,8,17,1,6,11,28,69,74,66,68,70]),([w27,w2,w24,w1,w0,w4],[18,2,1,5,4,66,65,106,162,71,117,0]),([w22,w2,w9,w1,w0,w6],[1,4,12,7,3,2,5,11,20,10,6,104,72,66,75,67,0]),([w10,w13,w3,w2,w9,w1],[1,4,12,7,11,3,9,38,6,26,65,72,66,0]),([w10,w2,w1,w87,w0,w4],[7,3,1,2,19,79,8,78,69,67,66])]
noncomputable def stop_G5x16:=[([w3,w7,w2,w1,w80,w0],[1,5,4,10,12,6,8,66,30,2,25,37,116,68]),([w3,w2,w9,w1,w0,w59],[1,10,4,3,11,2,34,5,67,29,7,8,65]),([w2,w1,w5,w105,w0,w4],[9,2,4,3,16,7,14,65,12,13,67]),([w2,w1,w131,w5,w0,w4],[9,2,19,4,5,3,16,8,7,13,17,68,65,70]),([w3,w2,w1,w131,w0,w4],[9,2,7,8,5,17,3,13,68,15,74,73]),([w11,w13,w2,w1,w21,w4],[4,1,13,9,10,12,23,16,2,6,24,8,5,27,68,70]),([w31,w3,w18,w2,w1,w4],[11,1,13,8,4,6,87,3,69,78,79]),([w94,w3,w2,w1,w0,w4],[1,11,10,4,76,7,67,26,23,74,73,65,66,0]),([w3,w2,w9,w1,w48,w0],[1,9,2,3,11,71,65,69,67,8]),([w17,w116,w3,w2,w0,w4],[1,5,7,6,68,70]),([w22,w2,w24,w1,w0,w4],[1,2,6,4,65,66,7,84,72,82,67,104,0]),([w8,w3,w2,w46,w1,w4],[1,2,13,3,78,8,17,65,68,0]),([w14,w3,w2,w1,w0,w21],[1,7,12,15,11,2,68,65,3,69,136,126,0])]
noncomputable def stop_G5x17:=[([w31,w3,w2,w33,w1,w4],[15,3,17,11,10,7,13,8,65,18,1,9,103,191]),([w10,w3,w65,w2,w1,w4],[7,3,4,11,1,6,26,2,17,8,65,66,69]),([w31,w25,w3,w2,w1,w4],[5,8,17,11,4,1,10,9,3,50,28,108,65,70]),([w8,w13,w2,w1,w5,w4],[4,9,5,1,3,10,151,67,36,16,2,70,8,69]),([w3,w2,w204,w1,w0,w4],[9,7,12,6,22,67,17,68,48,13,23,73,74,66]),([w3,w19,w9,w1,w0,w6],[1,4,3,12,10,29,7,9,65,5,8,6,66,0]),([w10,w2,w1,w219,w0,w4],[7,3,1,2,6,8,79,78,9,19,66,67]),([w13,w3,w18,w2,w1,w4],[11,1,13,8,4,6,3,5,27,36,39,87,69,0])]
noncomputable def stop_G5x18:=[([w75,w2,w5,w0,w4],[67,5,17,16,10,2,7,4,3,13,14,66,18,68,65]),([w26,w3,w2,w33,w1,w0],[5,15,4,8,7,10,103,3,18,1,16,29,9,67,159,0]),([w26,w25,w3,w2,w1,w0],[6,4,8,5,21,10,1,67,2,3,7,9,50,65,108]),([w2,w1,w48,w5,w0,w4],[9,2,5,3,1,160,67,11,70,69]),([w90,w2,w1,w0,w4],[67,6,10,2,3,4,16,17,66,14,69,18,12,65,80,73,0]),([w31,w3,w18,w1,w4],[79,1,11,7,3,4,6,9,10,69,34,8,87,71,78]),([w10,w31,w3,w2,w1,w4],[7,3,11,1,6,26,79,8,5,65,69,70]),([w22,w12,w1,w0,w4],[81,4,67,22,10,5,11,1,32,65,71,0]),([w176,w2,w1,w0,w4],[67,65,11,6,10,2,23,17,18,69,80,73,66]),([w27,w2,w9,w1,w0,w6],[1,4,3,11,7,2,5,20,18,8,19,117,66,67,65,71,0]),([w3,w18,w1,w0,w6,w4],[1,3,13,11,8,69,65,79,71,77,72,67,78])]
noncomputable def stop_G5x19:=[([w72,w3,w2,w1,w4],[65,67,6,1,11,13,10,2,8,80,66]),([w2,w1,w5,w69,w0,w4],[9,2,3,16,1,13,6,17,12,67,68,70,65]),([w2,w1,w5,w0,w229,w4],[9,2,4,3,16,7,19,12,65,13,17,66,68,70]),([w165,w2,w1,w5,w0,w4],[9,6,4,10,5,3,16,24,12,29,45,17,68,69,70]),([w51,w3,w2,w1,w4],[65,1,11,4,20,39,66,8,6,13,26,165,67,0]),([w26,w3,w19,w2,w1,w0],[1,4,8,21,9,10,6,29,65,3,7,5,20,66,79]),([w3,w7,w1,w6,w21],[77,13,10,65,12,21,9,27,4,2,24,3,66]),([w8,w13,w3,w2,w9,w1],[7,9,1,4,3,5,68,36,2,38,14,10,8,71,175,0])]
noncomputable def stop_G5x20:=[([w10,w3,w34,w1,w0,w4],[4,2,1,11,3,25,9,66,19,32,65,69,78]),([w19,w2,w55,w1,w0,w4],[1,11,4,16,13,6,9,2,66,24,3,17,65,68,70]),([w10,w2,w55,w1,w0,w4],[7,11,4,3,1,6,2,9,13,16,17,66,78,68]),([w10,w3,w19,w9,w1,w0],[1,4,3,12,7,65,29,20,14,26,8,80]),([w3,w19,w2,w9,w1,w6],[1,4,3,29,12,6,41,20,42,2,9,8,65,66,0]),([w10,w3,w2,w9,w1,w6],[7,4,3,11,1,6,41,72,20,2,26,119,66]),([w34,w2,w9,w1,w5,w0],[5,9,31,4,67,158,68,7,6,35,0]),([w3,w98,w2,w9,w1,w0],[1,6,9,4,3,31,67,12,19,65,8,75,68,0]),([w77,w3,w2,w9,w1,w0],[6,1,25,3,11,7,22,66,5,26,8,75,67,147,69]),([w3,w18,w9,w1,w0],[79,2,71,1,4,67,3,11,8,38,65,0]),([w3,w18,w2,w9,w1,w0],[1,6,3,11,71,65,67,5,79,36,8,72,69,0])]
noncomputable def stop_G5x21:=[([w3,w2,w101,w9,w1,w0],[9,2,7,4,3,12,29,65,8,67]),([w61,w3,w2,w9,w1,w0],[1,2,10,3,11,7,4,65,8,67]),([w25,w3,w2,w1,w60,w4],[12,5,17,21,2,1,28,152,9,65,68,67]),([w28,w89,w2,w1,w0,w4],[10,4,3,2,16,14,1,12,5,28,9,66,65,0]),([w11,w2,w24,w0,w6,w4],[14,1,13,11,8,2,4,20,9,6,66,77,106,67,68,0]),([w40,w3,w12,w2,w0,w4],[6,4,11,9,8,66,71,65,24,68,67,145]),([w3,w195,w2,w1,w0,w4],[1,12,6,23,9,24,17,71,66,73,80,65,67,69]),([w2,w206,w55,w1,w0,w4],[9,2,11,14,16,4,7,5,67,13,65]),([w13,w3,w2,w1,w86,w0],[7,3,11,1,9,5,2,38,90,26,65,69]),([w2,w1,w20,w49,w5,w0],[9,2,3,16,14,4,67,1,13,5,132]),([w3,w18,w1,w56,w0],[78,71,1,4,3,8,67,79,5,69,0]),([w3,w18,w2,w1,w56,w0],[1,3,6,11,71,78,67,5,65,8,69,68,0])]
noncomputable def stop_G5x22:=[([w10,w34,w1,w5,w0,w4],[4,9,6,2,3,16,1,14,66,11,28,78,65,0]),([w22,w2,w9,w1,w0],[67,5,4,7,2,10,12,1,104,3,11,6,72,65,0]),([w8,w3,w2,w9,w1,w6],[7,2,41,1,4,3,76,72,6,14,9,67,0]),([w3,w23,w9,w1,w0],[76,2,71,1,67,3,12,65,15,8,69,0]),([w3,w2,w23,w9,w1,w0],[1,15,3,5,67,76,71,12,65,8,88,69,0]),([w28,w2,w1,w49,w5,w0],[9,2,3,16,14,4,10,66,7,12,28,5])]
noncomputable def stop_G5x23:=[([w3,w65,w2,w9,w1,w0],[7,9,2,4,3,51,1,12,8,67,68]),([w28,w2,w9,w1,w5,w0],[9,2,5,14,4,67,10,7,16,68,105]),([w36,w3,w2,w9,w1,w0],[5,7,9,4,3,6,67,12,8,75,68,65,0]),([w62,w11,w2,w1,w0,w4],[2,7,11,8,10,1,13,6,17,68,70,66]),([w11,w15,w2,w0,w6,w4],[1,14,11,13,8,2,5,20,10,19,4,66,67,68,141,0]),([w11,w83,w2,w1,w0,w4],[19,4,1,13,5,12,9,67,24,8,35,68,66,70]),([w76,w3,w2,w9,w1,w0],[5,1,9,4,3,6,67,12,8,68,75,65,0]),([w3,w12,w79,w1,w0,w4],[7,6,4,11,22,67,66,32,65,68,71,69,146,70]),([w3,w2,w79,w9,w1,w0],[7,5,22,4,3,6,11,67,8,146,75,68,65,0]),([w32,w3,w2,w1,w60,w4],[9,12,22,21,7,6,13,65,5,2,68,70,67,75]),([w22,w12,w2,w1,w0,w4],[5,4,11,6,67,65,84,23,82,71,66,104,92,81,0]),([w26,w3,w1,w0,w6],[76,1,10,4,21,8,7,9,5,31,3,6,66,65,79,0]),([w8,w3,w2,w1,w56,w6],[1,3,13,2,8,77,6,72,71,68,69,67,0]),([w3,w2,w1,w86,w0],[1,9,2,12,5,7,38,11,3,31,65,74,67,73,80,69,0]),([w3,w23,w1,w56,w0],[77,71,1,85,15,67,3,12,69]),([w3,w2,w23,w1,w56,w0],[1,3,15,77,8,67,71,65,69,68,0])]
noncomputable def stop_G5x24:=[([w153,w3,w2,w1,w0],[67,5,15,11,3,107,10,2,69,65,115]),([w53,w2,w1,w5,w0,w4],[6,4,1,16,9,13,67,68,20,24,12,17,65,66,70,0]),([w2,w1,w29,w0,w4],[11,2,6,4,8,5,179,82,65,66,14,81,67,73,0]),([w11,w7,w2,w1,w0,w6],[1,12,13,8,5,11,2,14,4,20,6,150,66,75,68,0]),([w3,w7,w2,w1,w47,w0],[1,6,3,7,4,10,8,65,78,67,72,68,0]),([w10,w13,w3,w9,w1,w0],[7,4,3,1,12,2,72,5,6,79,66,0])]
noncomputable def stop_G5x25:=[([w115,w2,w5,w0,w4],[66,5,9,68,3,6,12,16,70,40,8,109,0]),([w3,w12,w2,w20,w0,w4],[7,25,8,9,21,4,66,11,5,3,24,67,0]),([w11,w13,w1,w0,w6,w4],[14,1,11,13,8,9,4,20,2,10,26,24,77,66,0]),([w63,w15,w2,w0,w4],[71,5,10,2,1,12,4,7,8,14,11,19,170,66,0]),([w82,w2,w1,w5,w0],[9,5,10,6,3,16,4,66,70,14,8,13,45,0]),([w11,w2,w1,w69,w0,w4],[9,2,1,12,8,13,6,17,67,68,70,65,66]),([w11,w8,w13,w2,w1,w4],[4,1,13,9,5,8,3,68,36,12,27,2,10,24,67,70,0]),([w62,w3,w2,w9,w1,w0],[2,1,4,3,11,10,67,65,71,8]),([w27,w2,w1,w0,w39],[65,1,11,5,72,18,3,66,2,19,117,143,75]),([w8,w15,w3,w2,w6,w4],[7,2,5,8,3,15,1,41,72,33,10,65,68,67,0])]
noncomputable def stop_G5x26:=[([w3,w7,w2,w1,w48,w0],[1,3,11,7,25,9,5,2,8,69,36,6,67,65,68]),([w17,w26,w3,w2,w0],[1,6,7,5,11,10,4,8,21,46,68,30,3,67,0]),([w17,w2,w87,w0,w4],[67,5,68,1,10,7,6,2,70,16,69]),([w15,w22,w2,w0,w4],[66,11,72,10,5,1,67,4,65]),([w17,w2,w5,w0,w50,w4],[1,14,13,10,2,4,16,67,5,3,76,0]),([w13,w2,w1,w5,w21,w4],[4,1,13,9,10,16,2,6,24,12,3,5,27,68,67,70,0]),([w44,w22,w1,w0,w4],[65,67,5,12,2,10,4,3,8,11,17,71,68,70]),([w27,w2,w24,w0,w4],[65,1,3,4,18,2,5,66,162,106,0]),([w15,w3,w23,w0,w4],[71,65,8,10,5,66,12,27,72,68]),([w13,w3,w2,w9,w1,w21],[1,9,7,4,12,10,38,6,14,72,68,139,71,0]),([w106,w14,w3,w2,w1,w0],[1,3,11,7,6,5,58,2,96,79,72,0])]
noncomputable def stop_G5x27:=[([w82,w3,w2,w1,w0],[66,15,8,9,5,10,70,3,13,45,21,65,69,0]),([w17,w84,w2,w0,w4],[67,65,7,68,3,10,6,74,66,71]),([w22,w2,w24,w0,w4],[66,11,72,7,6,1,4,2,65,81,67,0]),([w22,w2,w1,w0,w39],[66,72,7,11,35,10,4,1,3,84,65,104,0]),([w8,w3,w2,w24,w6,w4],[7,2,5,3,8,1,72,77,6,9,68,71,0]),([w8,w3,w2,w1,w39,w6],[7,2,3,5,8,1,15,72,77,6,35,9,68,0])]
noncomputable def stop_G5x28:=[([w11,w2,w1,w48,w0,w4],[9,14,2,1,13,11,8,4,3,67]),([w151,w3,w2,w0,w4],[71,65,10,6,2,66,17,68,74,73,69]),([w149,w2,w24,w0,w6,w4],[14,1,11,8,7,2,4,20,9,6,66,77,106,72,71,68,0])]
noncomputable def stop_G5x29:=[([w7,w2,w1,w20,w5,w0],[3,14,9,16,4,7,10,5,2,13,66,8,65,0]),([w3,w7,w2,w1,w20,w0],[7,8,10,25,21,5,9,66,2,3,69,75,0]),([w11,w13,w19,w2,w1,w4],[14,1,11,12,13,5,20,17,6,26,4,9,24,8,65,66,74]),([w11,w19,w1,w0,w6,w4],[4,1,11,14,13,8,9,12,2,10,6,24,66,65,0]),([w11,w2,w9,w1,w0,w6],[2,5,1,14,12,7,76,20,9,8,4,6,178,67,0]),([w11,w53,w2,w1,w0,w4],[6,4,1,12,23,13,9,16,67,20,24,17,68,66,70]),([w10,w8,w3,w12,w0,w4],[7,4,1,3,65,8,6,11,32,13,76]),([w8,w13,w3,w12,w2,w4],[7,11,1,65,3,8,23,13,9,33,10,24,68,70,0]),([w15,w27,w2,w0,w4],[71,65,3,2,30,19,27,66,75,18]),([w37,w3,w1,w0,w6],[13,8,65,3,2,27,24,1,5,66,39,76,99,0]),([w8,w13,w3,w7,w2,w1],[7,27,3,1,8,5,9,15,13,36,24,10,68,93,65]),([w83,w3,w2,w9,w1,w0],[1,5,3,4,15,9,67,12,68,75,126,65,72,0]),([w14,w3,w187,w2,w1,w0],[11,3,6,5,22,2,15,64,7,10,1,67,74])]
noncomputable def stop_G5x30:=[([w7,w1,w5,w0,w6],[77,13,66,3,16,27,10,2,1,4,24,12,18,6,78]),([w10,w11,w19,w1,w0,w4],[4,13,11,14,1,8,12,20,3,26,65,74]),([w10,w11,w2,w1,w6,w4],[4,7,12,1,8,19,17,14,11,20,13,26,2,74,66,0]),([w8,w3,w12,w0,w6,w4],[7,4,1,3,8,65,5,79,11,32,13,10,71,67,70]),([w8,w3,w12,w23,w0,w4],[7,15,3,76,1,8,77,11,65,71,67]),([w15,w3,w2,w127,w0,w6],[1,4,12,7,3,2,5,11,20,10,15,72,89,70,66,71,67,88]),([w15,w3,w2,w9,w0,w6],[1,4,12,7,3,2,5,11,20,10,15,72,89,68,66,71,67,88]),([w145,w14,w3,w2,w1,w0],[12,6,5,11,1,3,7,14,10,2,22,183,67]),([w28,w12,w2,w5,w0,w4],[14,9,3,16,4,1,5,66,7,12,24,28,67,65,0]),([w28,w17,w2,w5,w0,w4],[14,3,2,16,10,1,4,7,9,5,28,66,65]),([w11,w18,w1,w0,w4],[79,7,67,1,78,2,3,11,8,0]),([w14,w3,w2,w1,w0,w30],[3,11,4,2,1,6,29,31,9,19,7,5,67,68,0])]
noncomputable def stop_G5x31:=[([w28,w7,w2,w1,w5,w0],[4,9,10,3,16,14,1,5,7,2,45,12,66,0]),([w17,w3,w2,w20,w0,w4],[7,25,8,30,2,4,67,5,3,9,11,65]),([w11,w19,w2,w9,w1,w0],[9,6,29,14,12,1,4,19,2,5,10,20,8,110,68,67,0]),([w10,w17,w3,w7,w1,w0],[7,2,10,6,1,11,4,65,36,46,15,68,66,97,79,0]),([w14,w3,w2,w1,w0,w6],[1,3,11,7,5,42,2,6,90,76,72,69,107,68,0]),([w14,w3,w2,w1,w128,w0],[1,11,3,7,2,5,9,58,6,90,65,69,0]),([w27,w7,w1,w0,w6],[12,1,2,5,66,8,4,13,18,30,117,10,24,19,65,113,0]),([w3,w2,w9,w1,w6,w21],[1,2,41,76,7,14,4,12,9,20,5,93,67,72,0]),([w113,w13,w3,w2,w1,w0],[1,4,8,7,9,5,10,21,99,3,6,26,76,66,0])]
noncomputable def stop_G5x32:=[([w11,w23,w1,w0,w4],[76,67,1,19,13,77,2,12,8,66,0]),([w15,w3,w2,w38,w0,w4],[1,10,4,2,8,25,3,67,65,71,68]),([w63,w15,w2,w0,w6,w4],[14,2,5,1,11,8,7,20,10,19,4,170,66,106,0]),([w41,w3,w2,w1,w0,w6],[1,3,4,11,7,2,5,20,41,76,72,66,88,0]),([w73,w12,w5,w0,w4],[5,4,108,67,2,10,9,1,40,14,74,65,0]),([w10,w11,w13,w1,w0,w4],[4,1,13,12,8,14,11,6,2,66,78,0]),([w3,w12,w23,w0,w4],[76,1,66,12,8,11,5,7,65,71,0]),([w3,w2,w24,w9,w0,w6],[1,4,3,11,7,2,5,20,9,6,76,72,66,71,0])]
noncomputable def stop_G5x33:=[([w17,w34,w5,w0,w4],[66,9,5,16,17,10,1,4,2,28,14,67,65,0]),([w11,w13,w2,w9,w1,w0],[9,5,1,7,14,12,2,6,10,26,8,4,99,68,67,0]),([w8,w3,w2,w60,w4],[65,7,11,21,9,2,68,1,70,71,67,0]),([w17,w8,w13,w3,w2,w4],[1,13,11,65,3,8,23,9,10,2,169,70,0]),([w8,w3,w7,w1,w0,w6],[7,3,1,8,77,13,10,65,18,24,69,78,0]),([w15,w3,w7,w2,w1,w0],[1,15,4,10,77,7,66,75,85,65,72,89,0]),([w11,w13,w2,w99,w1,w0],[1,13,11,8,14,9,5,6,24,26,4,66,77,75]),([w8,w3,w12,w2,w6,w4],[7,11,33,3,8,1,23,13,65,6,2,9,54,71,67,70,68,0]),([w8,w3,w12,w18,w0,w4],[7,4,1,15,3,8,65,6,32,11,33,38,68,67,70,0]),([w17,w8,w3,w2,w6,w4],[1,13,11,3,2,8,23,65,33,6,10,71,67,70,68,0]),([w22,w7,w1,w0,w6],[12,13,2,5,66,8,4,1,10,104,6,65,75,84,0])]
noncomputable def stop_G5x34:=[([w17,w2,w49,w5,w0],[17,66,16,3,1,7,14,70,2,67,10,4,68]),([w3,w2,w1,w47,w6,w4],[1,3,5,2,6,8,7,17,72,71,33,10,65,87,0]),([w3,w85,w18,w1,w0],[78,13,1,11,3,25,9,10,15,6,8,5,79,69,67,77,0]),([w17,w36,w5,w0,w4],[5,17,4,9,16,7,2,10,66,13,14,67,1,65,0]),([w15,w2,w5,w0,w4],[67,5,16,10,2,1,13,4,27,14,66,70,74]),([w91,w3,w7,w2,w1,w0],[1,3,6,11,7,8,75,78,5,2,9,20,65,66,71,67,69]),([w3,w18,w7,w2,w1,w0],[1,3,6,11,7,8,71,9,36,65,68,67,73,79,69,0])]
noncomputable def stop_G5x35:=[([w3,w202,w1,w0,w4],[65,67,5,18,12,2,8,4,68,3,17,73,71]),([w14,w3,w19,w2,w1,w0],[1,11,3,7,6,29,12,69,65,9,2,5,42,0]),([w3,w2,w99,w1,w57,w0],[1,9,15,11,7,66,71,2,70,69,65,99,0]),([w8,w3,w7,w23,w1,w0],[7,3,1,10,8,77,65,18,2,69,78,85,67,71]),([w14,w3,w2,w1,w0,w133],[1,3,11,7,2,5,57,90,6,76,72,107,68,0]),([w14,w3,w2,w33,w1,w0],[11,3,6,5,7,15,10,62,2,1,22,216,67]),([w14,w25,w3,w2,w1,w0],[11,6,5,3,1,12,67,74,10,7,22,2,61]),([w17,w2,w9,w5,w0],[5,6,1,7,2,10,14,3,68,67,4,16,23,95,0]),([w11,w2,w1,w0,w50,w4],[10,14,1,11,2,13,4,67,16,12,5,23,68,0]),([w3,w126,w23,w1,w0],[77,13,12,66,8,1,10,65,18,6,80,69])]
noncomputable def stop_G5x36:=[([w3,w7,w79,w1,w0],[66,12,6,7,8,10,65,13,146,2,49,113,68,67,69,0]),([w22,w7,w2,w1,w0],[66,11,4,6,13,8,65,10,104,35,75,72,84,0]),([w8,w3,w7,w2,w1,w6],[7,3,27,1,8,5,13,15,20,6,35,33,72,139,68,0]),([w15,w3,w2,w24,w0,w4],[1,4,77,7,72,66,71,20,106,65,89]),([w15,w3,w2,w1,w0,w39],[1,10,15,4,77,7,72,66,143,65,89,0]),([w92,w8,w3,w2,w1,w0],[7,1,2,3,15,8,24,69,68,70,12,0]),([w14,w8,w3,w2,w1,w0],[7,1,2,3,15,68,65,12,69,88,72,0])]
noncomputable def stop_G5x37:=[([w17,w2,w66,w5,w0],[1,5,17,7,14,2,10,67,28,4,68,3,95,0]),([w19,w7,w2,w1,w5,w0],[16,1,3,13,14,4,9,66,24,6,10,12,78,65]),([w10,w7,w2,w1,w5,w0],[3,7,16,1,14,4,9,66,2,13,6,12,78,0]),([w14,w2,w1,w5,w0],[6,5,3,1,7,4,2,68,14,12,19,95,75,107,0]),([w109,w2,w1,w5,w0],[6,66,3,16,1,7,4,70,5,14,2,12,0]),([w10,w11,w2,w9,w1,w0],[2,6,7,1,4,12,14,9,5,79,26,8,19,97,67]),([w13,w3,w2,w1,w47,w4],[1,4,13,3,5,6,10,39,8,17,27,67,72]),([w14,w13,w3,w2,w1,w0],[1,3,11,7,5,9,6,83,69,65,0]),([w8,w3,w85,w18,w1,w0],[7,1,3,15,8,25,10,77,11,6,43,67,68,69,0])]
noncomputable def stop_G5x38:=[([w12,w33,w5,w0,w4],[103,5,4,67,2,10,9,18,30,12,1,52,14,65,0]),([w3,w65,w7,w2,w1,w0],[1,12,13,51,9,11,8,66,69,2,26,116]),([w14,w32,w3,w2,w1,w0],[12,25,2,3,22,6,7,11,31,67,9,1,5,35]),([w8,w3,w126,w23,w1,w0],[7,3,1,10,8,77,85,65,18,78,69,67,71]),([w10,w12,w2,w5,w0,w4],[7,3,16,1,6,130,66,9,2,12,78]),([w10,w17,w2,w5,w0,w4],[7,1,3,16,6,2,13,17,10,66,68,70,130,0]),([w3,w7,w23,w1,w0],[77,13,12,66,8,1,10,65,2,6,75,69])]
noncomputable def stop_G5x39:=[([w174,w3,w2,w1,w0,w4],[1,21,5,10,4,12,6,2,65,28,11,67,73,80]),([w17,w3,w7,w1,w0,w6],[1,2,5,11,13,30,20,9,10,46,4,6,66,92,76,65,168,68,0]),([w41,w3,w2,w1,w0],[1,2,41,31,12,7,3,83,11,88,22,67,74,65,76,0]),([w12,w5,w0,w6,w4],[4,76,7,66,2,3,5,12,10,18,6,14,65,130,70,0]),([w62,w2,w1,w5,w0,w4],[2,7,3,10,16,1,79,6,12,70,67]),([w11,w2,w23,w1,w0,w4],[19,1,12,13,76,8,67,66,77,0]),([w10,w32,w3,w7,w1,w0],[22,12,8,7,66,9,69,15,65,113]),([w8,w3,w18,w7,w1,w0],[7,25,1,3,15,78,8,65,69,67,68,77,0])]
noncomputable def stop_G5x40:=[([w12,w5,w81,w0,w4],[5,4,103,67,2,10,9,18,12,1,14,65,0]),([w17,w2,w48,w5,w0,w4],[1,10,2,5,3,160,65,9,16,67,70]),([w15,w3,w12,w0,w6,w4],[1,4,5,11,22,13,76,66,10,15,71,67,89,77,0]),([w90,w15,w2,w0,w4],[71,5,10,2,1,16,4,7,3,27,14,66,72,74,0]),([w14,w13,w3,w1,w0],[1,11,3,7,9,5,22,2,31,65,6,83,66,68,96,0]),([w11,w8,w2,w1,w6,w4],[4,1,2,13,8,5,76,3,12,6,9,67,77,0]),([w2,w1,w58,w0,w6,w4],[14,11,1,8,2,5,20,10,82,6,4,66,161,71,0]),([w8,w3,w7,w1,w6],[7,77,2,3,1,10,27,8,9,4,6,24,66,65,78,0]),([w10,w8,w3,w7,w1,w0],[7,1,3,65,8,69,13,77,78,0]),([w3,w2,w54,w1,w0],[1,9,3,15,7,27,8,10,70,85,49,67,21,74,0])]
noncomputable def stop_G5x41:=[([w10,w12,w5,w0,w4],[79,7,14,2,3,9,4,65,66,12,78,0]),([w12,w2,w20,w5,w0,w4],[14,9,16,3,4,7,5,8,66,24,13,67,65,0]),([w17,w2,w20,w5,w0,w4],[14,16,10,3,2,7,4,9,8,5,13,66,65,0]),([w2,w1,w5,w6,w21,w4],[4,2,1,16,7,76,9,20,77,12,67,3,66,0]),([w10,w3,w12,w5,w0,w4],[4,9,17,22,3,11,66,1,19,52,12,32,6,68,0]),([w14,w3,w2,w1,w5,w0],[6,5,22,68,67,2,15,75,107,0]),([w14,w3,w19,w1,w0],[9,1,11,3,2,6,7,15,22,12,65,29,68,5,66,90,0]),([w10,w14,w3,w2,w1,w0],[1,3,11,7,6,96,5,2,65,69,79,0]),([w8,w3,w2,w54,w1,w0],[7,9,1,3,15,8,70,85,21,10,0]),([w3,w85,w18,w2,w1,w0],[1,3,6,11,7,8,9,5,36,71,67,80,69,65,70,0]),([w112,w14,w3,w2,w1,w0],[1,12,29,11,6,3,5,9,57,7,2,86,69,0])]
noncomputable def stop_G5x42:=[([w25,w12,w5,w0,w4],[108,5,67,2,10,1,9,12,4,25,74,65,0]),([w15,w3,w12,w2,w0,w4],[5,4,11,66,15,71,65,76,67,89,141,77,0])]
noncomputable def stop_G5x43:=[([w12,w19,w2,w5,w0,w4],[1,16,3,13,6,9,24,17,10,12,130,66,70,65]),([w17,w19,w2,w5,w0,w4],[1,3,16,7,6,10,208,9,2,66,70,65]),([w11,w19,w2,w1,w6,w4],[14,1,12,11,19,13,17,5,2,4,9,20,55,8,65,66,0]),([w15,w3,w12,w0,w4],[76,1,71,10,2,5,18,4,65,67,70,0]),([w10,w3,w7,w1,w6],[7,3,65,4,8,6,15,27,13,119,66,39,0]),([w15,w3,w2,w127,w0],[71,10,5,1,2,4,12,3,89,15,67,70,72,65,0]),([w15,w3,w2,w9,w0],[71,10,5,1,2,4,3,12,89,15,67,68,72,65,0]),([w10,w3,w96,w7,w1,w0],[4,3,12,22,7,15,66,8,65,75])]
noncomputable def stop_G5x44:=[([w10,w25,w3,w7,w1,w0],[4,3,12,10,65,66,26,19,8,116]),([w10,w7,w1,w5,w0],[78,13,2,16,3,4,10,9,65,66,12,111,0]),([w10,w3,w7,w1,w5,w0],[4,10,9,2,3,21,66,111,1,65,78,0]),([w10,w11,w13,w2,w1,w4],[4,7,12,1,11,8,14,9,13,2,17,6,26,39,66,0]),([w11,w18,w2,w1,w0,w4],[6,4,1,13,11,8,79,3,36,78,66,67,0]),([w77,w3,w7,w1,w0],[66,12,22,15,8,10,1,13,6,147,111,69,68,0]),([w2,w1,w58,w0,w4],[71,6,161,10,11,8,4,74,65,5,2,14,66,73,0]),([w15,w3,w7,w1,w0,w6],[13,2,77,65,30,10,4,15,66,113,89,0]),([w3,w18,w7,w1,w0],[78,13,1,11,3,25,15,6,66,75,8,69,67,79,0])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BN (BL stop_G5x5) (BL stop_G5x6)))) (BN (BN (BN (BL stop_G5x7) (BL stop_G5x8)) (BL stop_G5x9)) (BN (BL stop_G5x10) (BL stop_G5x11)))) (BN (BN (BN (BN (BL stop_G5x12) (BL stop_G5x13)) (BN (BL stop_G5x14) (BL stop_G5x15))) (BN (BN (BL stop_G5x16) (BL stop_G5x17)) (BN (BL stop_G5x18) (BL stop_G5x19)))) (BN (BN (BL stop_G5x20) (BL stop_G5x21)) (BN (BL stop_G5x22) (BN (BL stop_G5x23) (BL stop_G5x24)))))) (BN (BN (BN (BN (BL stop_G5x25) (BL stop_G5x26)) (BN (BL stop_G5x27) (BN (BL stop_G5x28) (BL stop_G5x29)))) (BN (BN (BL stop_G5x30) (BL stop_G5x31)) (BN (BL stop_G5x32) (BL stop_G5x33)))) (BN (BN (BN (BL stop_G5x34) (BL stop_G5x35)) (BN (BN (BL stop_G5x36) (BL stop_G5x37)) (BL stop_G5x38))) (BN (BN (BL stop_G5x39) (BL stop_G5x40)) (BN (BN (BL stop_G5x41) (BL stop_G5x42)) (BN (BL stop_G5x43) (BL stop_G5x44)))))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x23 : K true stop_T stop_t 4 stop_D4 stop_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x24 : K true stop_T stop_t 4 stop_D4 stop_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x25 : K true stop_T stop_t 4 stop_D4 stop_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x26 : K true stop_T stop_t 4 stop_D4 stop_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x27 : K true stop_T stop_t 4 stop_D4 stop_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x28 : K true stop_T stop_t 4 stop_D4 stop_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x29 : K true stop_T stop_t 4 stop_D4 stop_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x30 : K true stop_T stop_t 4 stop_D4 stop_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x31 : K true stop_T stop_t 4 stop_D4 stop_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x32 : K true stop_T stop_t 4 stop_D4 stop_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x33 : K true stop_T stop_t 4 stop_D4 stop_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x34 : K true stop_T stop_t 4 stop_D4 stop_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x35 : K true stop_T stop_t 4 stop_D4 stop_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x36 : K true stop_T stop_t 4 stop_D4 stop_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x37 : K true stop_T stop_t 4 stop_D4 stop_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x38 : K true stop_T stop_t 4 stop_D4 stop_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x39 : K true stop_T stop_t 4 stop_D4 stop_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x40 : K true stop_T stop_t 4 stop_D4 stop_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x41 : K true stop_T stop_t 4 stop_D4 stop_G5x41 = true := rfl
theorem stop_C5x42 : K true stop_T stop_t 4 stop_D4 stop_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x43 : K true stop_T stop_t 4 stop_D4 stop_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x44 : K true stop_T stop_t 4 stop_D4 stop_G5x44 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)) (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8)) (LL stop_B stop_W stop_I4 stop_C5x9)) (LN (LL stop_B stop_W stop_I4 stop_C5x10) (LL stop_B stop_W stop_I4 stop_C5x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LL stop_B stop_W stop_I4 stop_C5x13)) (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LL stop_B stop_W stop_I4 stop_C5x15))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17)) (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21)) (LN (LL stop_B stop_W stop_I4 stop_C5x22) (LN (LL stop_B stop_W stop_I4 stop_C5x23) (LL stop_B stop_W stop_I4 stop_C5x24)))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x25) (LL stop_B stop_W stop_I4 stop_C5x26)) (LN (LL stop_B stop_W stop_I4 stop_C5x27) (LN (LL stop_B stop_W stop_I4 stop_C5x28) (LL stop_B stop_W stop_I4 stop_C5x29)))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x30) (LL stop_B stop_W stop_I4 stop_C5x31)) (LN (LL stop_B stop_W stop_I4 stop_C5x32) (LL stop_B stop_W stop_I4 stop_C5x33)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x34) (LL stop_B stop_W stop_I4 stop_C5x35)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x36) (LL stop_B stop_W stop_I4 stop_C5x37)) (LL stop_B stop_W stop_I4 stop_C5x38))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x39) (LL stop_B stop_W stop_I4 stop_C5x40)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x41) (LL stop_B stop_W stop_I4 stop_C5x42)) (LN (LL stop_B stop_W stop_I4 stop_C5x43) (LL stop_B stop_W stop_I4 stop_C5x44)))))))
noncomputable def stop_G6x0:=[([w36,w2,w1,w5,w0,w4],[66,6,206,9,3,7,19,16,4,67,1,70,47,12,14,65,74,109,0]),([w3,w12,w2,w16,w0,w4],[66,68,1,7,6,12,8,65,70,71,0]),([w17,w3,w2,w1,w66,w0],[71,5,1,17,70,7,2,11,10,4,3,102,67,65,0]),([w3,w2,w101,w1,w0,w4],[65,7,3,9,2,8,69,13,100,67,187,0]),([w61,w3,w2,w1,w0,w4],[65,7,3,2,4,10,8,91,184,67,11,68,0]),([w2,w1,w5,w0,w88,w4],[67,9,6,2,1,4,3,16,17,66,28,14,125,12,70,69,0]),([w89,w2,w1,w5,w0,w4],[67,9,6,2,7,4,3,16,17,66,13,14,124,8,48,70,65,0]),([w32,w2,w1,w5,w0,w4],[67,9,22,6,7,25,3,75,66,21,48,4,68,65,0]),([w17,w3,w2,w1,w48,w0,w4],[1,7,11,2,10,5,167,71,9,40,70,65,0]),([w17,w3,w2,w1,w0,w6,w4],[1,4,5,11,7,2,66,42,10,23,6,65,71,68,76,92,83,67,70,0]),([w8,w3,w2,w23,w1,w0,w4],[1,3,15,85,69,65,5,71,8,70,94,67,93,0])]
noncomputable def stop_G6x1:=[([w173,w3,w2,w1,w0,w4],[66,12,6,9,2,8,1,13,17,67,69,22,5,80,73,65]),([w141,w3,w2,w1,w0,w4],[65,67,8,4,10,2,1,11,7,9,5,19,28,6,17,80,73,66]),([w25,w3,w19,w2,w1,w0,w4],[12,4,3,1,6,10,65,66,9,19,2,11,69,128]),([w10,w25,w3,w2,w1,w0,w4],[3,4,12,1,6,2,65,66,10,22,19,11,8,74,0]),([w13,w2,w1,w5,w0,w4],[66,5,9,99,1,3,10,16,4,2,69,6,70,26,12,14,67,110,98,0]),([w11,w2,w1,w16,w0,w4],[67,6,68,1,7,10,5,2,70,11,12,8,66,0]),([w3,w98,w2,w1,w0,w4],[65,1,11,6,200,66,9,67,3,100,68,73,0]),([w77,w3,w2,w1,w0,w4],[66,11,6,7,8,1,204,67,91,69,65,68,73,0]),([w91,w3,w2,w1,w0,w4],[71,6,29,9,2,136,3,11,69,5,94,65,73,67,0]),([w3,w2,w208,w1,w0,w4],[67,9,65,8,15,4,3,2,29,45,17,69,68,73]),([w3,w96,w2,w1,w0,w4],[66,15,11,22,4,10,8,17,7,67,65,13,73,80,74]),([w10,w3,w2,w38,w1,w0,w4],[7,25,3,1,2,69,72,5,8,78,15,68,91,0]),([w8,w3,w23,w1,w0,w4],[71,1,2,69,85,3,15,5,8,70,43,65,94,67,0]),([w3,w18,w1,w0,w4],[94,1,11,6,3,7,71,4,79,67,5,25,68,72,69,73,0]),([w3,w18,w2,w1,w0,w4],[1,11,6,4,3,13,94,71,67,68,65,36,79,69,66,73,0])]
noncomputable def stop_G6x2:=[([w25,w2,w33,w1,w0,w4],[67,65,11,5,8,17,1,7,13,10,2,28,74,19]),([w3,w2,w33,w38,w1,w0,w4],[4,7,10,3,2,25,67,8,103,18,1,9,65,74,69,70,0]),([w25,w3,w2,w38,w1,w0,w4],[4,8,5,1,10,3,2,67,25,9,50,65,108,74,0]),([w8,w2,w1,w5,w0,w4],[67,9,68,1,19,2,70,69,16,8,3,66,65,134,0]),([w3,w12,w1,w0,w6,w4],[76,1,4,11,22,7,5,2,66,18,10,33,32,6,77,71,67,69,83,79,0]),([w10,w3,w19,w1,w0,w4],[65,4,3,13,8,69,10,24,1,34,20,26,182,0]),([w3,w19,w2,w1,w6,w4],[65,1,11,4,6,164,15,66,20,2,5,42,69,0]),([w10,w3,w2,w1,w6,w4],[65,7,3,4,6,2,72,11,15,5,66,20,1,26,17,80,0]),([w3,w2,w24,w1,w0,w6,w4],[1,4,2,65,7,76,66,20,9,6,72,77,82,93,71,83,0]),([w10,w3,w96,w2,w1,w0,w4],[3,4,11,7,25,22,15,2,66,10,72,74,0]),([w150,w3,w2,w1,w0,w4],[68,1,6,7,11,5,3,70,22,2,8,69,66,74,65])]
noncomputable def stop_G6x3:=[([w2,w33,w1,w5,w0,w4],[67,6,7,66,17,10,2,3,16,15,13,4,14,68,18,1,74,65,186,0]),([w3,w2,w209,w33,w1,w0],[66,11,15,4,8,10,7,65,67,2,18,13,1,9,115,80]),([w25,w2,w1,w5,w0,w4],[67,5,4,1,3,17,10,2,21,28,25,66,68,47,74,65,70,0]),([w25,w32,w2,w1,w0,w4],[66,12,6,4,1,10,8,13,2,17,67,28,65,74,7,47,11,92,0]),([w11,w2,w1,w0,w21,w4],[67,9,68,1,7,19,2,70,16,8,12,23,0]),([w31,w3,w2,w1,w0,w4],[68,10,1,69,11,9,3,70,8,2,65,26,94,142,67,0]),([w3,w2,w200,w1,w0,w4],[65,68,10,3,15,8,1,69,9,2,42,70,85]),([w3,w189,w2,w1,w0,w4],[71,66,8,2,6,9,17,3,25,69,21])]
noncomputable def stop_G6x4:=[([w19,w2,w1,w5,w0,w4],[4,3,1,16,9,6,14,10,110,66,65,19,2,69,20,12,68,67,100,97,0]),([w10,w2,w1,w5,w0,w4],[14,16,7,1,3,2,6,4,97,66,19,79,9,26,12,67,91,110,0]),([w3,w19,w2,w1,w5,w0,w4],[4,9,6,10,3,21,66,100,1,2,24,17,69,65,68,70,96,128]),([w10,w3,w2,w1,w5,w0,w4],[4,22,6,3,21,66,91,2,9,65,1,97,70,86,0]),([w3,w2,w1,w0,w230,w4],[65,68,10,3,7,2,23,9,15,67,4,74,70]),([w107,w3,w2,w1,w0,w4],[65,71,1,9,2,8,12,69,85,11,6,66,73]),([w17,w3,w2,w9,w1,w0],[71,5,7,2,68,1,10,4,6,11,38,127,102,67,65,0]),([w84,w2,w1,w0,w4],[68,10,7,5,12,1,6,3,66,9,2,8,65,70,0]),([w3,w84,w2,w1,w0,w4],[66,68,9,2,12,5,8,70,109,69,65]),([w22,w2,w1,w0,w4],[92,7,12,10,6,3,1,67,22,65,5,11,4,82,0]),([w8,w3,w2,w1,w6,w4],[7,4,2,8,5,93,1,3,22,71,76,65,6,69,67,34,33,66,70,0]),([w10,w8,w3,w2,w1,w0,w4],[1,3,2,65,69,8,6,72,93,67,71,70,86,0]),([w3,w192,w2,w1,w0,w4],[67,9,5,12,2,17,1,66,8,28,69,65,73,80]),([w3,w23,w1,w0,w4],[85,10,1,12,5,71,3,65,7,15,67,76,18,72,68,69,0]),([w3,w2,w23,w1,w0,w4],[65,1,15,3,85,66,71,12,76,46,74,68,88,73,0]),([w8,w3,w18,w1,w0,w4],[71,1,2,69,94,3,15,4,11,6,8,43,70,85,67,0])]
noncomputable def stop_G6x5:=[([w159,w3,w2,w1,w0,w4],[65,67,11,6,7,9,2,13,8,1,22,15,80,73,69,66]),([w3,w65,w2,w1,w0,w4],[69,1,2,11,9,211,3,5,98,67,65,68,73,0]),([w25,w3,w65,w2,w1,w0,w4],[12,4,51,10,1,11,2,5,66,8,9,50,65,74]),([w36,w3,w2,w1,w0,w4],[65,129,6,3,9,7,66,67,68,47,40,73,109,0]),([w3,w2,w1,w0,w88,w4],[67,9,65,1,6,12,2,28,23,17,19,7,8,5,73,80,66]),([w3,w2,w205,w1,w0,w4],[66,68,1,7,6,12,8,30,65,11,73]),([w76,w3,w2,w1,w0,w4],[65,1,11,6,201,66,9,67,3,98,68,73,0]),([w3,w2,w79,w1,w0,w4],[65,7,11,6,203,66,22,67,47,3,82,68,92,73,0]),([w10,w32,w3,w2,w1,w0,w4],[3,4,11,22,25,2,66,82,69,15,8,65,0]),([w64,w3,w2,w1,w0,w4],[71,66,12,10,6,17,2,8,4,65,37]),([w22,w3,w2,w1,w0,w4],[67,5,22,4,12,10,3,17,82,11,8,65,66,68,73]),([w8,w3,w18,w2,w1,w0,w4],[1,4,3,15,67,8,69,94,6,43,65,71,70,93,0])]
noncomputable def stop_G6x6:=[([w89,w3,w2,w1,w0,w4],[67,9,15,8,2,7,17,66,69,13,3,1,12,5,80,73,0]),([w3,w188,w2,w1,w0,w4],[71,68,2,1,9,7,15,3,8,70,66,65,0]),([w15,w3,w2,w1,w0,w6,w4],[4,1,2,5,66,65,20,10,15,88,76,82,93,83,71,67,0]),([w10,w13,w3,w1,w0,w4],[65,4,3,1,72,11,9,10,69,2,22,6,66,79,86,0])]
noncomputable def stop_G6x7:=[([w2,w9,w1,w5,w0],[68,2,19,9,5,1,7,14,3,4,75,67,0]),([w2,w1,w49,w5,w0],[70,2,19,9,5,14,1,7,66,3,16,4,75,0]),([w3,w2,w9,w1,w5,w0],[67,9,5,25,2,68,75,6,4,0]),([w3,w2,w1,w49,w5,w0],[67,9,5,25,70,2,75,17,66,4,0]),([w17,w3,w2,w16,w0,w4],[71,65,1,6,3,8,10,2,68,11,23,4,66]),([w3,w2,w1,w0,w60,w4],[65,68,9,2,7,21,12,70,157,67,69,0]),([w3,w12,w2,w1,w0,w6,w4],[1,4,11,5,13,66,76,2,20,9,23,6,77,82,65,112,83,92,0]),([w26,w3,w2,w1,w0],[68,15,10,1,7,34,21,8,5,129,6,74,80,73,65,0]),([w3,w12,w2,w1,w0,w30,w4],[4,1,6,11,9,67,65,19,7,24,23,66,68,75,144,71,0]),([w3,w2,w1,w0,w50,w4],[65,1,11,10,21,5,13,2,71,166,67,43,76,74,69,88,73,0]),([w17,w44,w3,w2,w0,w4],[66,15,1,68,7,3,65,11,5,70,23,71,0])]
noncomputable def stop_G6x8:=[([w2,w1,w20,w5,w0,w4],[9,2,4,3,16,5,7,14,124,67,8,66,68,101,125,0]),([w3,w2,w1,w20,w0,w4],[69,2,21,9,7,124,5,101,3,66,68,67,73,0]),([w3,w2,w1,w20,w5,w0,w4],[9,2,5,3,21,67,174,7,101,70,65,0]),([w10,w3,w12,w1,w0,w4],[79,7,4,1,11,2,15,22,6,65,37,5,34,26,32,71,67,94,76,70,69,86,0]),([w13,w3,w1,w0,w6,w4],[65,1,11,4,10,24,66,72,69,2,20,26,83,76,0]),([w71,w8,w3,w2,w0,w4],[65,69,1,3,72,8,10,11,71,21,70,0])]
noncomputable def stop_G6x9:=[([w25,w3,w12,w1,w0,w4],[108,67,5,4,11,10,2,112,18,37,9,23,25,66,0]),([w34,w2,w1,w5,w0,w4],[66,5,195,9,3,19,1,16,4,112,70,18,14,67,65,0]),([w2,w1,w5,w81,w0,w4],[67,6,10,2,7,3,4,16,17,66,13,14,18,9,12,1,65,70,75,0]),([w73,w2,w1,w5,w0,w4],[66,5,10,3,16,4,1,2,17,67,28,14,9,47,11,75,70,65,0]),([w2,w1,w5,w0,w30,w4],[67,9,6,75,1,3,66,4,2,16,14,68,69,0]),([w3,w34,w2,w1,w0,w4],[66,11,158,6,4,3,9,1,67,18,25,68,69,65,73,0]),([w11,w7,w2,w1,w0],[70,75,12,6,13,8,10,1,5,14,4,3,11,0]),([w32,w2,w1,w0,w30,w4],[65,67,9,8,75,1,12,6,7,66]),([w3,w186,w2,w1,w0,w4],[71,66,11,10,6,17,2,23,4,25,1,3])]
noncomputable def stop_G6x10:=[([w3,w12,w2,w33,w1,w0,w4],[5,4,7,11,15,66,18,1,123,9,103,23,148,67,65,115,172,0]),([w22,w2,w1,w0,w6,w4],[65,1,11,4,5,72,3,66,2,20,10,6,74,67,92,0]),([w2,w1,w87,w0,w4],[68,10,19,1,5,8,3,66,9,2,69,70,16,65,101,0]),([w3,w2,w1,w87,w0,w4],[66,68,9,2,8,5,3,101,70,67]),([w3,w2,w1,w223,w0,w4],[66,68,1,7,6,12,8,65,2,11,70])]
noncomputable def stop_G6x11:=[([w2,w1,w5,w0,w6,w4],[66,5,2,3,16,1,4,178,7,20,9,12,6,14,70,76,82,67,97,0]),([w3,w12,w19,w2,w1,w0,w4],[1,4,11,6,65,13,9,69,10,20,24,15,23,100,96,128,79,66,0]),([w3,w2,w1,w69,w0,w4],[65,1,3,9,2,8,69,13,71,67,181,0]),([w138,w3,w2,w1,w0,w4],[65,71,7,10,11,2,6,23,17,9,3,5,16,80,73,67]),([w10,w17,w3,w2,w1,w0,w4],[1,4,13,11,6,65,2,10,26,15,23,68,67,66,79,97,86,0]),([w8,w3,w2,w1,w0,w6,w4],[1,3,2,69,65,8,5,72,15,71,68,83,67,70,0]),([w8,w13,w3,w2,w1,w4],[1,4,69,9,8,5,10,3,13,139,71,70,36,2,34,65,66,67,93,0]),([w3,w2,w38,w0,w21,w4],[65,68,9,7,11,3,67,72,1,16,8,71,69,0])]
noncomputable def stop_G6x12:=[([w3,w2,w1,w81,w0,w4],[67,65,7,6,12,10,2,13,8,17,18,1,37,9,11,73,80,66,0]),([w28,w2,w1,w5,w0,w4],[9,14,2,16,3,5,4,1,10,125,67,12,48,66,68,124,65,105,0]),([w3,w2,w38,w1,w0,w30,w4],[2,9,25,1,3,8,69,67,65,71,74,70,68]),([w15,w3,w2,w1,w0,w4],[71,5,1,10,2,88,65,15,68,40,4,67,74,85,73,0]),([w3,w2,w9,w1,w0,w6],[1,4,12,22,5,7,3,83,11,2,31,67,76,75,20,9,72,6,66,90,65,68,86,0]),([w3,w2,w1,w0,w231,w4],[65,67,1,6,11,13,10,2,8,17,92,9,15,73,66,68,0]),([w45,w3,w19,w2,w1,w0,w4],[4,9,6,1,3,15,30,21,66,12,18,53,2,71,24,17,110,68,70]),([w13,w3,w19,w2,w1,w4],[65,1,11,4,185,66,15,9,20,6,26,10,69,0]),([w27,w2,w1,w0,w6,w4],[65,1,11,4,5,2,188,3,66,20,18,19,82,92,71,0])]
noncomputable def stop_G6x13:=[([w3,w19,w1,w0,w6,w4],[65,3,4,13,9,8,69,10,1,164,6,66,0]),([w8,w3,w2,w0,w21,w4],[71,65,7,9,72,1,11,68,3,8,69]),([w121,w2,w1,w0,w4],[68,10,1,5,12,6,65,3,9,4,23,66,74,70,72,105]),([w3,w121,w2,w1,w0,w4],[66,105,9,67,6,70,12,68,72]),([w3,w2,w1,w0,w59,w4],[65,3,22,1,10,8,5,212,67,82,11,92,68,73,0]),([w25,w3,w2,w1,w0,w59,w4],[12,4,3,10,1,2,34,5,66,65,22,11,8,69,74]),([w3,w2,w9,w1,w0,w30],[67,9,4,6,3,2,75,144,11,31,7,65,68,0]),([w31,w3,w2,w1,w4],[68,10,1,5,11,7,6,3,142,8,70,69,0]),([w3,w2,w1,w48,w0,w4],[69,1,11,2,9,167,3,5,67,13,65,71,68,73,0]),([w3,w2,w38,w1,w0,w6,w4],[1,25,3,2,69,8,76,65,6,77,66,82,101,93,0]),([w10,w13,w3,w2,w1,w4],[65,1,11,4,193,3,66,5,15,36,6,26,69,72,0])]
noncomputable def stop_G6x14:=[([w3,w2,w33,w9,w1,w0],[67,5,4,3,11,10,2,15,156,115,1,8,65,0]),([w25,w3,w2,w9,w1,w0],[67,5,4,12,2,10,3,156,154,11,6,7,8,38,65,0]),([w17,w3,w2,w1,w0,w50,w4],[1,5,11,10,2,7,71,166,65,70,76,69,67,0]),([w2,w55,w1,w0,w4],[68,10,1,6,11,5,3,4,9,66,2,70,16,74,69,0]),([w3,w2,w55,w1,w0,w4],[66,68,9,11,5,2,23,70,67,112,69,65]),([w17,w3,w19,w2,w1,w0,w4],[1,4,11,13,65,6,10,69,9,2,42,217,15,96,66,0]),([w3,w19,w2,w9,w1,w0],[1,4,12,9,3,15,29,96,10,6,7,11,67,65,14,2,5,20,8,75,68,66,86,90,128,0]),([w10,w3,w2,w9,w1,w0],[7,4,3,11,1,22,15,86,6,2,72,67,79,9,5,14,26,75,65,96,83,66,0])]
noncomputable def stop_G6x15:=[([w28,w3,w2,w1,w5,w0,w4],[9,4,2,3,5,105,66,10,1,69,70,67,0]),([w3,w2,w1,w60,w4],[68,1,9,2,21,6,7,11,65,157,70,3,66,0]),([w10,w3,w12,w2,w1,w0,w4],[7,4,11,1,6,65,79,9,2,36,15,23,94,66,91,86,97,78,0]),([w179,w3,w2,w1,w0,w4],[67,9,4,12,6,71,2,3,23,17,66,65]),([w3,w53,w2,w1,w0,w4],[65,1,11,6,21,190,9,15,67,20,71,68,66,73,0]),([w3,w12,w33,w1,w0,w4],[103,67,15,2,10,11,18,9,1,65,30,37,23,4,74,0]),([w73,w3,w2,w1,w0,w4],[67,5,30,4,11,2,3,17,1,23,25,66,7,9,12,80,73,123,65,69]),([w25,w3,w12,w2,w1,w0,w4],[5,4,1,11,6,67,108,9,47,23,65,74,66,154,163,152,0]),([w182,w3,w2,w1,w0,w4],[66,68,7,11,1,6,4,30,3,22,23,69,65,70]),([w3,w197,w2,w1,w0,w4],[65,68,15,1,11,21,5,30,6,10,70,74,67])]
noncomputable def stop_G6x16:=[([w32,w3,w12,w2,w1,w0,w4],[11,9,7,6,66,23,17,67,48,13,75,24,68,135,65,69,71,70,0]),([w13,w3,w2,w9,w1,w0],[7,3,11,4,1,9,5,90,10,31,67,2,6,26,8,75,68,66,65,83,96,99,0]),([w3,w7,w2,w1,w0,w21],[65,70,10,4,9,7,21,12,15,49,3,67,75,66,68,0]),([w28,w3,w2,w1,w0,w4],[65,105,10,3,9,1,5,67,125,48,2,68,73,0]),([w13,w3,w2,w99,w1,w0],[65,1,11,4,66,8,9,13,90,6,10,26,69,99,83,70,0]),([w8,w3,w2,w9,w1,w0],[71,68,2,1,7,9,15,3,8,38,122,65,69,67,0])]
noncomputable def stop_G6x17:=[([w17,w2,w1,w5,w0,w4],[67,5,68,1,7,10,6,2,70,11,66,95,0]),([w13,w3,w12,w2,w1,w0,w4],[1,4,11,13,5,9,65,6,10,36,24,23,76,66,70,98,69,90,99,0]),([w3,w7,w2,w1,w16,w0],[66,70,1,7,12,8,6,4,65,10,11,68]),([w17,w13,w3,w2,w1,w0,w4],[1,4,7,11,5,10,66,168,9,2,6,26,69,65,90,70,0]),([w10,w45,w3,w2,w1,w0,w4],[4,2,15,1,3,21,66,22,71,9,12,53,79,78,97]),([w32,w3,w2,w9,w1,w0],[67,22,25,9,12,3,6,75,135,31,1,11,69,0]),([w8,w3,w2,w1,w56,w0],[71,70,2,1,69,3,8,12,15,68,67,65,0])]
noncomputable def stop_G6x18:=[([w3,w7,w2,w1,w0,w6],[65,1,8,4,66,11,13,83,77,20,6,131,75,72,70,0]),([w11,w17,w2,w1,w0,w4],[67,5,68,7,1,10,6,2,70,12,11,23,95,0]),([w11,w2,w1,w0,w6,w4],[4,1,11,2,5,13,8,114,82,76,20,9,6,14,66,67,70,98,91,0]),([w13,w3,w2,w1,w21,w4],[65,1,175,9,10,12,21,5,4,67,6,70,7,34,69,71,72,66,0]),([w3,w7,w2,w1,w0,w30],[66,8,4,9,6,10,65,144,75,7,49,68,0]),([w3,w2,w24,w0,w4],[68,1,9,2,3,5,7,11,66,6,65,70,80,106]),([w15,w3,w2,w0,w4],[88,1,3,10,15,11,7,71,66,5,65,4,72,0]),([w10,w44,w3,w1,w0,w4],[79,65,3,7,2,4,8,22,15,66,10,9,11,86])]
noncomputable def stop_G6x19:=[([w17,w3,w2,w38,w0,w4],[68,1,5,7,6,3,11,10,2,70,8,23,65,71,67,0]),([w44,w3,w1,w0,w6,w4],[76,65,2,3,7,8,66,22,11,42,18,40,6,5,85,83,70,0]),([w3,w7,w1,w0,w6],[1,3,4,83,12,10,13,66,77,113,2,8,24,6,65,75,70,86,0]),([w13,w3,w2,w1,w57,w0,w4],[1,11,7,9,126,69,10,2,15,65,26,66,90,68,0]),([w3,w2,w1,w0,w136,w4],[65,71,1,5,11,10,2,8,27,66,9,88,6,73,74,0]),([w17,w3,w7,w2,w1,w0],[1,6,70,7,5,25,30,11,66,10,4,102,15,75,65,67,0]),([w15,w3,w2,w0,w6,w4],[65,1,11,4,5,2,66,88,3,20,10,15,68,0]),([w3,w2,w9,w1,w0,w21],[71,9,1,2,68,7,4,15,12,65,121,67,72,0]),([w10,w11,w2,w1,w0,w4],[14,7,12,1,8,2,6,4,180,19,11,91,79,9,5,3,26,67,100,82,97,0]),([w3,w2,w1,w224,w0,w4],[71,65,6,1,9,12,2,21,17,67,73,80,69]),([w75,w3,w2,w1,w0,w4],[67,5,7,4,11,10,2,189,65,6,123,1,40,68,69,73,0]),([w3,w2,w1,w0,w228,w4],[65,68,9,2,3,7,8,15,66,70,74])]
noncomputable def stop_G6x20:=[([w3,w2,w9,w1,w16,w0],[71,6,68,2,7,1,10,4,5,3,12,8,65,102,67,0]),([w8,w3,w12,w2,w0,w4],[68,7,9,1,11,15,3,8,70,67,65,33,66,0]),([w17,w8,w3,w2,w0,w4],[71,1,10,2,7,8,15,11,4,207,68,65,43,3,46,88,0]),([w3,w2,w1,w57,w0,w4],[71,9,5,1,2,126,7,11,65,15,69,68,73,0]),([w3,w2,w1,w67,w0,w4],[71,6,9,7,2,205,12,25,66,11,69,67,65,74,73,0]),([w3,w2,w24,w0,w6,w4],[65,1,11,4,66,72,3,7,2,20,9,6,76,88,70,68,0]),([w3,w2,w1,w225,w16,w0],[71,6,65,1,70,12,66,8,11,4,68])]
noncomputable def stop_G6x21:=[([w25,w3,w7,w2,w1,w0],[66,12,5,25,8,10,1,4,15,116,154,2,11,65,152,0]),([w10,w3,w2,w1,w47,w0,w4],[4,1,7,3,2,6,65,8,10,26,15,72,68,86,0]),([w83,w3,w2,w1,w0,w4],[65,1,11,15,66,140,9,5,67,68,73,0]),([w3,w2,w198,w1,w0,w4],[66,68,1,11,7,6,8,65,10,73]),([w3,w19,w7,w2,w1,w0],[65,1,4,3,8,13,9,15,10,96,6,66,24,20,75,86,68,0]),([w3,w2,w1,w47,w0,w4],[71,6,1,10,2,3,194,7,65,8,37,4,94,68,73,0]),([w10,w3,w7,w2,w1,w0],[65,7,3,4,8,6,13,1,86,11,15,66,9,26,111,78,72,0]),([w10,w3,w2,w210,w1,w0,w4],[7,4,3,1,25,2,6,15,8,79,9,5,26,65,71,91,78,0])]
noncomputable def stop_G6x22:=[([w7,w2,w1,w5,w0],[70,13,10,1,3,6,5,4,16,66,14,9,75,0]),([w3,w7,w2,w1,w5,w0],[66,70,10,25,9,5,3,21,4,75,6,65,0]),([w11,w2,w9,w1,w0],[68,2,19,75,7,1,4,9,12,5,14,11,120,0]),([w3,w2,w1,w0,w39,w6],[65,1,11,4,66,72,3,7,77,2,20,9,6,83,70,80,0]),([w13,w3,w7,w2,w1,w0],[65,1,11,4,5,66,8,9,90,6,24,10,26,133,68,0]),([w8,w3,w7,w2,w1,w0],[7,70,10,1,25,15,3,8,9,49,65,75,66,69,67,68,0])]
noncomputable def stop_G6x23:=[([w12,w2,w5,w0,w4],[68,9,1,6,5,7,16,3,66,70,10,12,95,0]),([w17,w2,w5,w0,w4],[1,95,5,7,6,3,10,67,16,2,4,68,66,14,74,0]),([w3,w12,w2,w5,w0,w4],[66,68,9,5,21,3,11,112,12,37,6,70,67,0]),([w62,w3,w2,w1,w0,w4],[65,7,3,2,8,10,214,6,71,1,11,67,79,73,0]),([w44,w3,w33,w1,w0,w4],[67,65,15,3,9,8,17,2,10,18,13,11,1,40,74,68]),([w44,w25,w3,w1,w0,w4],[66,12,5,4,2,8,10,67,17,9,109,65,30,11,68]),([w2,w1,w5,w16,w0,w4],[67,6,68,1,7,10,2,70,12,3,16,66,95,0]),([w32,w3,w7,w2,w1,w0],[66,25,12,9,8,6,75,10,135,49,69,65,68,0])]
noncomputable def stop_G6x24:=[([w3,w2,w1,w6,w21,w4],[65,1,11,5,21,22,4,72,71,68,2,7,34,9,20,3,67,93,66,76,70,0]),([w11,w8,w2,w1,w0,w4],[67,68,1,9,19,2,70,69,18,3,12,8,65,0]),([w3,w2,w1,w0,w232,w21],[72,7,9,67,65,12,70,16,3,68]),([w71,w25,w3,w2,w1,w0,w4],[4,2,1,12,5,10,21,67,65,3,9,11,74,0]),([w40,w3,w2,w1,w0,w4],[71,6,1,9,2,202,8,65,4,69,66,74,73,67,0]),([w3,w2,w1,w80,w0,w4],[67,6,1,30,2,12,4,163,5,215,65,37,8,25,68,66,69,73,0]),([w11,w13,w2,w1,w0,w4],[4,1,13,11,8,9,5,150,98,10,2,6,70,26,14,66,67,82,100,0]),([w13,w3,w194,w2,w1,w0,w4],[1,4,11,13,9,65,69,6,66,10,26,24,23,76,71,70,98,90,99])]
noncomputable def stop_G6x25:=[([w3,w7,w2,w33,w1,w0],[66,11,15,4,8,7,65,10,115,18,1,2,148,116,192,0]),([w71,w32,w3,w2,w1,w0,w4],[9,4,22,12,21,10,65,67,69,71,74,68,70]),([w2,w1,w5,w0,w21,w4],[67,9,68,1,19,7,2,70,12,3,16,66,0]),([w17,w45,w3,w2,w0,w4],[71,66,10,5,68,3,2,12,21,74,70,95]),([w14,w3,w2,w1,w0],[1,11,3,6,7,5,2,68,107,15,67,65,102,69,0]),([w17,w3,w2,w5,w0,w4],[67,5,30,4,21,11,2,17,3,123,23,25,66,40,68,0]),([w11,w19,w2,w1,w0,w4],[4,1,11,9,6,8,14,100,155,12,10,19,65,3,2,5,20,68,67,69,110,91,98,0]),([w10,w3,w7,w1,w0],[7,4,3,86,12,1,2,10,6,15,65,111,78,5,8,83,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BN (BN (BL stop_G6x3) (BL stop_G6x4)) (BN (BL stop_G6x5) (BL stop_G6x6)))) (BL stop_G6x7)) (BN (BN (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BN (BL stop_G6x10) (BL stop_G6x11))) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BL stop_G6x16) (BL stop_G6x17))))) (BN (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))) (BN (BN (BL stop_G6x21) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BL stop_G6x24) (BL stop_G6x25)))))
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
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LL stop_B stop_W stop_I5 stop_C6x2))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4)) (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)))) (LL stop_B stop_W stop_I5 stop_C6x7)) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)) (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11))) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17))))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)))))
noncomputable def stop_G7x0:=[([w2,w1,w5,w0,w4],[9,2,6,120,3,1,7,5,4,19,16,68,74,14,0]),([w3,w2,w1,w5,w0,w4],[75,10,6,3,34,9,5,67,21,25,68,2,66,73,0]),([w8,w3,w2,w1,w0,w4],[1,121,9,7,3,67,15,2,4,68,8,71,12,43,25,74,69,122,73,0]),([w3,w19,w2,w1,w0,w4],[29,138,3,12,9,6,1,65,10,34,15,69,100,11,2,5,20,68,137,131,73,0]),([w10,w3,w2,w1,w0,w4],[7,137,12,1,3,4,2,6,65,15,91,11,9,5,34,26,68,138,133,73,0]),([w13,w3,w2,w1,w0,w4],[1,131,3,11,7,66,9,5,10,4,65,98,2,6,26,69,68,133,138,73,0]),([w3,w2,w33,w1,w0,w4],[3,172,6,11,74,10,65,15,7,5,4,2,67,1,68,73,0]),([w25,w3,w2,w1,w0,w4],[3,210,6,74,10,12,5,4,67,1,11,2,7,66,25,68,73,0]),([w3,w2,w38,w1,w0,w4],[68,10,1,6,3,7,2,8,5,101,70,121,69,12,56,73,74,0]),([w32,w3,w2,w1,w0,w4],[75,3,10,11,22,25,6,66,7,67,9,1,69,13,68,73,0])]
noncomputable def stop_G7x1:=[([w3,w2,w9,w1,w0],[1,10,6,34,3,11,73,7,5,9,25,2,75,15,68,0]),([w3,w2,w1,w0,w30,w4],[75,10,3,6,9,4,65,8,1,11,2,67,7,28,66,68,73,0]),([w17,w3,w2,w1,w0,w4],[1,102,6,7,5,11,71,10,68,4,2,67,3,40,15,25,74,127,73,0]),([w45,w3,w2,w1,w0,w4],[68,30,15,74,7,3,1,5,21,2,70,120,73,66,0]),([w3,w12,w2,w1,w0,w4],[68,15,1,9,11,7,4,5,6,112,70,10,3,37,23,102,74,73,0]),([w3,w2,w1,w0,w6,w4],[1,133,12,5,66,22,7,4,3,11,65,2,82,20,9,6,68,74,131,137,73,0])]
noncomputable def stop_G7x2:=[([w3,w2,w1,w16,w0,w4],[1,127,6,7,71,12,10,3,5,65,68,2,4,67,37,11,74,102,73,0]),([w3,w7,w2,w1,w0],[13,3,6,1,11,73,10,34,5,9,75,25,15,70,8,0]),([w11,w2,w1,w0,w4],[75,6,9,11,2,7,8,4,1,5,19,68,3,14,120,0]),([w71,w3,w2,w1,w0,w4],[68,10,1,6,21,7,11,5,65,9,122,70,3,105,43,73,72,74,0]),([w3,w2,w1,w0,w21,w4],[1,122,9,2,7,12,71,15,65,21,68,11,4,67,56,3,74,121,73,0]),([w44,w3,w2,w1,w0,w4],[68,15,1,9,3,7,66,8,65,127,11,109,40,5,73,70,74,0])]
noncomputable def stop_D7:=(BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2))
noncomputable def stop_G8x0:=[([w3,w2,w1,w0,w4],[1,80,9,3,6,11,2,7,34,5,74,15,25,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (973404868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 77121079092036176136630857064924904132
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨3, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨7, by omega⟩ ⟨23, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨3, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨7, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨23, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof0


namespace Cof1
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffff00ffffff00ffffff00ffffff00
def w6:=0xfafafafafafafafafafafafafafafafa
def w7:=0xcccc0000cccc0000cccc0000cccc
def w8:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w9:=0x22222222222222222222222222222222
def w10:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w11:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w12:=0x30303030303030303030303030303030
def w13:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w14:=0xf000f000f000f000f000f000f000f0
def w15:=0x33333300333333003333330033333300
def w16:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w17:=0x33303330333033303330333033303330
def w18:=0xcccccc00cccccc00cccccc00cccccc00
def w19:=0x50505050505050505050505050505050
def w20:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w21:=0xf000f000f000f000f000f000f000f000
def w22:=0xffccffccffccffccffccffccffccffcc
def w23:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w24:=0xf0f00000f0f00000f0f00000f0f0
def w25:=0xfafa0000fafa0000fafa0000fafa
def w26:=0xc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cc
def w27:=0xffffffccffffffccffffffccffffffcc
def w28:=0xf000f000f000f000f000f000f000f00
def w29:=0x33003300330033003300330033003300
def w30:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w31:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w32:=0xcc000000cc000000cc000000cc
def w33:=0x32323232323232323232323232323232
def w34:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w35:=0xfafafa00fafafa00fafafa00fafafa00
def w36:=0xeeee0000eeee0000eeee0000eeee
def w37:=0xfcfc0000fcfc0000fcfc0000fcfc
def w38:=0x300030003000300030003000300030
def w39:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w40:=0x44444444444444444444444444444444
def w41:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w42:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w43:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w44:=0xdd10dd10dd10dd10dd10dd10dd10dd10
def w45:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w46:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w47:=0xf5f5f5c4f5f5f5c4f5f5f5c4f5f5f5c4
def w48:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w49:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w50:=0xffffccccffffccccffffccccffffcccc
def w51:=0xfa000000fa000000fa000000fa
def w52:=0xc0cc0000c0cc0000c0cc0000c0cc
def w53:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w54:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w55:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w56:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w57:=0xf0fcfcc0f0fcfcc0f0fcfcc0f0fcfcc
def w58:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w59:=0x11101110111011101110111011101110
def w60:=0x22202220222022202220222022202220
def w61:=0x30003000300030003000300030003000
def w62:=0x33223322332233223322332233223322
def w63:=0x3333f3f03333f3f03333f3f03333f3f0
def w64:=0x54545454545454545454545454545454
def w65:=0x55105510551055105510551055105510
def w66:=0x55555500555555005555550055555500
def w67:=0x55555544555555445555554455555544
def w68:=0xaa20aa20aa20aa20aa20aa20aa20aa20
def w69:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w70:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w71:=0xbabababababababababababababababa
def w72:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w73:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w74:=0xcececececececececececececececece
def w75:=0xcfcfcfcccfcfcfcccfcfcfcccfcfcfcc
def w76:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w77:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w78:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w79:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w80:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w81:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w82:=0xf050f050f050f050f050f050f050f050
def w83:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w84:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w85:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w86:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w87:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w88:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w89:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w90:=0xffff4444ffff4444ffff4444ffff4444
def w91:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w92:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w93:=0xffffffaaffffffaaffffffaaffffffaa
def w94:=0xfffffff0fffffff0fffffff0fffffff0
def s1_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w76,w0],[1,2]),([w1,w79],[1,6])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w41,w1,w0],[1,4,3]),([w19,w1,w0],[1,4,2,7,0]),([w1,w11,w0],[3,5,1,6,2,0]),([w9,w1,w0],[7,3,1])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w1,w0],[2,5,4,8,3,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x98989898989898989898989898989898
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (4,5)) (RL (4,0))) (RL (4,6))) (RN (RL (3,2)) (RL (3,1)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w33,w2],[3,1,2]),([w64,w1],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w2,w1,w31],[1,2,5,4,0]),([w12,w2,w1],[2,1,3]),([w2,w1,w6],[4,3,2,5,0]),([w19,w2,w1],[4,3,1])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w1,w0],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w2,w20],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w2,w20,w0],[1,6,3,2,5]),([w16,w2,w1],[1,4,0]),([w12,w2,w0],[1,6,0]),([w2,w20],[1,8,2,3]),([w2,w20,w1],[1,4,7,5,2])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w2,w1,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w2,w1,w0],[1,2,4,3])]
noncomputable def s4_D2:=(BL s4_G2x0)
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x2de02de02de02de02de02de02de02de0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,3,2]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=1) s5_B s3_B s3_L rfl,mkSlice (w:=4) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (2,[(3,1,2)]))) (RL (1,[(1,1,2)]))) (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RL (0,[(3,0,2),(1,3,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,2)]))) (RL (1,[(3,1,2)]))) (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(2,3,0)]))) (RL (2,[(0,1,2)])))))
def s5_t : Tabs := (12,28,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (13,1))) (RN (RL (8,0)) (RL (6,0)))) (RN (RN (RL (5,1)) (RL (11,14))) (RL (13,14)))) (RN (RN (RN (RL (6,4)) (RL (6,14))) (RN (RL (6,2)) (RL (7,15)))) (RN (RN (RL (10,3)) (RL (5,9))) (RL (6,3))))) (RN (RN (RN (RN (RL (8,9)) (RL (10,14))) (RN (RL (7,14)) (RL (13,9)))) (RN (RN (RL (11,9)) (RL (7,3))) (RL (13,15)))) (RN (RN (RN (RL (8,12)) (RL (13,12))) (RN (RL (11,3)) (RL (5,3)))) (RN (RN (RL (10,9)) (RL (5,15))) (RL (8,4)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w78,w0,w13],[8,7,1,3,35]),([w44,w0,w13],[15,4,30]),([w12,w44,w0],[1,8,5])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w1,w81,w0,w3],[8,9,10,1,13,31,30]),([w9,w17,w0,w3],[2,3,1,7,10,33,31]),([w59,w17,w0,w3],[7,4,2,1,8,13,10,30,36]),([w17,w11,w0,w3],[13,2,1,7,4,10,29,30]),([w9,w0,w13],[8,4,3,1,15,23,35,29,36,0]),([w42,w11,w0,w3],[8,2,1,28,4,29]),([w38,w9,w0,w3],[8,1,7,10,5,33]),([w9,w12,w30,w0],[1,8,10,33,5]),([w9,w0,w3,w13],[8,4,15,1,7,30,36]),([w65,w1,w0,w13],[4,15,6,1,12,30,36,0])]
noncomputable def s5_G3x1:=[([w68,w1,w0,w13],[4,15,1,3,8,2,9,7,35,31]),([w17,w2,w0,w13],[1,4,11,8,2,7,12,35,29]),([w58,w2,w1,w3],[3,11,1,6,2,32,31,29]),([w9,w0,w48,w3],[2,5,10,3,1,4,7,31,29]),([w60,w17,w0,w3],[15,7,4,2,1,3,31,35]),([w9,w43,w0,w3],[8,1,3,5,10,7,29]),([w9,w45,w0,w3],[13,10,8,7,1,4]),([w9,w12,w0,w13],[8,1,7,10,4,3,0]),([w1,w77,w0,w3],[5,21,3,10,7,40,31,30])]
noncomputable def s5_D3:=(BN (BL s5_G3x0) (BL s5_G3x1))
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LL s5_B s5_W s5_I2 s5_C3x1))
noncomputable def s5_G4x0:=[([w12,w29,w2,w0,w3],[1,2,3,18,6,12,24,11,32,29]),([w1,w11,w0,w3,w23],[8,2,1,13,10,3,16,4,5,7,33,31,0]),([w9,w1,w0,w3,w23],[2,3,1,4,10,8,21,16,5,7,33,30,0]),([w54,w2,w1,w0,w3],[3,6,4,2,1,5,32,9]),([w17,w2,w1,w0,w3],[2,11,12,33,1,30,31,32,0]),([w2,w1,w0,w13],[1,6,23,11,33,2,35,31,14,32,30,0]),([w2,w73,w1,w0,w3],[1,3,6,2,9,5,4,17,29,32]),([w9,w12,w0,w3],[8,1,7,15,3,10,38,21,29,0]),([w2,w1,w42,w0,w3],[1,11,12,9,4,2,3,6,0]),([w38,w2,w1,w0,w3],[1,2,6,4,11,3,5,9,12,33,0])]
noncomputable def s5_G4x1:=[([w17,w2,w0,w3],[1,11,12,6,4,2,19,22,30,29,32,33,0]),([w2,w1,w0,w3,w13],[1,4,11,6,2,24,9,33,30,31,32,0]),([w12,w2,w1,w30,w0],[2,1,6,11,33,3,5,25,32,0]),([w14,w1,w11,w0,w3],[8,2,1,13,9,5,10,3,7,4,17,29,0]),([w14,w9,w1,w0,w3],[1,2,3,4,7,5,10,8,21,9,17,29,0]),([w14,w2,w1,w0,w3],[3,6,2,1,5,32,9])]
noncomputable def s5_G4x2:=[([w1,w11,w21,w0,w3],[13,1,8,20,9,2,3,7,4,10,16,5]),([w9,w1,w21,w0,w3],[20,3,1,5,15,7,8,9,4,10,16,29,0]),([w61,w2,w1,w0,w3],[1,3,6,2,5,14,4,16,9,30,31,34]),([w2,w1,w21,w0,w3],[1,3,14,2,5,6,4,9,32,31,30]),([w29,w11,w0,w3],[1,2,5,4,8,7,13,10,37,29]),([w2,w1,w43,w0,w3],[1,5,12,2,6,32,34,0]),([w12,w2,w1,w0,w13],[2,12,1,6,11,14,4,7,25,34,32,0]),([w28,w1,w11,w0,w3],[8,1,2,13,10,4,7,3,5,17,34]),([w28,w9,w1,w0,w3],[2,1,3,5,10,4,7,8,15,17,34,0]),([w2,w1,w30,w0,w3],[1,3,6,2,5,18,9])]
noncomputable def s5_G4x3:=[([w2,w1,w0,w48,w3],[1,5,9,11,12,13,3,16,31,30,0]),([w9,w0,w3,w22],[8,1,4,5,7,3,10,39,29,0]),([w2,w1,w30,w0],[1,3,6,11,2,34,5,18,30,31,32]),([w14,w2,w1,w21,w3],[2,3,14,1,20,32]),([w2,w1,w45,w0,w3],[1,14,9,6,2,5,12,4,16,31,30,29,32,0]),([w2,w1,w0,w87,w3],[1,3,5,14,2,11,4,32,9,31,30]),([w2,w1,w21,w3,w23],[1,3,14,20,5,11,9,32,0]),([w29,w2,w0,w3,w22],[1,2,5,4,29]),([w14,w28,w2,w1,w3],[2,3,6,1,9,32,0])]
noncomputable def s5_D4:=(BN (BN (BL s5_G4x0) (BL s5_G4x1)) (BN (BL s5_G4x2) (BL s5_G4x3)))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LL s5_B s5_W s5_I3 s5_C4x1)) (LN (LL s5_B s5_W s5_I3 s5_C4x2) (LL s5_B s5_W s5_I3 s5_C4x3)))
noncomputable def s5_G5x0:=[([w1,w11,w0,w3],[5,7,4,29,2,1,31,8,13,10,30,0]),([w9,w1,w0,w3],[5,7,15,29,30,1,2,4,3,10,31,0]),([w2,w1,w21,w0,w3],[1,3,6,20,11,9,5,12,14,2,32,4,16,30,31,29,0]),([w2,w1,w0,w3,w23],[1,3,6,2,32,4,19,27,26,18,33,16,5,9,30,31,29,0]),([w2,w1,w0,w31,w3],[2,9,1,12,14,11,3,32,29,22,6,18,30,31,0]),([w2,w1,w0,w3,w22],[2,5,1,11,6,12,19,29,4,39,14,3,31,32,0]),([w29,w2,w1,w0,w3],[1,5,2,4,3,19,29,12,6,37,11,30,32,0]),([w12,w2,w1,w0,w3],[2,9,1,6,22,12,18,29,32,38,31,0]),([w14,w2,w1,w0,w3],[2,6,3,1,4,9,12,26,18,32,5,17,30,31,29,0]),([w28,w2,w1,w0,w3],[6,3,1,2,11,19,32,5,27,4,9,34,17,30,31,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w2,w1,w0,w3],[1,3,6,5,12,2,4,19,29,11,30,31,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0xacacacacacacacacacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w2,w1,w0],[2,4,5,1,3,6])]
noncomputable def s6_D2:=(BL s6_G2x0)
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0xead8ead8ead8ead8ead8ead8ead8ead8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,2,0])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,2)]))))
def s7_t : Tabs := (5,15,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (14,12)) (RL (4,12))) (RN (RL (9,1)) (RL (7,5)))) (RN (RN (RL (4,5)) (RL (13,5))) (RN (RL (14,10)) (RL (7,2))))) (RN (RN (RN (RL (3,1)) (RL (9,12))) (RN (RL (9,8)) (RL (4,1)))) (RN (RN (RL (3,2)) (RL (6,2))) (RL (4,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w2,w1,w82,w3],[1,2,4,5,9,3,16]),([w19,w1,w6,w3],[1,2,6,4,3,10,17]),([w2,w1,w83,w3],[3,2,11,6,1,12,7,17]),([w2,w1,w86,w6],[2,1,3,10,4,8,12,7]),([w33,w2,w0,w3],[3,1,2,5,9,4]),([w62,w2,w0,w3],[2,1,4,8,5,10,6,11]),([w33,w2,w6,w3],[5,1,2,3,4,10,12,7,17]),([w39,w2,w1,w0],[3,2,1,6,11,16]),([w39,w2,w1,w6],[1,2,10,3,8,6,7,20])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w2,w1,w6,w3],[1,9,2,12,3,5,7,19,10,4,18,0]),([w2,w1,w0,w3,w23],[3,2,1,4,11,6,7,5,16]),([w19,w2,w1,w0,w3],[1,2,9,5,3,8,4,15,0]),([w53,w2,w1,w0,w3],[2,1,8,6,9,5,10,7,16,0]),([w19,w2,w1,w3],[2,1,5,9,12,6,4,7,19,18,0]),([w41,w2,w1,w0,w3],[13,5,1,11,8,4,3,14,6,2,18]),([w8,w2,w1,w0,w3],[2,1,5,9,4,8,3,15,19]),([w2,w1,w0,w3,w88],[1,8,2,7,6,10,16,9,17,0]),([w14,w2,w1,w0,w3],[4,13,3,1,5,2,11,6,7,16]),([w2,w1,w0,w6,w3],[2,5,1,9,3,14,4,8,17,16,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w2,w1,w0,w3],[3,1,2,8,9,17,5,6,7,16,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w74,w0],[1,3]),([w1,w84],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w8,w1,w0],[2,3,1,5,0]),([w1,w0,w6],[2,3,4]),([w1,w11,w0],[4,5,2]),([w9,w1,w0],[4,5,3,1,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w2,w1,w0],[1,2,6,4,7,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0xab80ab80ab80ab80ab80ab80ab80ab8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=0) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (0,[(1,0,2)]))))
def s9_t : Tabs := (4,12,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (9,8)) (RL (4,12))) (RL (4,0))) (RN (RN (RL (4,6)) (RL (3,2))) (RL (9,1)))) (RN (RN (RN (RL (7,6)) (RL (11,13))) (RL (7,13))) (RN (RN (RL (3,1)) (RL (5,12))) (RL (9,13))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w14,w2,w0,w22],[1,3,4,2,13]),([w69,w0,w3,w22],[5,10,1,2,12,14])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w2,w1,w0,w3,w23],[3,1,2,4,11,9,6,8,7,13]),([w2,w0,w3,w22],[1,5,10,2,4,3,6,16,15,13,0]),([w14,w2,w1,w0,w3],[1,2,3,4,7,9,8,13,0])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w2,w1,w0,w3],[1,2,3,5,7,15,8,9,14,4,6,13,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0xa9a8a9a8a9a8a9a8a9a8a9a8a9a8a9a8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s3_B s3_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w2,w1,w0,w3],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def stop_T : Nat := 0x3a3afac43a3afac43a3afac43a3afac4
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,1,17)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,2,4,1]),(0xffff0000ffff0000ffff0000ffff,6,[3,2,1,0]),(0x55555555555555555555555555555555,6,[2,3,1,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[3,1,4]),(0xf0f00000f0f00000f0f00000f0f,4,[0,3,1]),(0x88888888888888888888888888888888,4,[3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,4,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[3,4,1,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0xff000000ff000000ff000000ff0000,3,[0,2,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=5) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,mkSlice (w:=3) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s10_B s10_L rfl,mkSlice (w:=1) stop_B s11_B s11_L rfl,mkSlice (w:=10) stop_B s4_B s4_L rfl,mkSlice (w:=16) stop_B s4_B s4_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (2,[(1,2,3)]))) (RL (0,[(2,0,1),(1,2,3)]))) (RN (RL (7,[])) (RL (0,[(1,0,3)])))) (RN (RN (RL (5,[(1,0,2)])) (RL (0,[(3,1,2),(3,4,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(1,1,3)]))))) (RN (RN (RN (RL (8,[])) (RL (2,[(1,1,3),(0,0,4)]))) (RN (RL (1,[(1,2,3)])) (RL (0,[(1,0,1),(1,2,3)])))) (RN (RN (RL (0,[(1,0,1),(0,1,3)])) (RL (2,[(2,0,3)]))) (RN (RL (1,[(3,1,3),(2,0,1),(1,0,2)])) (RL (0,[(1,0,2)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (2,[(2,0,3),(1,1,3)]))) (RN (RL (0,[(2,2,3)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (2,[(1,1,3)])) (RL (0,[(2,1,2),(3,4,3)]))) (RN (RL (2,[(1,1,3),(2,2,3)])) (RL (2,[(0,0,2),(1,4,1)]))))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,3)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(1,0,1),(1,2,4)])))) (RN (RN (RL (4,[(3,1,2)])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(2,1,2)])) (RL (1,[(3,1,3),(1,0,2),(3,4,5),(2,0,1)]))))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,1),(3,2,3)]))) (RN (RL (0,[(1,0,1)])) (RL (1,[(3,0,2)])))) (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RN (RL (4,[(1,1,2)])) (RL (3,[(1,0,1)]))))) (RN (RN (RN (RL (3,[(1,0,2)])) (RL (1,[(2,2,3)]))) (RN (RL (1,[(2,0,1),(1,0,2)])) (RL (0,[(2,1,3)])))) (RN (RN (RL (0,[(2,0,1),(3,1,2)])) (RL (0,[(2,0,2)]))) (RN (RL (1,[(3,1,3),(1,0,2)])) (RL (0,[(3,0,1)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,1),(3,2,4)]))) (RN (RL (0,[(1,0,1),(3,1,3)])) (RL (0,[(1,0,1),(3,2,3)])))) (RN (RN (RL (6,[])) (RL (0,[(1,0,3),(2,4,2)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RL (2,[])) (RL (6,[(1,1,2),(1,3,4)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (0,[(2,0,1)])) (RL (1,[(0,0,2)]))) (RN (RL (2,[(2,2,3)])) (RL (1,[(3,1,3),(1,0,2),(3,4,5)]))))))))
def stop_t : Tabs := (65,39,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (2,3)) (RL (13,3))) (RL (14,10))) (RN (RL (15,23)) (RL (2,1)))) (RN (RN (RN (RL (9,1)) (RL (29,30))) (RL (9,3))) (RN (RL (7,5)) (RL (6,0))))) (RN (RN (RN (RN (RL (12,8)) (RL (29,31))) (RL (20,4))) (RN (RL (20,16)) (RL (2,22)))) (RN (RN (RN (RL (2,0)) (RL (17,3))) (RL (14,30))) (RN (RL (2,18)) (RL (11,10)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (15,31))) (RL (28,30))) (RN (RL (17,16)) (RL (27,31)))) (RN (RN (RN (RL (21,23)) (RL (9,0))) (RL (11,1))) (RN (RL (12,4)) (RL (2,4))))) (RN (RN (RN (RN (RL (7,3)) (RL (29,23))) (RL (14,22))) (RN (RL (17,1)) (RL (6,4)))) (RN (RN (RL (2,10)) (RL (27,30))) (RN (RL (27,23)) (RL (12,5))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w10,w1,w47,w4],[3,6,10,11,102,41,44]),([w7,w8,w10,w15],[2,8,3,25,7,44,68,41])]
noncomputable def stop_D3:=(BL stop_G3x0)
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w7,w10,w15,w2,w0],[2,8,4,7,6,13,42,40,61,41,44,0]),([w57,w2,w1,w0,w5],[20,2,4,6,8,1,17,79,9,21]),([w7,w8,w10,w1,w5],[2,1,3,17,14,9,6,40,53,0]),([w7,w8,w15,w0,w5],[2,1,3,7,9,4,6,5,8,69,40,0]),([w7,w18,w0,w6,w5],[7,6,5,13,2,14,40,21,3,1,44,41]),([w7,w2,w26,w0,w5],[2,3,4,1,5,42,22,40,44]),([w52,w2,w26,w0,w5],[2,3,4,1,5,54,44,42]),([w1,w0,w47,w4,w5],[3,6,2,5,11,10,17,4,12,103,44,41,47,0]),([w25,w1,w0,w35,w5],[7,1,4,9,6,16,13,56])]
noncomputable def stop_G4x1:=[([w8,w10,w15,w1,w4],[1,10,3,9,7,41,11,6,40,53,0]),([w8,w10,w1,w4,w27],[1,10,3,6,11,5,7,19,68,41,43,0]),([w10,w2,w34,w1,w5],[1,2,16,3,4,13,42,51]),([w7,w8,w18,w0,w5],[7,2,3,6,5,1,13,21,4,14,40,44,41]),([w63,w2,w1,w0,w5],[1,8,16,2,3,14,7,42]),([w2,w26,w0,w4,w27],[2,4,11,21,10,14,5,1,12,42,40])]
noncomputable def stop_D4:=(BN (BL stop_G4x0) (BL stop_G4x1))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1))
noncomputable def stop_G5x0:=[([w2,w72,w1,w0,w4,w5],[2,4,11,7,6,1,10,15,49,46,56]),([w7,w1,w0,w6,w5],[48,4,16,2,1,5,40,6,3,52,0]),([w8,w18,w1,w0,w4,w5],[2,17,9,11,1,7,5,4,10,6,21,14,12,44,40,55,41,0]),([w37,w2,w1,w0,w5],[44,2,4,11,5,8,20,18,1,13,9,40]),([w56,w2,w1,w4,w5],[45,42,4,1,13,3,2,44,15]),([w7,w10,w2,w1,w0,w5],[1,2,9,6,4,14,40,42,53,44,0]),([w24,w2,w18,w1,w0,w5],[2,9,16,11,31,5,14,13,42,20,3,8,67]),([w2,w1,w0,w85,w4,w5],[2,4,11,7,6,1,10,15,40,46,43]),([w2,w1,w0,w35,w4,w5],[7,6,1,4,16,9,76,45,15,46])]
noncomputable def stop_G5x1:=[([w51,w1,w0,w6,w4,w5],[7,6,4,16,2,13,10,1,3,8,38,15,94]),([w7,w16,w2,w1,w0,w5],[2,5,1,8,3,9,40,48,14]),([w16,w1,w6,w4,w5],[45,2,6,13,1,16,4,48,10,12,40,59]),([w32,w8,w1,w0,w4,w5],[1,10,3,6,5,11,54,7,4,22,14,12,72,45]),([w2,w34,w1,w0,w5],[2,16,8,1,3,14,20,28,40,9,13,5,42,67,58,0]),([w7,w2,w18,w0,w5],[44,13,4,1,7,3,18,14,2,5,6,42,40,41,0]),([w1,w0,w35,w6,w4,w5],[7,6,16,4,9,1,45,8,15,76,44,52,0])]
noncomputable def stop_G5x2:=[([w7,w2,w1,w0,w46,w5],[1,5,8,2,4,6,40,17,42]),([w2,w26,w0,w4,w5],[54,45,10,1,3,9,4,42,11,12,80,0]),([w2,w26,w1,w0,w4,w5],[2,4,11,1,5,10,54,7,42,22,12,44,0]),([w8,w1,w0,w4,w5,w27],[2,3,6,1,10,11,8,4,17,21,7,15,45,69,73,40,0]),([w36,w2,w1,w0,w5],[45,10,6,13,3,4,1,14,9,49,41,46]),([w67,w1,w0,w4,w5],[45,18,13,4,2,3,44,42,12,47]),([w2,w75,w0,w4,w5],[65,45,10,44,17,16,25,1,39,42])]
noncomputable def stop_G5x3:=[([w24,w15,w2,w1,w0,w5],[1,9,11,2,16,8,13,42,20,3,5,27,58,0]),([w10,w15,w2,w1,w0,w4],[1,9,10,4,8,7,40,22,13,27,43,42,58,53,0]),([w7,w15,w2,w0,w5],[48,3,4,2,1,13,42,7,6,5,8,62,40,0]),([w25,w1,w0,w6,w5],[48,7,4,16,13,8,40,6,11,10,52,0]),([w18,w1,w0,w6,w4,w5],[16,2,4,9,7,1,6,13,21,5,3,10,12,44,40,52,41,0]),([w32,w1,w0,w6,w4,w5],[4,1,10,16,6,7,54,5,22,3,12,92]),([w8,w15,w1,w0,w4,w5],[2,3,1,9,17,7,8,4,10,6,5,22,11,15,40,55,0]),([w2,w1,w0,w49,w5],[42,13,2,3,8,16,5,18,40,1,20,9,43])]
noncomputable def stop_G5x4:=[([w25,w2,w1,w0,w5],[48,11,4,7,8,13,40,6,74,46]),([w24,w10,w2,w1,w5],[45,42,1,13,2,20,16,11,27,3,14,40,0]),([w55,w2,w1,w4,w5],[45,42,7,3,2,44,1,14,12,40]),([w7,w8,w1,w0,w5],[5,2,1,17,9,6,3,14,40,41,66,4,55,0]),([w10,w2,w1,w0,w4,w27],[1,4,6,8,42,2,14,5,33,7,19,61,43,40,0]),([w8,w10,w1,w4,w5],[45,1,10,6,7,3,17,11,9,14,40,19,53,0])]
noncomputable def stop_D5:=(BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BL stop_G5x4))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4))))
noncomputable def stop_G6x0:=[([w7,w2,w1,w0,w5],[2,3,4,5,1,48,6,20,40,14,42,66,46,41,44,0]),([w70,w1,w0,w3,w4],[41,40,18,15,34,2,7,43,46,47]),([w7,w16,w2,w1,w0,w3,w4],[2,5,1,3,8,19,40,41,14,12,43,42,0]),([w2,w34,w1,w0,w3,w4],[40,2,1,26,8,5,12,3,15,28,82,13,47,56,0]),([w8,w1,w0,w4,w5],[40,6,10,1,50,17,7,11,5,4,9,12,41,43,55,0]),([w71,w1,w0,w3,w4],[41,40,35,15,7,2,43,9,46,47,44]),([w2,w1,w0,w4,w5,w94],[45,7,42,1,44,3,16,4,19,40,70])]
noncomputable def stop_G6x1:=[([w2,w1,w0,w31,w4,w5],[45,44,2,5,40,18,4,13,17,10,1,3,16,12,0]),([w37,w2,w1,w0,w3,w4],[40,41,11,10,5,8,1,4,12,44,13,18,46,43,0]),([w8,w1,w0,w3,w4,w50],[40,41,14,2,23,6,10,15,104,3,72,12]),([w2,w1,w0,w89,w4],[40,36,7,16,2,1,12,11,9,44,15,97,98,46,43]),([w7,w1,w0,w6,w3,w4],[40,41,10,4,24,5,8,1,91,6,3,0]),([w1,w80,w0,w3,w4],[41,40,37,15,7,23,2,43,46,47]),([w2,w1,w0,w4,w5,w27],[48,3,42,1,2,4,18,65,62,21,7,15,63,50,40,45,0]),([w24,w2,w1,w0,w5],[40,13,2,1,9,16,5,8,11,74,42,20,45,46,49,43,0]),([w15,w2,w1,w0,w4,w5],[48,3,2,7,1,4,11,90,8,44,5,13,10,22,9,15,45,42,40,46,0])]
noncomputable def stop_G6x2:=[([w2,w1,w0,w4,w5,w93],[45,7,42,4,2,44,3,32,1,12,85,40,0]),([w7,w2,w1,w0,w46,w3,w4],[1,5,8,4,2,12,6,40,17,42,23,0]),([w2,w1,w0,w3,w4,w90],[41,3,8,11,13,18,15,2,23,10,5,43,77,46,44]),([w1,w0,w6,w4,w5],[40,6,10,7,1,4,48,16,5,8,3,12,50,52,0]),([w2,w1,w0,w6,w4,w5],[45,7,8,6,40,48,50,4,16,12,44,52,0]),([w10,w2,w1,w0,w4,w5],[45,7,1,6,10,4,40,14,44,19,46,53,0]),([w2,w1,w0,w3,w4,w49],[42,43,8,2,3,13,5,1,15,40,24,0]),([w36,w2,w1,w0,w3,w4],[41,3,14,10,6,4,5,60,43,83,1,11,0]),([w2,w1,w11,w0,w4,w5],[48,3,14,45,60,44,25,2,4,6,11,12,50,0]),([w40,w2,w1,w0,w4,w5],[48,3,20,8,6,45,13,50,17,11,77,4,12,44,78,0])]
noncomputable def stop_G6x3:=[([w25,w1,w0,w6,w3,w4],[43,7,8,15,5,40,13,75,41,6,11,0]),([w20,w1,w6,w3,w4],[41,40,12,2,24,4,7,52,17,25,5,15,9,43]),([w16,w1,w6,w3,w4],[43,8,15,41,59,2,18,1,13,24,4,10,9,51,0]),([w66,w2,w1,w0,w4,w5],[45,7,18,3,4,50,48,11,12,86,42]),([w25,w2,w1,w0,w3,w4],[40,18,41,11,13,8,5,4,75,10,43,0]),([w16,w2,w1,w0,w4,w5],[45,2,8,40,1,6,13,3,5,44,10,11,12,59,0]),([w32,w2,w1,w0,w4,w5],[42,1,4,3,18,20,14,2,6,5,44,7,9,22,12,45,64,54,89,50,0]),([w2,w18,w1,w0,w4,w5],[44,2,3,20,7,4,14,87,5,13,9,21,11,12,45,50,42,40,46,41,0]),([w7,w8,w1,w0,w3,w4],[40,2,1,5,8,17,6,12,71,3,73,41,19,0])]
noncomputable def stop_D6:=(BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3)))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)))
noncomputable def stop_G7x0:=[([w1,w0,w6,w3,w4],[7,18,5,12,57,2,24,15,43,4,40,1,8,10,41,47,9,0]),([w2,w1,w0,w6,w3,w4],[43,7,8,15,41,57,18,47,4,26,9,51,49,0]),([w24,w2,w1,w0,w3,w4],[51,13,14,49,70,2,26,12,15,7,11,1,8,43,84,47,41,0]),([w16,w2,w1,w0,w3,w4],[43,8,15,1,95,10,3,12,40,5,6,41,29,11,9,0]),([w7,w2,w1,w0,w3,w4],[1,3,5,63,49,4,2,41,6,8,19,12,71,40,14,43,42,0]),([w19,w2,w1,w0,w3,w4],[41,40,18,14,19,101,9,51,47,56,57]),([w2,w1,w11,w0,w3,w4],[41,3,14,19,43,88,11,47,13,2,6,9,60,0]),([w40,w2,w1,w0,w3,w4],[41,17,8,15,43,78,13,6,11,47,1,5,9,49,0]),([w2,w20,w1,w0,w3,w4],[40,99,23,12,2,3,1,41,7,8,5,43,30,47,0]),([w2,w1,w0,w3,w4,w91],[41,3,8,43,7,100,18,49,12,9,47])]
noncomputable def stop_G7x1:=[([w2,w1,w0,w31,w3,w4],[43,15,5,2,41,1,96,12,17,10,30,13,18,3,26,9,51,49,0]),([w8,w1,w0,w3,w4],[12,7,5,55,19,6,47,3,1,10,40,17,8,15,11,4,43,9,57,0]),([w2,w1,w0,w3,w4,w50],[41,3,14,2,64,49,1,23,15,6,40,12,43,0]),([w2,w1,w0,w3,w4,w92],[40,43,18,10,81,11,8,23,1,24,19,5,49,51]),([w2,w1,w0,w4,w5],[2,7,6,4,11,49,5,1,9,50,40,10,41,43,46,0]),([w12,w2,w1,w0,w3,w4],[40,41,14,19,93,25,17,3,7,2,29,9,47,51,43,0])]
noncomputable def stop_D7:=(BN (BL stop_G7x0) (BL stop_G7x1))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1))
noncomputable def stop_G8x0:=[([w2,w1,w0,w3,w4],[2,46,3,7,6,12,5,19,4,8,47,1,10,15,11,49,14,9,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (976943812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 77401463122462338822845893490882837188
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨18, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨18, by omega⟩ ⟨19, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨19, by omega⟩ ⟨23, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨18, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨19, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨23, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof1


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := (1138296458060820528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def swap : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]
def tableWitness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (t : ℕ) (h : HasCircuitSize 6 target t) : 13 ≤ t := by
  have permuted := Transfer.relabel_size swap target t h
  obtain ⟨b, s', save, step⟩ := Transfer.gate_elim_two 5
    (fun x : Fin 6 → Bool => target (x ∘ swap)) t
    (by refine ⟨![true, false, false, false, true, false], ?_⟩; decide +kernel)
    (by
      intro b
      cases b
      · refine ⟨![false, false, false, false, false], ![false, true, false, false, false], ?_⟩; decide +kernel
      · refine ⟨![false, false, false, false, false], ![false, true, false, false, false], ?_⟩; decide +kernel)
    permuted
  cases b
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y false) ∘ swap)) = Cof0.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof0.lower s' step
    omega
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y true) ∘ swap)) = Cof1.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof1.lower s' step
    omega

end Main

end PEqualNP.Outside.V_meta_127323__k13

theorem PEqualNP.Outside.V_meta_127323__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138296458060820528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138296458060820528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127323__k13.Main.upper, PEqualNP.Outside.V_meta_127323__k13.Main.lower⟩
