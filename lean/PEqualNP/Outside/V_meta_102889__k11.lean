import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102889__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xe0c00000e0c00000c0000000c0000000e0c00000e0c00000c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffa0000000aa00000000000000ffffffffa0000000aa00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffe0c00000ea000000c0000000ffffffffe0c00000ea000000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (22, 30), (22, 86), (23, 31), (23, 87), (26, 30), (27, 31), (28, 30), (29, 31), (29, 93), (70, 86), (71, 87), (77, 93), (78, 94), (79, 95), (82, 86), (83, 87), (84, 86), (85, 87), (85, 93), (89, 93), (90, 94), (91, 95), (92, 93), (92, 94)]
def r1sG : List Nat := [14, 15, 22, 22, 23, 23, 26, 27, 28, 29, 29, 70, 71, 77, 78, 79, 82, 83, 84, 85, 85, 89, 90, 91, 92, 92]
def r2sG : List Nat := [30, 31, 30, 86, 31, 87, 30, 31, 30, 31, 93, 86, 87, 93, 94, 95, 86, 87, 86, 87, 93, 93, 94, 95, 93, 94]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [31986053633566, 93557765250646]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff07fcc73fcffe0e7c3c701cf0c3d8ff2eadacbfff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffffffffff0e7d7ffffffecfdbff6eadacbfffc28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 57), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 57), (41, 105), (44, 108), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 116), (53, 61), (53, 117), (56, 57), (56, 120), (60, 61), (60, 124), (64, 96), (65, 97), (68, 100), (69, 101), (72, 104), (73, 105), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 116), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124)]
def r1sG : List Nat := [25, 29, 29, 32, 33, 36, 37, 40, 41, 41, 44, 45, 45, 48, 49, 49, 52, 53, 53, 56, 56, 60, 60, 64, 65, 68, 69, 72, 73, 76, 77, 77, 80, 81, 84, 85, 85, 88, 89, 89, 92, 92]
def r2sG : List Nat := [57, 61, 93, 96, 97, 100, 101, 104, 57, 105, 108, 61, 109, 112, 57, 113, 116, 61, 117, 57, 120, 61, 124, 96, 97, 100, 101, 104, 105, 108, 93, 109, 112, 113, 116, 93, 117, 120, 93, 121, 93, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [84856161515872]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5251b091
  | 4, 0 => 0xc4ec5e3c50030ede
  | 5, 0 => 0x67c369aa51458ca5
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030cc000000cc000000cc000000cc0000022222222222222222222222222222222cccccccc00000000cccccccc000000022000000220000002200000022000000cccccccccccccccc00000000000000030303030303030300000000000000000
  | 0, 1 => 0x888800008888000088880000888800033330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x36214354105
  | 5, 0, 0 => 0x3769153874106
  | 6, 0, 0 => 0x3876416
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e1e07e1f1ce6671c66f8001e0001cdad506db5700001ffffe0c000000007ffffe0000031ce6000000
  | 0, 1 => 0x368001b001fff007fe007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3e1e97e1f5ce6671c66fa101e9241ddad52edb57adeffffffedc8402a4907fffff56dbf35ce6451464
  | 0, 1 => 0x76900bb241fff407fe907
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (22, 30), (22, 86), (23, 31), (23, 87), (25, 57), (26, 30), (27, 31), (27, 59), (28, 30), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 120), (58, 59), (58, 62), (58, 122), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [14, 15, 22, 22, 23, 23, 25, 26, 27, 27, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 58, 58, 58, 60, 60, 60, 64, 65, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 85, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92]
def r2sG : List Nat := [30, 31, 30, 86, 31, 87, 57, 30, 31, 59, 30, 31, 61, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 57, 120, 59, 62, 122, 61, 62, 124, 96, 97, 98, 99, 100, 101, 86, 102, 87, 103, 104, 105, 106, 107, 108, 93, 109, 94, 110, 95, 111, 112, 113, 86, 114, 87, 115, 86, 116, 87, 93, 117, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124]
def mpG : Nat := 0x3ffffffffffffffffffffffff
def pool6G : List Nat := [93695204204118, 101546888601181, 84856161515872, 101392725136926, 100258748981305, 100292756398166, 86020097653088, 93583970803293, 31986053633566, 93695720185942, 66204058081054, 32225930141789, 29890008474169, 32123391923742, 32089233511966, 87098432315478, 93799323606614, 100293112845854, 93798283419222, 85959968110944, 85994327849312]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 58
  | 6 => 1341
  | 7 => 3188
  | 8 => 1408
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x16394ec6
  | 5, 0 => 0xffcb96faf7b844e1f72ad875f0043b3ded6c2806e921ceade4ff546bdacd53e2d6f8b9e3d150d4a9cd8617fbc87ee765c6b02e2dbbdda558aa8398f3a96d0a41a8b2fe96a7cb3a0ca21a8d72a0a2c4f791cf7c69874cc6cf82cf113a811acc677ef0cf347eeb33a87e57b9e67dde3a65762df10f6a593d88663f2dd06243b1f7616beffe5f4a896e5ecfc1565e440d945c6d9a23562f02d1555873a25432e1064850746e431663163e2a8ed9370a46b536bd97c1364a982e2ad48c6c2a4924a22293695121aebfab2092afb91ff1f2c51dc7cb8415a72579136fc2aa096b8ff505ac808e008b79e9
  | 6, 0 => 0xcf95e9b0ce315090cdef9430ccecf4a0c7c13100c524d760c21404b0c148faa0c04c1040b90f5ce0b6b0d780afd6ddb0a83c1c509e56bda0933181508b021d008842f72086ee1310827447f080017c807ea117407c2951b079a016a06f496e506e6961006dcce9a06d7368306b1292206b0d18606aa4a3a0660ad8906589d0805a411680586da780568e1cb0549c06c05381f41052f299d05195b2004d8ee7004d3840004ca420604becb9e049f78e30473cc2e044494c204164b0103fd37ef03eb20ac03da3af103d5ce3303aa6b8f03749f02036464c602eacc6202acaa8b02869e5902132b2d01c00d5f01b1e65200ab9fdb0025a6db0018892700105a0d
  | 6, 1 => 0x195996b6194644c418f4660d18b5fc0718a2966f189635dd17f6bf5a17f66e3217f2eab217efe54517ec337017d72e3717c98e4917be144d17a1f09717824a0e16dba22216ad6b18169027c3167aa2ce15ed4b2715a2072c154043be14e9cd8c14a3a3311476ceed13d5a2bc13d2d9e813a4e03213a0ea8f13756ccb136fa9611346b5fc133958aa12e08d1f1289535a1287e4d712855b04127b53d9125b4dc711f49c3411ec0b8811d125b711578d5310f787b910b7e1881076ae1b1063ffc6103b75410fe0dff40fa9bf150f92200b0f9181cd0f1860cc0f08c3a10ef893db0e975bf80e4190c10dffe04f0ddb00dc0d2cad390d1abe440d0cc1e90cfe3da5
  | 6, 2 => 0x2964e0a229021a74287c92862868bc6c2861a9102849b74c2841108f280315b1277a4f47277a34ae275e69d9273c54d626ac2c2a26888a57265faba325f06eca25c3925825bcc28e2559e9102436129a23ef9b3e23b2a37323ad04af23013fdf22c79ef8229188e1227f568c22734182221807d921fe232b21dc6a522182f9b22180cd6b20f0b52420e8a73a20e0b26120a51c4e207dcc2e20711868206f9798204b9eb51fc9ca571fa1b8a71f94a1201f45397f1f05c2681f0378b11eada4721e9dd8941e69c2a71dfe42be1de152401dc119841cf448401cba4d9b1ca2ea1b1c7f7e491c75653e1c13fd031b8895391a3c22a319db8ea319aea288197b351a
  | 6, 3 => 0x3514dddf347b67a433e5e0d133c587e4339a394033711f33328f698332836c81324c1d97323b0058322fb6c4322f8f66321f64643204159c31db5df631d7ff4d31b116393194afc031796a63316da876314d61d030f0c62130d6b87e2fcbabee2f8e83012f89c1482f11dd3f2f040f052eee88e32eb2eb632e881bbc2e69cbf72e32cac32df886382df77ecc2df728ae2df3c5f82dec34132db1fa702da74bb62d6f445b2c970c382c91e9d52c4775e92c2e1dd52c2dda752c23fde72c0753bf2bd70ed52b8fbd3a2b6109312b25f3822afe22fe2af4b2242a7177792a3f65d92a0271b729c81c5529bf8d3729a09bea299b9be9298ffe9a298f323a2983cf81
  | 6, 4 => 0x3e7c43e13e606d383e2835023dfb43f23de594733dde24393dd8cb843dbe5cb23db8981a3daf0b163d70cff63d6d9c853d5b49d43d3eb9ae3d3e488a3d2ad4bf3ca60a5a3c7b55673c7af0b93c4a03b63c140ca73b7b9ec83b690aea3b65de983b605ea73b5d79c23b4a765a3b49bbed3b1a818c3b03cd293aeaa04c3ac814093aa615583aa3ae203a9adec63a833f0939fc888039d1f291399e1cfe396569a039524f8d395118f3391049ab386f32a8380d5cdb37e92c8d37a6a9f93794270f378053da3768ac97371337773701c37136c17b27368cab0d367da9ec366fd6a2361139cf35ea11a835e32a0235db947c35b86ee135aeaaf635a915c7355effc3
  | 6, 5 => 0x49ddac4f49ca3ab349ae2e9e496a10b249481ac249106f1148c727db489638b74865303247f5aff147bf107e47bdd9e447b0c794477d0a9c4776b1534755b68b473e34d147334390471f726c47022a4746fd14e24697e43946194a9e45c8c86245c0843845939d694572519d452e3c184509277444f403db446b5cf4442f1a90441ee50343fb3d2343f6d2a643eeb05a43d1983343bd37a7438d6f38436ce6d04305c29442cc368342befc8f42baafa442a4b2b9429738a54276266142717ccc4268dc25426155664247a0a141f156e84131524e410af242403d35b24024560a400170b13fe62b543fba22c13f91e78d3f9176583f896b333f2e901f3ed88b2f
  | 6, 6 => 0x546cde8454404ed554320ca6540329cf54005e5a531e286452d2be7d52ab6095529e7f4c528463f1527b06c252435b0751df0e0a51d9a7c151a93ed35164a3b9515b57ab51291b5e5127709550de3dbd50cf14dc5083ac375016bfae4fcf62524fcc72884fc08e324fbbff364f7313a14f5865c34f443e3a4f11b9d84eb2152b4ea9bf294e8cb96a4e7cffe54e36fd8f4e283f0a4da828034d94b7174d21f2fd4ce904d24ce7c78c4ccfb5004cc88b5f4c8d0e4b4c861e9f4c68bc324bf38a434be6a6fa4b90a4104b6013fd4b22251e4ae5d5d44abb23554aabf0d14a95909c4a722e714a5a6e0a4a5298974a37dc544a2bf9a24a219f004a1a74104a11cd28
  | 6, 7 => 0x5f93c5ed5f6758825f1e1af65edf06845eb85c765e98b1f95e83809f5e5b84b95e0cd01e5dc37fc75da3b1f75d7662ae5d1ed61c5cf97a5b5cd8c3a45cd60da05cc313585cbe13575ca3be805c2f06a05c13d39c5becfe4e5be83fc35bcd175f5b98ae1f5b4dfb3b5acbfcdb5ab6fbef5ab4177a5a17328f59d7d29c59bfba9c59a66a3f59a3cff5596abf9f594f47005944b454591d6efc591bd1035918b1c2591270ca58caae2a5898ba9358701b495831641557ff88bc57fa000457c8f3bb577445cb571b901d56d1f12356654e8f56500f76561d888555bf56a1558b55a3558790dd5573ea5d5569d5d35521e0c155209c965518f70f54d7bdf4549349bd
  | 6, 8 => 0x6d040aab6cc0946c6c9da3a86c3829646c30d7956c1c41526c027fe56be73f656be3239f6ba6a15b6b99c8c96b5b43a66b5677d26b2fd4496b27e0576aa44e3a6a8841c56a05e9ef697012fd6935a6c26917a08a690c891668ed620068e3c37e68c0ccc0677234e0672b6edb67166e416635b4ac660a5a4465eac06c65c0bd2a6559c1f765566b856501d3a9648e71e5643fd24f63c3cbad63a5f72b638ea1b26370aa36636591d66348bf1e632d5c03630861a462d9f88f62b5c2c7627d50916274efac623d68d561f78d4061e7834061a5ff1f61771cac60e7c7b360e70bb260af4284608beffa608a7e656084e180607b70a6601bba915ff6521a5f98c515
  | 6, 9 => 0x7922e6d878f502b678d09c45789afcba787a733e7807fa4077f062b377a6c0cb76f40fa176db589376a61af376237e6e75c3f43475904616758f651e757ecd2a7573e8b7756cf2637526b2bf74c479c374442a6e7438e4d4742dc26974283ac0740e81d17341870572f633eb72eeee7272e7fcca72e207f472df4b3a72d704447295160a727b8fd27279972771b9c740719ebb4f7155dbb87131eff7711965b571013b7670e1b09d70aa29c670a76c157082ff8f70303fcb6ffd165c6fe3dd9d6f930b7c6f6ce1206f6c7b246f54b3406f1daafc6f0a868d6f04cbd46ee50a506ee35fbe6ec567116e95811f6dff63126d6b677e6d4bc7756d36c0376d31f092
  | 6, 10 => 0x87d42f4c874de1a8873d5d368674bb318647d490859d7e3085987e2f858cb4b38570824984e8e3e684db1dc384cf7e6a84c0674884903f5f842a9ca08420d38f83c89b8a83b2dc10838f074e82f3c59a82945df9820d69f2819f9f0f819f775381773750814c6a8b8127227680f2c8aa80c5e76e80a21bf2800b7c407fecd1967f988baa7f956fc57f54d1e87f3be8867f3bcd787f34ed207f1601b17efe8c727d95e9d57d3228027d1f76f27d156cda7cdd94a77c1d93cf7bba9b5a7b51bce57b44eb377b18275f7ad33f027aa4ea557a8cbf957a8902437a540cff7a2327a67a13624c79d80c0c79c0850c79b37cdc79af6fc6796e947f7957b7b3792f912b
  | 6, 11 => 0x9401c0eb93f5f8a593d41fde92c9b240928d44869283f14e927e76fc9275498f925827c99244d1d9921a2f9b91f822e591a72a0d915047f3911f256890ee38c190de89199098da1c908eb704903027798ff4f07d8faf21218f5741788f36f2828f342f998f10c0868ec3b9858ead082a8e8cc4648df247078dbda5578d39a9fd8cfba9288cf978fa8ce709b18cdb9e198ca733d78c715f948c6249fc8bed44918bbd8c7c8bb8d0258b9614318b72df238b4f5a848adb39318a9f9c2b8a9877b78a3b499b8a2d2f768a16a3bf8a01517e89be7dd6899973838989e851894cc4f5893ffff3890e09fe88d40c7088bd2a128880aca488412aec882dbbd887de4a1d
  | 6, 12 => 0x9ef0ec2f9e9e5f0c9e8d958f9e731fde9e6ab0ee9e6590489e49d7c39e1be2129e0cd85a9ddc98249db8fbdf9d84e3ab9d809c609d7e20d29d6958aa9d6497949d6332709d2c5f5e9c6531169c33501d9c2076fd9bf7d30e9be9def69bcc4e0f9b9f7c389b9cc3f59b7bd4e49b3a3aa49b13f4c89aa0f1cd9a94ac4e9a7fc9249a5a05829a4de64999bc1b7599a7d87c99923d1b99876965992928ae98d61ced9846e5fc984294fa982d86b797ec637e9785756a9729eb0396c0c11196a8090c966320af96156ab595d35e0f95bc03a495bbaa94959aff449581d448955448fb955322f4952e1a639515b30c94efe1829476ea13946049a79419083b940a3f21
  | 6, 13 => 0xaa0984e6aa06ff6ea999baf8a998ecb9a949cbaea91a7aefa8f6d2ada8e739a4a8ddef0ea875acf4a853ad5fa814996da7f8547ea7e38940a79a13fba7553ffaa72079d0a6ff2d2ba6edea1ca6af55eba6686398a65bea15a63d4067a633f4e5a62aff41a62a523ca5bbb6eea59c0e95a58fd4dfa587ef1ea4c4ae94a4bd4fe6a4a64133a4767bf9a4376412a406c572a3f29237a3888c64a38273fda3269299a2e05aa2a2d7d802a2bbe303a296240fa230cd53a1d14095a1c6f180a1c28151a16d0681a155dd3ea15280b4a1373b57a0b1d719a0270da6a013eafe9fce7a799fc4467d9f506ee39f4b4a0a9f3828bd9f2ba79f9f059b0d9f02189c9efb77f5
  | 6, 14 => 0xb6b954c3b67665c8b61414d5b5eb2170b5c54178b55aab0db4c8ab06b4c380fdb4a0b5d6b48879b7b4765bc3b3d276a7b3cededeb38130a8b377297db36cc8c7b322f903b2e9cdd0b2b15729b2645329b25b4aecb2066f8cb1f8874db1c02771b1454f7fb14498f3b12fcaf3b12d9ca6b123c648b0c3a65ab09ee5e1b08f4925b059fd84b054fd83b0521d42b03e0186b033b271aff4697faf92ad63af516600af322db4aed6d680aecf72a0aec4b88eae84c4dfae7f9703ae4480f9ae1693e8adf4fb33adb63f87ad6e2d63ad5dad20ad1d15efad12a522acf99bbfacd771dfac7ace23ac79994bac28bbc9abebf1e8aba0d084aaf7b49faab446dcaaa6256f
  | 6, 15 => 0xc24d646ec2360bc7c23337f4c231865fc1f7b389c1f2ffd6c1dc8805c1c49c4bc18e893ec1817aedc179a1d2c156761ac12bf042c11ed75ac0ebad9cc0aa297bc0577e98c001035dbfd490a2bf469bacbf3a8c08bf2435efbf089801bee430ddbedd27e4bec6be75be9cef71bda6baeebd9cdc55bd8e49debd5faf15bd58f4f8bd3cd306bd3c3391bce85b9fbccca609bc784f37bc49e341bc46b902bc230078bb665cb0bb1f3cb1baec6a1fba680d87b9f81189b9ce5b2bb9b841d6b97344f4b96108cfb91b2828b903051eb8eec056b8c443e1b8b37db8b8a7fa51b8108bd7b7ede1d0b7e914f9b7e4af32b7a18527b795d588b7947a7db744a18eb6f07273
  | 6, 16 => 0xcfd4a4cbcf8cafa2cf10f9f6cf0844ceceaf118bce76796dcda74cf9cd86ed3bcd6441d8ccb4b489cc64c6cacc210704cbf087c8cbdd5488cbbd7f89cac875f1cab14746ca97718dca8af9cdca5f6e02ca549a3bca29011bc99aa4f6c98c6c21c9439cb4c8ee55d6c8de7b12c8d88206c88374e3c86ff709c84ba81cc8382a7ac7e005e5c76fc60fc76f8535c75b8147c755bbecc74e229ec6f5f276c689f5ddc67d4cc8c655beb4c61f989ec61acb92c61a989dc60e4618c5b5704ac57a8dd8c531e83ec50e84a0c4cb98d0c491e83ac46b4bb3c4486132c405e489c3ad0fe4c3aad766c36e5426c34bd081c3285121c3036550c2dbc266c2d66e47c2d1988f
  | 6, 17 => 0xdba9baecdb921502db35c75fdb22cd17db21be2bdafb4095da89f9eeda613f44da5dc0bcda55e741da491593da10618ad99e4a44d9977b05d97950b9d95653bbd9084facd900220cd8f4ec03d8cd7b46d8c9006ad8746a21d864823bd7f92d12d7c5639fd7820510d753b9fed727d71ed705d8edd6dcb7fad6d76a20d6b93d50d6a4eb6bd690940ed6866a37d61d19b2d60c5552d59a1703d5773d48d55538fbd4f3418dd495482fd48c598fd4878c83d4475166d3c8a41fd3498514d33859c1d312ac2dd3075ae2d2fb9decd2d3d4f1d2a00894d2690e5cd2466a5dd1eb2a93d16cb8c9d13e5980d13a1c8ed12d4ba0d0fbd89bd0bda003d0b7c383d04a056a
  | 6, 18 => 0xe7152042e704dad0e6e12b12e6d859a8e6c9c847e604fd18e5e3e3efe5cd3bb1e5a9c753e5437257e508611de4f32b28e4cd6dd7e4b04cc2e47c9170e4757345e474aca5e458b3d5e4524261e451d096e42fc448e3df481fe3bad233e398ffd4e38e072ae38078dce371fc05e324fdebe2f4c0f1e28751f3e27f8fbee27191a8e230bb8de1df5beee196985be1390b56e0ea9bdae0d0e7cae0d09429e0b32b4ee08dbd31e08d4bfce07e36a0e06711b4e05094e7e050451bdf4548b4deebb076ded9f9ddded4a128de4012e2de1a2c0dddc0487cddbdf4a1ddb95492dd418858dd388ccbdc6c431cdc5c344bdc199736dbeeeec0dbd89dc3dbd2796bdbb183dc
  | 6, 19 => 0xf2dae3aef2d35537f2c574c6f29c8539f1d65c5bf1caea80f1b8e5eaf1a3991cf11e59f7f0eb1e4af0de5299f09d7c7ef004e461effe750eefe8cbf8ef9fa953ef986d88ef8673c7ef575ccbef3b1d47eefa0376eea976f8eea3fda7ee3de9e9ee29aea8edf23b5cede4d075edcc34e3edcb8aa4ed8bbc05ecf4d4e2ec2d096dec2ab592ec261583ebc22e38eb61ea16eb4e6e3beb204e2beb10593eeafbfc99eac1b6d8eaaa0442ea65e656ea4c6719e9fed5f3e9ad79ffe9680186e91464b1e8f7b578e8f6badfe8f18595e8c2a832e8b97a78e87d227be87286f7e865a3aee839ab62e7ed00f9e76ce2fde76c42d5e73a3c37e731e634e7202083e71fccff
  | 6, 20 => 0xff63ef45ff57df3bfed3f6a6feb45bfefe917cb4fe73a906fe723852fe652de6fe5b2cacfe438457fe24a9defe0a2758fdb9e8fbfd66c467fd192747fcfe4c87fce0c280fcac2ac7fc6d8306fc30d252fc1f6bd1fbf87cf6fb7f30b1fa805e35fa488267f9f80a4bf9c683cef97d5083f953ec96f932f8c1f92d4079f8fb5e60f8af0fa3f8a87676f8931417f86e75a2f8535710f7b77172f78125a2f70a034bf6dc4931f6962f43f5d92b15f5d78a13f5cde4daf5a5500bf58f1f61f52de24af500ef85f4feff73f4bec5faf42dd0cff419dd68f3afcb6ff3647403f35b88eff33f30abf332014bf3114266f30b4596f2e23436
  | 7, 0 => 0x55d923e05566afd04f27c6e04efe59204e6f83804e05b2604c274a204bc7839049854cd0469870f045ad5920414915903e5d37903da3af103d7999b03ccfee403ab2eb50392df6f037b8987037143a7034829b803133342031330370308928503037fac02ff5ee202fecccd02f6ee5302d6b59702c3a51a02b5072002af43b60298add002869e59027d3c05027bfc2402608f56025be685023088800220a7520209e45301ed0a5801c8edaf01c1d4af01c0a2e701adefc0019d61e4016eee09016d24be015a83ea01314bf400fe0bba00e3454100ddacaa00ca600300c98b4100c27d4b00a964a9009d9877009aa86a00774d64006590fa002bd6910013caee
  | 7, 1 => 0x990f8f6098f4acd0983d0930975d7d2094af26209380fd4091783d608ff05a508f199e808c240fe08c1baa508b4d95c08b20ca8089a90f10894db8b0891d3ec088a594708740a7a085c46f50858b50d0854b334080ed2800802870e0800c97f07f9538907f001d107dca6b807c502a807c4f17b079ebdd607720a170769d0c807682a9a074f5184074862a9073dcaa5072f7f9a06f9416206f497cd06eb86ba06eb5efe06ea8bbd06e6a5af06d3d5a706d3b6a906cb4f9006931115068465340679547206702c4b065e0f150630f1ee060a6a3f05f79f4605f64e7405ec455c05d5d5b505d2cba305b46d4f05b0d54a05a15f60059368410568e1cb0562d82e
  | 7, 2 => 0xf0a59680edb07d10eb7cbd60eaf14a30e977a600e6fa2b50e6ee7500e3a65150e150fb00d9d056d0d6cdfe80d69f8b30d4560cf0d3044cc0d1cb5990d16d6460d05d0f30cfefdb80ced781e0ce84b330cdaac260cd582ae0cd062b30cb1462a0ca67d530c51f0e90c451f2e0c3bfefa0c3a54940c33e2950c1763710bddc30e0bda75390bc9d4490bc14fd20bb16cc90b802fe30b67d7a50b5e74380b57091d0b5397580b4e86960b2a34c60b1aff3a0ae101ee0ab9361b0a9c659f0a91bd830a8dbed60a6e173a0a6cb8d80a5779500a4866b60a448bfe0a439f390a35e04f0a27a3d70a1983df0a16b86a0a15f3e709f56c9e09c3526309bec36709ab03ee
  | 7, 3 => 0x1499daaf1495e0e614918ffc1471dec9146ac20b145506421443a93314351d66141e5dc114195dc014019ef313db80c413d5a2bc13cca60e13a69426139202bd137d159a135c295e13477885133811941335302c132cda2a130fd46b130cb9c81302902812d43c9012ba189012903fdc1268faa012373fbc12344f22122b4304122445001217d218120d0f3e11dd249b11af082f119c0cd81193db23113ef7131129b4bb10ffcc9c10f787b910e7aa0c10e7060f10d0e7411090d4931063ffc61019c3b40fee7d350fd0eae90fd04d310fc744db0fc21ad20faae4700fa57d720fa5401f0f9e0ce50f8507840f3ec5f50f3385cf0f2f0bd20f2360c70f1bbb40
  | 7, 4 => 0x19a3b79719a37236199c1210199b894619796659195e111b194a4127193520121931313f1925f70c1923326719011df918fa936918f7261518ee90b718e4ea4e18c96e7718c6294d189b762a188644d0187ebe00187aa23a1874ded0185e48ea185335d2184b5e3117f3691517efe54517c4581e17b81d9317ac9467178e88c91776e90c1775f570176dceee175e0d31174d9cd0174a67d1173e0bcc173278ed17319cfa1723dbcb17219a4d16fe21c316f9ee2416f4d72516e688bb16db87d5166030cc165ad6cc164c7bca1634d8161618437515efc27f15eb03f415e7beba15decb0815de72ac15c9631715a2072c158ea45c14fe3c5e14f1262514b6dbab
  | 7, 5 => 0x1e4bb9171e42d59d1e26eaf61e164d8a1dc68fde1d9eec041d4dc92b1d4a22ce1d47c8c21d3c2d0e1d34a59c1d3020341d248cc71cf51ab41cf3364a1cd9d5571cbc460c1cb72b1e1caf01861cadccc41ca899fe1c82a3bd1c8014c21c4c0ebc1c402d061c1b4f211c13fd031c135e181c011a7c1bf686361bf5e1041bea47711bd7173a1bc856901baa94c31ba8c3501b7c88eb1b6db82a1b5a390f1b5690ab1b56186d1b5175891b1e071b1b1bdf051b11a84e1b0c98891ae869901ae00c811ad32a771ad303bf1ab409c31aa030a61a8af6b41a82b8fc1a66aec01a64ce491a48036e1a3b5f241a3925dd1a35a33b1a2c8aec19f6988819d4989619a4fbc2
  | 7, 6 => 0x233bb589231c17d7231a64bb231151c222ee679722de9fba22ab937e228d49a2228b1eb222776461226e5fe4226acc0822508b89223379452225308921fd997521f97daf21dde09f21af3d442192358f21833ea12174f911216f5119216d20eb21462e592121cb3721193272210d4d7220eef90520ec95f420e5525020d44a1520b904b820a2b7402096ee9d2095c482208e2214208cfc252086e9f020784d89205f05c3205b4efb2052589320437f9c203127332014f6c6200d1e752003596b1fd4b6831fca32a51faac7411fa8382e1f714bb31f60509a1f5c86281f546afd1f53c7001f37327b1efb0e661ee4a5a61ebb6f221e99ebb21e706c7e1e6fda16
  | 7, 7 => 0x28727a4428681886285c4dd928598720284b8a6b28487ada28370b722831dca62829122c28182ffd27b70218279b0d652795f4ba278bc274278b7ca527658a052763609f27531fb9274f7f6c274327e3273c54d6270442b327006b9226f80aad26cf67d326c7c58d26c083d626bde4b6268b5817267a268c265d7657261f0583260419142603011525fa37ad25dbe77c25d7aa5325b8ea7e25b1f57125a9658c259602d1258993a2255e07d72557a55d254d36b0252dcab124fb646024c6e28524b2ba8124a7126b249ed592248b05f6244f18fe241e76af241bded523f4142323daaaca23b3352e239816802378220f2372d72e236c03ce23622185233d998e
  | 7, 8 => 0x2d8fa4172d7813492d46e0c92d458a992d25b5b72cf1b2a32cee312a2cdb73d72cd3970b2cc663a72cbc75032c76e7bc2c6d3bcb2c5edd722c46766c2bf82b272bc41b672bbc8b712bb7946e2bb254ba2b92157d2b895bc02b87e9732b6264c42b57f9062b57d14a2b4d2cc72b40d7532b3be98d2b2ee6b12b18875c2b03ffa72b00915b2ae907422abb391d2aacedf72a9d14172a71b0ff2a6230c02a5c92ff2a52b6292a3517812a23f4e029ffda8d29e3487529c5d58929adab6029a144a82975134229689b07294ccd7229018c1128fba28328fb3b4428e9e73f28e7344628c82b4228c747de28b5cf0b28a985ec28a5e6ce289b556e2899f5ac2891e9e2
  | 7, 9 => 0x327371c8322e896b321b92e7320abe7131fa49f931cb1f3231b117213194afc0315fcd22311bb38730ea050630e893b330d78cf930d7436830c1874830c0c03f30bb4465309f5c533096061d3070eca330672346305d900f303981b63029bc5c3020404e3019f3782fde5ea72fcb2f6b2fc5c9d62fae21812fa77c282fa1bc442f96fda92f8b44352f81dc8a2f4f3ae72f45eb3b2f3605002f2ce4cc2f0b5cc62eecde952ee22eff2ec73df42eb0408d2ea2529b2e4f5a0a2e36f3962e30869a2e2d98992e2afef12e2af0ab2e1b1a982e1b004c2e1788322e1146022e06bcc32e018f942df7d7e62df55b692dd1e7c02dcef4e22db8c1c32daf0cc52da842c7
  | 7, 10 => 0x36fff84636fcb22836ea4a6536e9b4de36e058d836c87d1936c6481136b8760236ae2358368252be367e9fd23675ac15366468d13652973f364a855436269e4a3621d6503620580035d77e8e35d2ac5935bc405d35aacd8b35a915c73583e4e03582d5673580e82b3554811635541c583547af68352c5bc135182b3f35001e8d34c0a98034b1ebf2349c32e3348bc674347febe2347ab70e3442dad03441319e3416267d3403afd533d34bc133b233f733a2557d33a0c5fd339a8ba2338d7ef4335a973e3352c396334882123347d5dc331534613312508032f7c6e732f7a62632f3eeb732d8423c32bdc41632b82aad328181fc327e91ab327dfa05327d376f
  | 7, 11 => 0x3d53b7463d46296d3d306db33d2edc593d21c0753d1524cf3cf8c8993cd1237f3cabcc2d3c8b15413c763adf3c7613233c6e50853c1464d73c0ba7ee3c0b48e53bee5ee53bdd40a63ba5cbe53b9b79313b8dcaae3b8d52153b772aa23b5af21b3b59e4a73b56b80b3b4f2ebc3b49bbed3af7f12a3ae77a163aa6996f3aa542783a3fb75d3a1361173a12801f39cae2fd39b5888339a4a0c9396d524c395d73d239319ee83926d0fb3918c5e2390fc926390a1faa390150a338fac1bc38dddf4338bee25138ae67c738aab809389862be3892a3183878e26b386169bc3832967a38095fd837f5fb6e37ed4d1737754f5e373c43c53734ec3337235dc33718310b
  | 7, 12 => 0x42308009422a4e424224c75b421dfd194211d02241ee1c4e41d6f37d41c9edef4184ed8141665d3f4160afa8413538524128b85840f0e39e40e77b5b40c821be409b4a5c409022134080d437407c882140777f62406732c94062af3140440bcc40438986403d35b2400fab32400170b13fd4d7e63fa042613f9b42603f73467a3f66c3a93f61959f3f565a033f4290713f3f760b3f2e5e1d3f0d88523f0ca2f23f0028873efccb483ef08c283edde1f43ed3e4373ea0d5ee3e9706b43e86b4693e80882b3e64f3fa3e5784fc3e4b1ee13e43a00d3e2397c03e0eeced3df1af803de04a3d3dcf56f83dcb5fbb3dbcd7213db5a0413da1925e3d79f0be3d6d9045
  | 7, 13 => 0x48471d16483e998a481161ba47fd916947f4248547deb86147bfe51347b4076a4776b23b472df71a472c79c2472ba342470492d146e3fac846ccef2a46c36d354697e439466de167466083eb465258e746401453463687bd461ee8004611317c45f6b3fe45f008c245e2646b45da77e145d8022045cf858c45c050ad4598f8e7455f45b645570b5644f1f74244e57ba744c5664a44b8bfaf44b5fb6344b37bcb449cab7f4494f466447f0811446036eb445891644434ab204412fe8644046dfa43c14207439b6892436c9d5f4361a93f435ae090434e2aa44320f68d431f5d60431a005942d0432442cc3683428bfec1425cbab8424d757f424d1e514234e402
  | 7, 14 => 0x4d9b1f0e4d974eeb4d5d4d194d5727714d51dbb64d4045134cdeec904cbfb1264cb0d6d94cafc42b4ca055284c68bc324c5cf5284c574a4d4c4c2cf64c44d5cc4c3be6884c37c6724c1cf3cc4bf834c04bf7bf074bef3d264be9b81f4bad496e4ba1a81c4b9d19a84b96cca04b81d44b4b7e2cae4b65898a4b55cbb84b4d97c54b4903c74b032b994afb74aa4af7ca634af492384ac5b9a74a9105ab4a80849f4a77870c4a476bf94a4638e34a2099314a1c65924a011a0449f3b1cf49dd75b749c3ddf949c2e74149b1e5524991c11b4982a83a49680422495d7fa1494dc8ea494534e1491384b748eba98648e36a4a48d1af47489bf204484bb68b484b38dc
  | 7, 15 => 0x53b46043539ffbf0539de95c5391adec535ab9755346d4865342b96e533f520a5336fdd7530a146a52f646eb527fbf77525274c65250e71d5249aa2d520bfec05205269551bceae651aa5b7b51a930b2518db77e517d8ba0517d032a516870d5512a4ed85127d968510572815091884c507963dd50705f9250662d4c5016bfae50145d9c500b2b294fee32ef4fd735c54fd275854fd083e54f9dc3754f9b58fd4f55e7254f52bb704f4815b24f475a144f3dc68f4f30de944f18773d4e8a9fb74e6690584e630dd84e2ccf5f4e0d03524e0cadc64e04f6154e04851c4e0283ef4deb8f024dd8b96b4dd4226b4dcfdff64dce60824dcababa4daf51624d9dd3c9
  | 7, 16 => 0x57896fd0578360915780e503577cac46576c1cdb5738a9f5572a3662571c0e9657105f875708b2f557070c4f56d2f67356b5173b56ab2ee356a319c9569d4a9c568b717456832d615660e57656522feb564b795256351a40563011c7562a450e560b190655eca32755ea166655e8acb955e5f96d55cf124055a24069557e61a35574ae3e556ef3b35565e3aa5561a41a5554cc1355229121551f4622551bf51d5511d20554ff352254ff0d6654cad9f854c5c3a154ac1808549a85505497707f54907275548979ee547bea585462dc16545cc9b354323c2254319296542b245f54096d66540329cf53f4d42853f2f23453e2c52953ba0d8353b93c0053b74a9a
  | 7, 17 => 0x5cc5affb5cc3198c5cc313585cbea7345cbe13575ca815a85c79e6b45c74f67a5c6f7e7f5c6f44e05c5e381e5c3e47cb5c09abb45beec3b25be9bf4c5be1c1aa5bd404c65bd210fe5bd03aab5bc1c96e5b9340275b5bdba75b2b97465ae63bb05ab49b4a5a9eb6445a9addfb5a87a3155a82492a5a6aa0d55a659f515a5679105a42c9925a3f1ea55a29214e5a25d2055a1e2c7e59f52bbb59d3124059d13eaa59c7dc1a59b50b9859b2f5d359b0721d5998ce0d598bd1275971588e59418e1e5913de895908c12d58fc3f3e58952d38586b5a9a582e95fb581ea643580f9c8b57efe95c57df5c5557bbc01057b3b76857b3aed657b1f5d25795859a578f333a
  | 7, 18 => 0x61e64d7161c4ca0961b8fef36181971b617e618d616029a161534d43610e0eaf610723526105ed176101f15c60ad96c6607aee0f606b45c560674cdf603d677f6039df886036b916602dc372601fdef6601628c46007cc165ff672b95fe8db155fc444005fbe7b1f5fbd65735fb94ce95f8fb3395f57bf115f0410315f02e4255ef794da5eb6a6ab5ea905645ea479365e83809f5e7a70745e7a48b85e77ec1a5e542e935e2af37d5e21f32a5e211ece5e0501665dfd2e695df556685ddf72b55dde03f45dd4e3c05dbf7c615db06e0b5da43b845d9bce225d85382e5d81b6995d4a518f5d448e255d39c2345d2df83f5d2ad4825d2a089a5d2738d75cf758fe
  | 7, 19 => 0x6810395f67daed8f67d199da67ae4f0f679e9220679d2e7c67828600676907366762ef0567626fc1675cdf69675af3036747949567429e44673f4c28671fda206713a69d670364cb66fc8cd366c92d0466b227d966880327667c5d7c66545b96664a0c8165f834e665e8e1c765cc0cbf65a3f96a65a1aa9e65a071736546fc19653b971b6534f21a64fbc9a264e7d4c564e4a61b64bc79c564b2fce3647e4f746477d9f76475e8326451957a643191986401096263eb2294638adff96374073063686534631001db62edcbef62e9a1cf62e8ab4962ccf2c462b8b0a9628ff35b627501436236c44d62369c9162212134620cbce16200f11861f799d661f330ba
  | 7, 20 => 0x6d6340dd6d61a6ed6d37b9816cfe579d6cf31dd56cf2dada6cf2899a6cec92016cd6c8606cc0946c6cb6ebe16c99d2e26c3955c36c1d2efc6c15e9156bd85afb6b7f01cc6b71051d6b4ae2e26b47c2456b2fd4496b2975c86b12ba756af397156adf05166adda5f86acca3e36ac66a8b6ac05b686ab70fe66aab08bc6a91573a6a7750716a5d6d8d6a5568536a40c5b76a1f29966a1c89146a075d7669fa57be69f72db069d17f0b699a39c2699823836947c9956931d896691ce45e690c891668f996fa68e44eaa68da98a768d99ab168c8a28a68ba7f136889e07368825b34687aad39687693c66876799a68631a7e685310e868493ead683716da68195819
  | 7, 21 => 0x72962d19725d131272395a88722f1a607228215c722530ed722188bb71f0a601719ebb4f719899b9717cb6c0715f0c54713c407e71147d8270fde92470f0696570ec57cc70dab2b370c409cc70b1481870abd6ca709007b3708e7242708c04e0706e710570607915705baf72705a60a2705255ab7047e444704437e3703d20ac70303bef7029b86d702138a77014f6927001187e6febd4686fc74e8e6f776f6e6f6cd7e26f6c7b246f59fe436f2940706f0d31046efde4a66ee49ddb6edfc3786edcaf6d6ed11ed66ec677196ea37a076e93a4626e6c0d696e3149cd6e295eb96dff6f096def1a866ddf322d6dda5a656d97da976d83f4d96d79edae6d7311ac
  | 7, 22 => 0x781831677806fab377f3687c77f2e21577dab3ce77cd98d377cc8da477c2d5b1776d562d775bb929774daf85774759987713c9a176f40fa176f2570576e76e2a76e33a8b76cf6a3a76abe47e768628ac7671f94a76547652764e922d764a4c7b76497d337635c756762ce7f97603029975f169c575eb62dc75e9fdec75d6697375cfaff675ae762f75a999bc759330d275904a58758df98c7570a5497567283f7516bf6674ffc07c74dd18857480cfe8747e9d5074778480743ee0ce7429c6ea7415c864740744aa73fad5ba73760925736600f4735aef7773532d1673528da17347d38f731dec597318b35073168919730835df72f1848772cc7d5d72bd88f7
  | 7, 23 => 0x7dd0fff87d87add67d86201f7d71db577d6c15fc7d58310d7d573e807d475ee27d3ddfc77d3698b97d2b15527d0d2faf7d033f977cd4ce537cd4847c7cd45cc07caaac687c93a6d87c4bf31e7c45d2bd7c24a0287c049b887bfd909a7bf5e21c7bdf4c367bce67de7bc7bc8f7bad60697b9f24317b92d5907b7c66037b6994847b4e4f277b4e07a07b3c6fc47b35cfc17b2df68d7b2cdee67b22aca07b2246947b18275f7b0f8c157ad33f027ad042277ac958e87ab94d377ab356f07a9af9cf7a4ecad67a43d3547a3ecb947a2ce2f879f31e1879b41a43799058d5795538f87911f3f07907e91678f976c478e6f50e78dfec1578bfb359785591a878193659
  | 7, 24 => 0x83844270836042e583276b4f8327345183134f6282b9ab5582af60f1828639148269d18282649a20823aeeab822613d181fa09f281e2ca1681ab1ba0819f775381834a0a817774a2816f9810816ef6648168d1ec816145a2815e45788159c9f08146080f80b06233809a2239808e49ac808cba0e80761e00805882e58056f2548039c57b801ede1180174aec800b7c40800163fe7fefb15a7fcfd85c7f9565377f7740317f570ff07f4cf4837f49a5c37f1aac2e7f1601b17f0d5c5f7f091e687ef40c837eeebb767ed72b9e7ec54ab97ebd748f7eaf71887e8e2aa37e5895597e3b5cd77e36f1407e30875c7e1a41d17e0913087e014e3d7df65ff57de9c741
  | 7, 25 => 0x886a1e11884a06e7882df267880cee8687ef607b87e6404787c77d8587bc1b07875cc5a7875bae168754db4c8754b3908750769e872c744a86e9adc286e0833686d4761386d07f6f86b926c88698f625868e9052868b433b865fa3068658a74c8653a9c886394e958624ab3a8612a8a9860495ee85fcbcd385d9911b85d32e1385caad4c85af0b4385ad787d859d7e308576284f8550838c854b18bd8533706885325e8684e61be584e4bebb84e4168c84b70d6c849fbc26849a35be8490abad848f9194847892e484606b24846045eb84554d618442f5cf8406884283fe0d7283d55b4e83c1538f83bdb7d783bda70983b3d10983abaf3983a1def08395fa12
  | 7, 26 => 0x8deb1aab8de12f728da15e9c8d6a1a8a8d6196138d4c72af8d4523778d44168d8d39a9fd8d32f1478d31ab898d068fe48cf3120a8ce575f98cd964bb8cbb457b8cb286098cafb00e8c9d484d8c8f94688c5688328c492e8e8c4661908c0fcc978b7973b78b7186288b4ec28a8b41456d8b411db18b333b408b245c928b0637128ac96ee18ab1aaa88aa4cf7d8aa2b39f8a9f34e18a9de6938a6c67b38a666e7d8a4cadd089fe5a1f89f3052f89da4aa789c1a69789a8159289a49466898c180c896d434e89517772894eb3d1893ffff389260e28890870db88e230d888dc4f8288db1f0e88d88a2d88cdd0f988c9ffe588beec0688b094458899a3e988793d9e
  | 7, 27 => 0x926ace639267466c9248a434924798619210642891eef7d391e1bce691c827d091c014fc91ad297d91a80fb191945fd991853520916babf3914b90ad913362cd912ca47d9113a2ba9112ac209110daea90faa97290f2fa0590f27a0090e9361a90e847ba90e37b6190da2e5190d4fcc890c20f4b90bc018190ab79299098da1c90892e6890779954906cc8fd9063f77e905f13ac90274c789008a20c8ff1716e8fdbb7558fcb74758fc62ac88f9568fc8f4736618f3d7c9e8f212ce38f1e1dd48f156fc48f0e14ce8eec82708eea1bbb8ee76eb08ee289038ed7b53c8ec1da9f8eb24bdd8eac1c1c8e8f31768e7adc4b8e2367cb8e112fb38e0f87228df3f588
  | 7, 28 => 0x97ed280797b68f5e97b63d4197acbdb1979656a297807e09977eb8ed97457b0a9736c0d697332a1497047a5c96ec295d96c9855e96c8486896a41741965ef87c962e593b9621f42295fee26795f6876295ee74c195d53d9c95c5ea9c95ae6ec9957ed42b9575767695738f3a955a26cd953d68bf953208b3952eabf59515b30c94cd206b94c06ab994b8725694b5fc8c94b4569094aef7e794a40e89949cb6d394880f3c94750ca294640375946084ed945846b49430861d940a3f2193f2527193e2e94093da54a193c78d8593c53f1393646bf0936090b0935d9021935191fe9334d6a19306621792f9946e92ec477e92cbdb9a92c4af0392a543ce92728e5b
  | 7, 29 => 0x9c663a479c5f68719c54ffba9c5450049c542b6c9c1b57289bfcf2f59be596069bab27c59b7d68289b7673659b6c60a19b69b2ca9b4af1969b3c58519b3bcf879b196dfa9b0f5f309b0d9c679b0985389ab5ef7f9a94ac4e9a9081629a90102d9a8f70539a80fad19a552cae9a53094c9a4de6499a3a2cdd9a383f6a9a1f04419a1ae87b99ffa31e99eba47299d853fc99d4205d99d39a8b99d2868799c3a88c99a96ef6999ffc31999e74a4999572f6998d9e2a998780a4997b641d993a63059932bd7e991ea2bb991a769d9918633098dcbe0e98d7655998d1428798c4880898c4220c98a8cb2598980c919894b0919886f9ef9885e98e9856b9959841accc
  | 7, 30 => 0xa02cd5eda0153003a00816c6a007c1499ffc2c029fd86ce49fd188aa9fac8b849fa5e8189f7e5b969f774de49f73db939f4636889f3a78fd9f3780289f3403d49f0d14ef9f059b0d9ef5ef599ef5815a9eeddbd39ee8402f9ed902429ed032089ecddde99ecbd49d9ec525f09e937c8b9e88e1079e7a98829e6d2d9b9e6a6add9e5b78069e5494c79e32ebb99e2165459e18a1319e176ecb9e0b91d79dede79d9dbfc3e49dbd96649dba3eba9db7aeba9d8adec59d833d0d9d74c0369d693aad9d66ebda9d56dcac9d5096479d29943f9d2587949d1ccf2c9d1992669cf785229cc7ef319cc42ee09cc06a8a9cbc98229cb2a2349ca0039b9c8253ef9c7455d9
  | 7, 31 => 0xa5131d6fa51066fda4e76e44a4d55030a4d3afe8a4cde5cda4acc873a48eb513a488fc3ea46d194ba468aa87a45b35b2a454e127a450281ba44f2b4aa443ff5ca418a43da40dcb03a401d783a3f43a8ba3f275a7a3d3bf86a3d0fcc8a38273fda37e4e9ca37e26e0a378b4b9a377d1c8a357bc29a3269c44a31f8dcaa3120dc9a2f449c6a2d4b0bba2d128c4a2afe7d0a2af6169a2754b28a26ac3ada243637da2410fa2a23cb56ba23c6f93a22d2198a22520e9a20951b7a1de5678a1d88848a1d567b1a1d49452a1c4a359a1be52efa1996e1ba1732308a13bc272a12ecd69a128f1b7a117e473a11191f4a0fb21b0a0a2db3ba0801229a0761805a05e6b1c
  | 7, 32 => 0xaa69b3e6aa66fef0aa5056b2aa1d5a1caa0b4670a9f31830a9e134e3a9b78b09a99b31b9a999d69aa98b533fa9862eeba978411ba95088d8a93de178a92d2baba92d13a9a8f88e46a8dbced6a8b2df49a8a6c1d8a8a488f4a89ea247a89a937aa890d603a872fa8ea85aec82a830697da82e5aaba825fb50a7f51706a7d8b92da7ce4ed5a7ad766ba7a34756a7803ad8a77c8747a7732e94a75b5c42a7596435a74ba7daa71f7285a7158c16a6f4aca9a6d67604a6c8dad4a6b3d68ea6a991daa699e0a7a6971700a6572f44a6572dcea638dc61a5fb676fa5f5ae79a5ecd2b1a5d11986a5b70c88a5aec798a5a74b17a59c0e95a56db6dba551326ca5183773
  | 7, 33 => 0xaf1e1cf4af18598aaf12edf9af01c3a4aec80526aec6dd05aec5fbf8aec19b9faea20834ae68b58cae532b4aae500f21ae46bcf3ae3a189dae322b3fae320383ae1cc239adf88a58adc0bf04adbefb81ad977fb2ad87244fad7a26fead74ef34ad5e4d20ad41f4dcad3c9579ad06c62face75973acdda7dfacd84cc7acc838f7acabc3d2aca577b9ac9d4b7eac5bd2c7ac52b293ac523555ac124d99abef5dd6abcdaeb1abc4f88babbbaa1babb50bbfabb50135aba17a17ab983b43ab965530ab915a7fab7527d1ab5b74a9ab443c5aab40e85fab392a54ab155983aafa63baaaf7b587aae116caaacc2962aaab4b85aa9420a4aa886d96aa858678aa7ec95e
  | 7, 34 => 0xb37d1e77b378ead8b32718a8b3269d65b2fe2291b2f71c90b2df2d80b2de4f3db2b65ccfb29ae7e9b27258d5b26f6bf1b2561b41b22352f7b2115aa0b21132e4b20ed706b2050e1db203ce36b1fa7147b1e2dbb3b1c24a7fb1bc9bb0b1bad7c1b1b5e6b5b17be717b1575fe5b151df95b135f105b12b8a76b11c225ab1108cb0b0b93c27b0a26912b099e289b096b845b091e1dab08b28f8b07fffe4b0728432b071a3a1b06b73f1b03607c1b010d0e0b00c6a1bb0062f0caffadb47afdf39f1afddf874afc067caafa095e0af9c5338af95b2a8af91e392af7d8e39af750a15af6a57a8af67e2a1af5c0aa0af586127af533944af476e04af44ccefaf30a67b
  | 7, 35 => 0xb9012b50b8f24769b8d73c9cb8c43766b89cf869b89a4bd5b87582eab874fc83b85bce8cb84bc6d0b846c6edb845b87ab82e4e91b8154242b804af12b7f8275db7f81430b7dea3f0b7ae08a2b7a1f54db78e6097b777c4cfb75f0935b7599c14b754e947b73af671b732f888b72c1aa2b71e3614b6e288a1b6c11026b6b87180b6a0808bb678c9cab659775cb63c00ebb626b41db5f18713b5f12616b5ecfbc9b5e07078b5cf45d4b5a4d64fb5a174f8b57b861fb56e394bb5663557b55bb435b5582c3eb530286ab5179399b50f4362b481900fb45d2689b458f66fb43b05b8b426bb7db41b8889b40f1e9bb4098ec8b3dd09e5b3c947ffb399a7ccb38c1580
  | 7, 36 => 0xbf6b2baebf4c849dbf2e94b3bf16cc31bf0bf672bea23d14be792b0cbe786b37be642babbe499ecfbe4758f3be006b84bdd89264bdc054e3bdb613c2bdb05b7abda6d551bd9f2fcabd816734bd7e7961bd4fa6e4bd3c256ebd2f0dafbd0f724abd0af0f5bcfcf020bcf25bdabced9093bce39d11bcc42c34bc8f75a7bc7dc022bc53f60abc52664fbc4b637fbc2492bebc21c0afbbe24509bbd9aa7dbbc5da1cbb89183abb70eca8bb427227bb4021c0bb3418a8bb30dd3ebb1884c3bafc974ebade83e6bace1b3bbaae640cba7fb0abba7e2584ba286b0cba21ccb0b9e1e8c2b9d1c433b9af67a0b9821a74b966b376b94fde4eb94cd0e8b94733d5b9375b9f
  | 7, 37 => 0xc41bf71ac4198dc8c4163a5fc3e25d53c3db220fc37c0453c33a5035c31dbbbfc31497b5c2f96f19c2f8a71bc2f55353c2e848e7c2dfd697c2d5e48fc2d1988fc2c60f4ac2c02331c285137dc2589c56c23337f4c2313a80c22dd38ec22a08b0c21e179cc1ef4465c1e6d52bc1e4520dc1dcdf04c1d83ae8c1bd966dc19e8ce4c18604b2c1816788c16f202fc16ce0f6c1609695c1141562c0f75b16c0e95a41c0b3ed53c0b38eddc0ad0e6bc0a69ce5c09602b2c07bc497c05b6139c057779fc04f9ca4c047c27ec03c5ecdc03691f8c033dd35c0295ca1c01867f9c000232dbffe1095bff10ca5bfee87bcbfe8a022bf9eb5febf9a88d3bf6ba5fcbf6b8354
  | 7, 38 => 0xc91b24fdc8f6e72fc8ec387fc8e03e5ec8de7b12c8bc9a67c8a5f2a2c89e641ec89102e4c8844109c88052f0c87c1f51c86f33eac861f688c85513e3c8382a7ac81d73e1c81c2891c813aa97c80901c9c802a480c7e77fc7c7e261f9c7d6f5bac7d6cdfec7bf2e41c7adb006c7a5d554c7a59af4c77d6521c77b0414c77abe22c76de763c7668962c7568cb5c6e5d93ac6e1bd74c6d7d67cc6b2796bc685c1e8c67ed741c639282cc6370058c616139fc5fd924fc5fd5b5ec5f8d7a5c5f73a04c5d9fc4ec5cbca26c5c6048cc59b4121c58af705c56630fac5464492c537b917c52ebadcc526a1a9c506b13dc5054226c4a048c2c45af3f8c4566dbdc427aa15
  | 7, 39 => 0xcead0bbdce860bb7ce805520ce5dcd96ce2d735ace2a00c4ce143b7dcded8847cdea06cecddc2cc9cdd866edcdd54932cdd53e1bcdd1fc9ccdcaa175cdb84aa7cd9d804ecd88a925cd886acdcd7830fccd726d92cd679067cd3d5fe9cd37f8cbcd274301cd221a8ccd1e72efccf611f9ccf1fc32ccb985a7ccb4b489cc8c178bcc88d239cc709eafcc623daecc5c9d4fcc478247cbedf5bbcbc0b069cbb81a26cb64243acb5fe99bcb5a5184cb30ed25cb214f4fcb03894ccafdf294cac3a190ca6e87b7ca4f05faca3f92b3ca3e3972ca272c69c9f1106cc9ebfcccc9e3a425c9bb3a42c9b7449fc9af3318c9555cc4c952a32ec94813a0c945605bc91bed65
  | 7, 40 => 0xd353abe1d3498514d30e7a80d2f72a3ed2f4a8c9d2dd2693d2b1965ad2a55aa0d29feb48d28a48fcd275bea4d25c038fd240b5b8d23315a7d230cccfd2218c4dd21ab375d202a09cd1f2a976d1d9f268d1d9204fd1d4c5dad1d3190cd1bdbd06d1b12bfdd1a91410d1a4b4c8d144a0a0d13e5980d130158dd10f5981d0f9b3c2d0e5cc5ed0c7050fd0b02f49d0a2f2ecd09d24ccd09a947fd08de2d9d07db22ed07d66ffd06b46ecd0563805d044fbd9d02833bad024ef3bd008803ed0070b00cfd519a2cfcce651cfb91ec9cfa4cb5dcf929c9ecf8088dccf7262f4cf135dd6cf1008b0cf06dcc6cf007eb0cefdb9a1cefd6538cefcf6b9ceec91bdceb9b6dd
  | 7, 41 => 0xd8c55910d8c02ba6d8bcdf0bd86c86d8d8456cc3d7f887ccd7f2c462d7dc2e7cd7c9d0fdd79fc674d74fbb92d74b9fccd7444a92d739dc77d72631afd7244ef1d70c6e5bd70b250fd6f70c71d6dac6d3d6d0b800d6aa6eaed6a4eb6bd682427ad654ba97d63ff00fd633f60ad62ee011d616c134d600bbaed600ba5dd5f4d95dd5e7c505d5e11923d5d1d8d7d5c22955d5b7f70fd58b596ad54e76d7d544694ed4faffb6d4f9c91cd4f8776cd4e71ac7d4c3fe82d4a27a0dd4a25d6ad46a1c4fd45d71fcd43ee6d4d42cda16d4149cced40d082cd3e6e70bd3e51f19d3c8e790d3b13f3bd3a96ad8d3a72901d39c51fed3984e2ad37baedcd37a674fd3628768
  | 7, 42 => 0xdd749ccbdd6a2629dd455094dd34b1b8dd1950dedd191330dd18b4c9dce44364dcda2a33dcda0277dcc2863adc9f5b07dc9d7196dc7605b3dc730046dc6c431cdc56c7bfdc4734e7dc420a23dc412f4edc1e7956dc02a276dbef145fdbdf2e83dbbe72bfdbbbd8b2dbb49797dbb46fdbdba31fd1db9571fcdb8b9fa6db57d808db57c61adb4e918ddb126aabdaecea96daeb6b6bdaeafa2fdae8fa02daa84752da78f9f4da706628da4d867dda49790bda39738fda222d67da208f12da17b84ada10618ada05f54ed9ec8cf9d9c529f5d9c35ebfd9b7814cd9b4fd8bd9adeb45d9a0bd29d99f4f7ad98405e5d969bdaed944bbf7d9310d54d92f797bd8f9e9ee
  | 7, 43 => 0xe270f368e2646d41e24c7b7de2443485e243d4c0e23cc773e22c363be2279065e2269ec9e20e9720e1d906c6e1776341e14cbadce13de105e13cfe9de13c4d92e1390b56e123dac1e10476d7e0f8803fe0e9f8b1e0d70fe5e0c2e06ae0971804e08b4e88e0877466e07b9efee056ecece03e6615e02ea024e0277a65e01c9ac7dfec61ccdfdd4bbcdfcc4edcdf9f142bdf7e4a35df752a01df56673fdf293675df0dc7fedf05e165defaa3cadeea97d0ded807dddecb2c9cdebad3e1de979f3fde92ec96de635fcdde562c78de50faa1de4894d4de1a2cf5de1a2c0dddf25f6fddf1c139ddef6cf8dde397fcddd6be4adda7b50cdda19263dd99ddf7dd8c6faf
  | 7, 44 => 0xe776c717e76e486de744fa7de74256dbe734feb3e6d64d85e6cb2dc4e6c04563e69c1567e694ae06e65905a8e630e206e6249c66e602ac70e5fce83be5eb0704e5d9d306e5d3c32de5b49553e592816be58bbf71e575d4bfe563cd62e53d78f1e53031e4e52a800ee528374fe500e72fe4f43369e4d7559fe4d3fea7e4cb9d88e4a0859ae485ba91e4802607e4687303e4524261e44e0aebe44dda14e44924d3e43e99c8e43165f4e403b329e4002b32e3f14ce3e3e840e8e3d9d697e3d1af63e3cd5a8ae3c85480e3bb37c8e38693b2e37f4679e36d6b55e358905ce30a9fcfe3006fe2e2ecde1be2e25028e2d39074e2a5312be29b2344e2989782e280c325
  | 7, 45 => 0xed046030ed003f12ecd489f7ecb0f16ceca7257eec8630b2ec5b0c38ec4ee1c8ec4ed445ec44e646ec3446d8ec327af5ec296628ec1a5c24ec1a55b1ec0c0acfebe9a055ebcdba36ebc656c8ebbf6fd7eba62559eba172a9eb9773f1eb7c2e94eb795483eb5b6847eb502601eb10593eeaf3ab7deaf38a52eaae415dea86bbddea724ce4ea4dbb54ea42f387ea410a85ea2a57a9ea27aeb4e9d6bf0ce9d2a346e9a35f3de97b99cce95de944e92cd22be9061e23e902847be8f0a037e8d49d57e87d227be87bdcd7e8773174e84610d4e83af8b5e835be74e8314373e7ff7344e7fa42fde7f9ecdfe7f7dd42e7e1bd1ee7d97a98e7c77049e79dce45e7889a4f
  | 7, 46 => 0xf22a66b7f20a8c73f1cff767f1c5bab3f1a46b17f1a0a60ff19ff405f176b8b7f14e7f90f12a388cf11a2739f0f635b8f0efa983f0e6f45bf0cbc6f1f0c94cbff0b3f493f0b3b958f0b138d6f0af8180f0999919f0980234f08ed41ff05a6807f05528faf040f900f008d9a9efeb3a30efe5ee33ef7bc3b0ef42f165ef23c38bef17a210ef03871eeefdf988eef4927aeeefc172eed7ffc2eed7c636eed6e28beed2b9b3eeab2706ee9f484bee936416ee858cb8ee5c41c7ee5922bdee587d50ee4b3756ee42a838ee23b6ebedee4617edb5ee6dedb1d2a7edaa811feda63b9ded8889f2ed853575ed828e9eed7f06a7ed73e364ed4a3ecaed3d216ced37ed8d
  | 7, 47 => 0xf6be1b59f6b2d1c5f6819ca5f67a3747f678f018f6787feaf658cbb7f617cac1f5fc8564f5e03c05f5d07cd1f5c805f0f5c6af9cf5a8419df5a78aebf57e62f9f5603df3f55246cef5261e7ef51d45bdf4feff73f4ed647df4dc82a0f4cad83af4a87c20f4a67251f49da2f7f49bd194f4959a9af494a606f4920bdcf48dc47df487882ef486033af4737d4cf4694b06f441931bf43e8f12f419dd68f4119e02f40e2feef3e928d1f3d4b6c2f3a93316f38b7a51f3872a06f383f695f371a3e4f3704b79f3667e36f35513bef3412ecff33ec79ef335e1abf30616abf2f19ae5f2f00546f2967310f291af77f28d7bd8f2840f3ff275d383f264f621f255bc5a
  | 7, 48 => 0xfbcc198dfbb3eaeffba9e25dfb9fd784fb965278fb762a92fb4c1dc1fb449628fb3a3182fb34167ffb1f8184fb0291e7facd144efaa06856fa7ade33fa72eb9afa6d2ca9fa2780ecfa1d9856fa0eb0fffa0434e2f9ff19d6f9ef8604f9e8ef85f9d88315f9c94e43f9bce6f2f992519bf98c2f64f973ffa9f9573119f9335969f91d2114f90e82a9f905cab7f8bf6ecff8b68fc1f8b10098f8af847af8adcb76f8aa079bf87f3635f87c35dcf874c9fbf8727f8df86e9ce7f8633169f860be5ef84ccdccf84907b6f8489a2df82af933f822cd17f7f60feef7f01294f7aedcd5f798daedf798801bf78a13eaf78595cbf76c416df76914c4f75b0221f6f0d14d
  | 7, 49 => 0xfffeb9c9ffe094c3ffd52eb8ffcfb59fffc34869ff873e38ff797c13ff7515ceff3a73d5ff3887e2ff26c921ff1cf472ff15095efef68ba2fef5b678fef12c0cfedb5971fed5b306fed01455fecbb93dfe8e9fb3fe611dbdfe0093cffde618fefdd85e3dfdd56a8efdd433f4fdcf3e09fdc22a3efdb9e8fbfd9c6aa0fd9364acfd903369fd8d0b63fd4ed7b7fd44abd8fd3b8b21fd0886c5fd017ca4fcbd73d5fc86c718fc79fb90fc792c06fc7440fdfc6db308fc6ba056fc5b1017fc5b0708fc5978d2fc29c4fafc098cb2fbdf11d5
  | 8, 0 => 0xc51f0e90c3965cf0bfe0a830b907baf0b1aff3a0b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a1983df09de22d109d68ccf0958a75708f35af207db97c807d6e69c07c4f17b07a4118e078c2302074f5184072f7f9a0703f3cf06eb5efe06d3b6a906a7e25c069910f8068a02260674480d06313f630630f1ee05dedabf053879fc05133d1404c063540449746d03c5ab7203b7b653039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d0302259117021425eb01dbcf08017be39a0177affb01701e9d012c9525011ae94c00e490f200e34df100ddf2a300cfb35b009aa86a0028e6e600274461
  | 8, 1 => 0x17beeb92179e925316fa6d0e168f19c1166637bb16410bfc15ecdf7b15d5932115c9f8f4158378621526407d14e4c6381499daaf1472a59a13e03d4013d5d67113b9b29913b0aa691398ef50137f559c13753dcd13741cbf1344524f13172ba712d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f100ddd37100673930fd78a7a0fc3b1df0f5790440f2555520f0eb80d0ebf39420ea43b7c0e0eabe20e0815b50dcb36fc0dc84fe20dadfa5a0d82bce40d3268a60d1f0d050cf90b1c0cd062b30ca67d530c96cc030c8c6ab90c773f860c61d3620c5d09e5
  | 8, 2 => 0x24adcced248ae71724582c842406283b23d66c0123d4433c23c8f7f1239cfdf3237cdf7522a83ace227957f722643afd22628db6224ab55921b11340217a73ff21462e59211ed87820d53b2f20d44a1520c162cc209f67772073dbac20413c611f714bb31f598dcd1f233dd11e7a9e281e6c691a1dedaf2f1dc4a91f1d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b5611741b23c1681afe2ed51ac0a6871a8e34071a8a871e1a69146e1a64ce491a512f1a1a0a90471a017ca419cec22119adf713194af0fa191da05119056fde18d249fc188644d018377b44182316f117e236e6
  | 8, 3 => 0x2ed6cecf2ecb0af82ecb07db2eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2d9c2f0a2d8fa4172d85324f2d5db3a82d194d4a2c6412602c54b4db2c07c3d52be60a062b7606152b6edaf12b61d0852b57d14a2b1fd4852b18875c2af013f42adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c298a64c9294880552946da27292cd5a028e43b1e28e371b928d3e30728d33cda28c93b4a281f543527b71d742795f4ba278bc27427700177273c54d626404a90263c19f42629e4ba2617efd52603f20d25b8ea7e254a64ef252c39f925050bbd24ebbc0224c6e285
  | 8, 4 => 0x394fb8b4392c4c5d3918c5e238e1339038b598033878e26b386f3fd638334b8d37db8c59379bce513799a41a37839df3375cae673758d8c13740a3f836c21e2336b8da2f36a4a3bc3674907336703f89366502913621d650360b263135d77e8e35d682b235c8138a35a915c735758c3a353ad8eb352c5bc1351f28e73517af4534b61b21346eef69342fa7293415ef49340a2dc333fa8a6f3380ffa7335439d732f7a62632624d2e326090e2321af5983209bee431f62cad31e4c1ee31cf51d531cd2cc231caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930dfb2f830be633530672346304d10ac2fa0f73f2efa42272ee48080
  | 8, 5 => 0x4464ac9d43ce3f714328eb01431145a443007ac442b3a25d429c681a4273a13c426ce2424210a9cf41f729fd41dca50e41bedf38416b83fa4157e95441579f7d4129e34b41082a1641063c8740fbaa5140c7e70740bb7374404f1c0b404bf199403c12c63fa2db913f6bf1183f565a033f4c73e93f3c68383ef803273ed3e4373eb9d19d3eaffdf93ea9d6383e95daab3e8e344a3e70b6583dd5d1c13dc259163d79f0be3d5b38783d421e443ceb48163c82caf53c7335f03c5a87423c4fa8a53c1a0eb13bef7fd43b860e3b3b7a38d33b772aa23b6409d33ae77a163ad1ad2e3acd677c3ac240543ab903833a93fdb63a5d6d8d39b9f00639b588833958a0f3
  | 8, 6 => 0x4fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54f18fda44f18773d4ef8d9b44ee79c974ea4dd984e0283ef4d8b8bdc4d54562f4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934b9d19a84b8bd0864b7de2204b53c2cf4ad6c4c94a80849f4a46c8134a3e12424a225d604a2099314a1c659249f9435049e3d24e4999d4f84982a83a4979bcf248ecdfec48c49ed048812873485d335648262bfc4824f9f147b4076a47aeab8247aa8650479eb2bf4747e7a84729fcca4719203d46a00c7e467d24f3466ebc01465f8381462e36a1460f732745f6b3fe45f21165455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f912
  | 8, 7 => 0x5c6f44e05c6d87de5c4f4d0e5c2fe5c95c2d31435c09abb45be9bf4c5bc117205b9c324c5b75e7395b642e405b104e755ad971495abc8ed05ab1743c5aa50f235a85d80d5a718fc25a659f515a3189ca59d44cdb5998ce0d58d9d41758afec95586cdc5d5843cc1457d4acff57897d185759a0dd5709eed656f6dacc56e8bb2356cab36256bc14ea55eec6f455b5695755802c59555817c9551c322b551bf51d54faa4b654e7127f54e22ead5497707f547a381d544945c953af9a6d53ad0ab153a138d5536d36bc53064a7252f4ce4052d9dbb352c74340529774c25288adbf5287781551e8ca4851b693ab5169f3c25146eedb50f2b44d50a5f51e5024b853
  | 8, 8 => 0x65a3f96a65a07173658d4dec6589e6d0657e3cb1653f837665386bc5650d018564fe0ced648b31c7642c250c640b0b2163edca6b63e0daa363c0dad36388f31c632cf89862fdb38362e4a824629d57ab6256236e623d59bb61c4ca0961acaf4061aab76f6182ff09615fcb7161437d3a6123ef47611f4c9560e2837260de9ed760800df66068b1076067bfc35fe8db155faa0f485f9c88fb5f8fb3395f42f66a5f0070025ed814615ec4e5225e9179445e7a70745e7a48b85e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d9313835d85382e5d7a95f95d2be6265d2960755d2251fb5d220a4f5d17cb925cf92bd15ccd19515c99a7b05c83f205
  | 8, 9 => 0x709f29e0709007b3704437e3703826c0701cc08b701382ee6ffad12e6ff842d26fefbffa6fe72bac6fe334a96f08a1796efb5b9c6e9f6f316def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab56aa615616a9ca6ba6a1f29966a08f33d69a020e9699823836992b6f76990f250698745fb696c7d4d68cac957687693c6686b79bd67fd978d67faecc967c38335679d2e7c670c27f966b03c9966a83bea66a00faf668492776673a3f36633c4bb661c891c65b7cff065ac0cb865a9e554
  | 8, 10 => 0x7b560a617b4f81ea7b34b1e67b0689127b0410d47aa961167a915ed17a7d51517a73dcc57a72d5957a5260d57a4a86af79eed83c79eac4a479925e63799058d5796de2c7789c2ad6781bbe887761408c775fe21d771805597703944876f5200b76c6f065768084537665f6b47656ba3b76552a807646b1b3763fb6b1762e800a7610422375df2cbd75ae762f75a3384475835276757c98e975799391756a51b37546e97a7506df3b748f851c744b2fc67433b9e77432ac4a742490e173f2d57473effae773d6544573ce2ab673c806ee739aba4d736600f47349f8067340ec5072f0848b7261ed79723112c2722f1a60716e180b712eded37124643070c409cc
  | 8, 11 => 0x85e9baae85ac8cf985618e778552cf178533b1568529b7e685096e7584a4eb09848e733984833e2e847d64f5847427a684554d6184515c6283a2a3aa838f11738379858d835820f58335bccb82bdd06b82912c538269d1828245fc6c823aeeab81a96b4a81825f168166b8128147473580f8674380bf2f29808328c380761e008065600a8059a252800163fe7fd0a08c7fc58d287f3218677f1aac2e7f07cb617ed6088b7eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e1a41d17df89e587dbe67387cd45cc07cd1c3137cc8d37b7c6652a27c64df8a7c5b23ec7c5139427c35fc257be7163e7be224367be06ce07ba151157b71e4607b699484
  | 8, 12 => 0x92271bc392251e769222e77091d4f78c916cbbed913ca0a89132947790f3b9b090e558af90bdf75290bb5efa90a7af9c906cc8fd9052b663904481bd9016997d8f7e85b78f0439188e6174548d8d8c8c8d7d2b808d6196138d217f1f8d1ef3018cf9d90f8cf5db518cbc55858cbb457b8c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b411db18b313f378af104c38addefd28ac9c9408abc432d8ab1aaa88a80765f8a59084f8a4cadd08a31c07589b41fc0891d8b7389162207890870db8900296988d988be887fc3178836d17687eccaff87d44ae6878f7c008754b390873abcfc873a781286ca8c4986b0ee8f869920c38679d8ee863e8dca
  | 8, 13 => 0x9d99e6009d7dd3be9d5b548d9d4346a79d1ccf2c9cc887c49c8387569c702a6a9c5450049b53d3019b3bcf879b2729919af4a6149ac5a49b9a6fb1559a6434249a412a469a24df759a1f04419a1ae87b99f3538199ef25fd99eba47299e605dd99d191d899a889eb9980045f99563c299953801d98cdf0cd98c4220c98a02c33988a940b9856c76d9838f144980b9786976cea5a973ed5bb971b78fa971576b396d0746a96bfd52d969dce7696598bf095f6170295beaa369575775e956f33f79510fdda94a40e89943c37c094354ce09430861d942285489403e07a93ef512a93808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca92586433924c0e44
  | 8, 14 => 0xaa83b7faaa57ed2ba9dcb0daa9167427a90c755aa8f285a3a8adeb37a87d0737a85be6eea854886da850758ba8249728a81cf1a1a7d86a90a7d6ccb2a7b45779a7a34756a787170ba7325707a729c84aa6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a54897d8a51d260fa5131d6fa4dddfcfa4c18116a4b1058ea477a994a46f7ccda443ceb6a4219285a3d3bf86a3bc95ada37e26e0a34e479da31aba40a2dc573ea2856c09a22ad984a1f93924a1b7ccb9a1227608a11191f4a0d911b6a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209f665d639eb37de09e937c8b9e7fde839e6b37349e3da5289ddc40279db42855
  | 8, 15 => 0xb89cf869b7f3667ab7bcad2cb77b7096b777c4cfb7304f88b6e81122b6d8d75bb6b87180b6ad522db68da774b5f3d32ab54ee1f2b5416367b521d7e2b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b2b08fa7b2840b19b2716118b21132e4b1c03c6db1b9b89cb12b8a76b0ba412eb07cfb78b02a5e0aafe6373aafc973cdafb0ccd5af1e1cf4af18598aaf01c3a4aedf1bd4aec42586ae9e95c5ae320383ae13f666adeac070adb40031ad8c860fad59fbe6ad3efc7bad2b887fad0ecbffac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55ab5143c1ab155983aaab0016aa913bfa
  | 8, 16 => 0xc401c7bcc3cac511c3c94e1ec397ce49c35c2706c31a71ffc2838668c267a10bc25b793ec24a4dcbc2054b3fc1e4520dc1c961a3c1c7c6d9c1a17268c188a4c0c174ce48c1162fb5c0b1d38bc05ae385c01f313fc007f3c7bffa6377bf6ba5fcbf203be4bf043721bee9bc69beaa9bedbea0b357be91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd919daabd29a123bd0b56b6bceb6dddbc61b383bc358b80bc1bf5eebbec2fc5bbe65413bba1d803bb73ec4ebafd5248baf6b536bac7e909ba7e2584ba6412eaba5dd02cb9c254c7b9a9397fb9821a74b94a71c2b91fb8a3b91eec95b917cd8fb91526ddb8c5c946b8acea46b8a6039a
  | 8, 17 => 0xd0a04b2ccfeaf2a6cfe6e6c3cfe6bf07cfe18f39cfd519a2cfa4cb5dcf7e006acf539ec1cf3c511ccf2bfc21cdd866edcd94c6eecd75390ecd3d5fe9cd2c68a3cd221a8cccf7257bccf611f9ccaea0ebcbf52518cbeb459bcbc2a3a1cb9ed109cb644391cb64243acb56f0a8cb4cccc0cb0bf4d2cb078035caea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9ebfcccc95ae30ec93813c2c8ddcc02c89dcc01c88e04d1c871ab81c8382a7ac8056c20c7d6cdfec7ca2bc0c7bf2e41c7a1eb60c78ef939c77abe22c749d4ecc6ff1725c6961c3bc65c11b6c5d12534c5bd75a7c5b466f5c5abd254c57106b6c56e85b2c520b378c4fea445c4c3a943
  | 8, 18 => 0xdb9cc1d4db9571fcdb22e5a3db1f1e4fdb1011a3daaf06cdda3e4308da3bba91d9d7a6ccd9ce1a0cd98aad38d980a4dad96314cbd9572f2ed92f797bd909a4cbd8bf007fd8a178c2d8a058a1d866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d70629ebd6d9413cd6cc961cd6a4eb6bd64c5e49d616c134d5d1d8d7d5a17579d5785759d56e1b5dd56ac50dd56a2110d54d50f2d513ef94d4faffb6d4e71ac7d4950c5cd46d5c29d4289873d4029aa7d35e22d2d33ae6d7d3360f72d3261dd9d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd292fa8ed1f2a976d1bae1c4d18f0176d170931fd14d2c02d134612bd0cad57cd0a58c92
  | 8, 19 => 0xe815afe5e7f270b6e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6ede709e646e807e6351d4ae61bc707e60659a2e5b9d19ce5b3348ae548998ee5439b84e4f1973be4ee52bee4c69a9de48b24f7e43e99c8e42de242e3e7eb29e3db6be9e3c899bae39c45fae3006fe2e2b31bb3e2699555e2409462e1daa23be1b418c1e1693461e152439de145aa89e11b01c6e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469df3041e7def13f23deea97d0ded08536dec9a6b6de979f3fde635fcdde1a2cf5ddcd7784ddcd5c28dd836026dd2676c2dcdb46dbdcda0277dcae7700dc730046dc6d9039dbcd82d2
  | 8, 20 => 0xf3a764faf2d80fa1f2d2750bf284aa95f2806609f27bd459f2721ab8f2355aabf1b3c92ff1714c2bf16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf0ed0e96f0cb414af0ca0198f0c94cbff0c1a738f09436cef08bbb4af023cf4bf014d348efced22eefbf048eef8f5aa1ef86a911ef83ac5cef602a22ef56e089ef463ff4ee9ef714ee936416ee573222ee48f08aee43f5cfee40ed3bed529dd5ed4cb68ced046030ecdca221ec4d3744ec02065cebd29a6debbf6fd7eb9a0147eb9773f1eb6e52dfeb693e5beb629153eada512aea6b2033ea5ac554ea52f08fea1cb7a9e9c11186e9b0e5b2e98d012ee98519f3e955a311e945017fe90c618ae905cf20
  | 8, 21 => 0xffdc5800ff59cf87ff42f187ff26a433ff1600c5feda9194fea82cddfe751494fe27bbcafe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd23babefcfd74c7fc959272fc566e63fc53be82fc481500fc278b8cfbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb7dff07fb6d6566fb692170fb443382faea3f8cfa46cffdfa3b72c5fa15893bfa0434e2f9f4cbb4f9305a69f889789af886cad6f7705476f6ba45b7f6b1a46cf65cc7a3f65a6128f649ea54f617cac1f5fca222f5e2e823f5d284e5f5a78aebf589f083f54c801ef52ca743f50052a3f4ea3e47f4d53b27f4a87c20f49d0e79f43ab31cf42190f3f3f7ad9df3b5d1ab
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e77090a7af9c904481bd8cbb457b85e9baae823aeeab7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff00000000ffffffff00000000e0e00000e0e00000e0e00000e0e00000ccccccccccccccccccccccccccccccccffffffffc0c00000ffffffffc0c00000f0f00000f0f00000f0f00000f0f00000ea000000ea000000ea000000ea000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f00000000000000000ffff0000f0f00000ffff0000f0f00000ea00ea00ea00ea00ea00ea00ea00ea00ff000000ff000000ff000000ff000000c0c00000c0c00000c0c00000c0c00000aaaaaaaaa0a00000aaaaaaaaa0a00000f000f000f000f000f000f000f000f000eac00000eac00000eac00000eac00000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00c8c80000c0c00000c8c80000c0c00000aaaa0000a0a00000aaaa0000a0a00000fa000000fa000000fa000000fa000000c8c80000c8c80000c8c80000c8c80000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccc0000cccc0000cccc0000cccc0000aa000000aa000000aa000000aa000000
  | 0, 3 => 0xaaa00000aaa00000aaa00000aaa00000ffff0000ffff0000ffff0000ffff0000ea00aa00ea00aa00ea00aa00ea00aa00f0f00000f0f00000f0000000f0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cc000000cc000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f000000000000000000000
  | 0, 4 => 0xeaea0000eaea0000eaea0000eaea0000ea00c000ea00c000ea00c000ea00c000cccccccccccccccccc00cc00cc00cc00eaea0000e0e00000eaea0000e0e00000f0f00000f0f000000000000000000000ff00ff00f0000000ff00ff00f0000000aaaa0000aaaa0000aaaa0000aaaa0000ccc00000ccc00000ccc00000ccc00000
  | 0, 5 => 0xcccccccccccccccccc000000cc000000f0f0f0f0f0f0f0f0f0000000f0000000ffff000000000000ffff000000000000f0c00000f0c00000f0000000f0000000aa880000aa880000aa000000aa000000f0000000f0000000f0000000f0000000ea00ea00e000e000ea00ea00e000e000fffffffff0f0f0f00000000000000000
  | 0, 6 => 0xfafa0000f0f00000fafa0000f0f00000ee00ee00ee00ee00ee00ee00ee00ee00fa000000f0000000fa000000f0000000ee000000ee000000ee000000ee00000088888888888888888888888888888888ff000000f0000000ff000000f0000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff00ff00f000f000ff00ff00f000f000
  | 0, 7 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff0000ff000000ff000000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaf0c00000f0c00000f0c00000f0c00000cc00cc00cc00cc00cc00cc00cc00cc00aa880000aa880000aa880000aa880000f0f0f0f0f0f0f0f0f000f000f000f000aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 8 => 0x5555ffff5555ffff5555ffff5555ffffc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c000000000ffffffff00000000ffffffffffff0000ffff0000ffaa0000ffaa0000f0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000aaaaffffaaaaffffaaaaffffaaaaffff
  | 0, 9 => 0xaaaa000000000000aaaa000000000000ffff0000f0f00000f0f00000f0f000000000ffff0000ffff0000ffff0000ffffcc33cc33cc33cc33cc33cc33cc33cc330000000000000000ffffffffffffffff3333ffff3333ffff3333ffff3333fffffffffffff0f00000fffffffff0f00000ffffffffffffffffaa000000aa000000
  | 0, 10 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffff00000000ff00ff00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffa00fa00fa00fa00fa00fa00fa00fa00ffcc0000ffcc0000ffcc0000ffcc0000ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffaaaa0000ffffffffaaaa0000
  | 0, 11 => 0xffcc0000ffcc0000ff000000ff000000f0c0f000f0c0f000f0c0f000f0c0f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffffffff000000ff000000a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa55555555555555555555555555555555f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 12 => 0xffffffffaaaa0000aaaa0000aaaa0000cccc8888cccc8888cccc0000cccc000000ffffff00ffffff00ffffff00ffffffaa00aa00a000a000aa00aa00a000a000ffffffffff000000ffffffffff000000ff00000000000000ff00000000000000ff00a000ff00a000ff00a000ff00a000eeee0000eeee0000eeee0000eeee0000
  | 0, 13 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0ffffff00000fff00000fff00000fff00000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaaaa0000aaaa0000aaaa0000ff00f000ff00f000ff00f000ff00f000ffccccccffccccccff000000ff000000ffffffff00000000aaaa000000000000ffffffffff00ff000000000000000000
  | 0, 14 => 0xfa00aa00fa00aa00fa00aa00fa00aa00fffffffff0f00000f0f00000f0f000000f0fffff0f0fffff0f0fffff0f0fffffaaaaaaaaaa000000aaaaaaaaaa000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccc00cccccc00cccccc00cccccc00cccc0000cccc0000c0c00000c0c00000
  | 0, 15 => 0xccccccccccccccccc0c00000c0c00000cfcf0000cfcf0000cfcf0000cfcf0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaaa000000aa000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff000000ff0000000000000000000000
  | 1, 0 => 0xfffffffff0f0f0f0fffffffff0f0f0f030300000303000003030000030300000ff00ff00ff00ff000000000000000000fa00fa00f000f000fa00fa00f000f000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00ff00ff00ff00ff00ff00ff00ff00ff033333333333333333333333333333333
  | 1, 1 => 0xffffffffffffff000000000000000000f0f00000f0f00000ffff0000ffff0000ffff0000ffff00000000000000000000ff00ff00ff000000ff000000ff000000ccccccccc0c00000ccccccccc0c00000ff00ff0000ff00ffff00ff0000ff00ff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 2 => 0x55ff55ff55ff55ff55ff55ff55ff55ffaa008800aa008800aa008800aa00880000ff00ff0fff0fff00ff00ff0fff0fffcccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00ccccccccccccccccc000c000c000c000cccc0000cccc0000cccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ff
  | 1, 3 => 0xcccccccccccc0000cccc0000cccc0000fffffffffffffffff0f0f0f0f0f0f0f0c0c0c000c0c0c000c0c0c000c0c0c000cccc0000c0c00000cccc0000c0c00000eecc0000eecc0000eecc0000eecc0000cccccccccccc0000cccccccccccc0000ffffffff00000000ffff0000000000000505ffff0f0fffff0505ffff0f0fffff
  | 1, 4 => 0xfff0fff0fff0fff0fff0fff0fff0fffcccccc00cccccc00cc00cc00cc00cc0055aa55aa55aa55aa55aa55aa55aa55aaff00cc00ff00cc00ff00cc00ff00cc00cfcfffffcfcfffffcfcfffffcfcffffffafa0000fafa0000fafa0000fafa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 1, 5 => 0xaa888888aa888888aa888888aa888888cccc8800cccc8800cccc8800cccc8800ffff0000ff000000ff000000ff000000ff00f000ff000000ff00f000ff000000cccc8080cccc8080cccc8080cccc8080c0c0c0c0c0c00000c0c0c0c0c0c00000ff00ff00ff00ff00ff000000ff000000cccccccccccccccccccc0000cccc0000
  | 1, 6 => 0xaaaa8888aaaa8888aaaa8888aaaa8888eeeeaaaacccc0000eeeeaaaacccc0000333333ff333333ff333333ff333333ffaaff0000aaff0000aaff0000aaff0000cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffffffff00000000ff00000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0000000000000f0f0000000000000
  | 1, 7 => 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0caa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaaaaa00000000aa55aa55aa55aa55aa55aa55aa55aa55ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000000000000000000055ffffff55ffffff55ffffff55ffffff0033ffff0033ffff00ffffff00ffffff
  | 1, 8 => 0xfc00fc00fc00fc00fc00fc00fc00fc00f0f00000f0f00000c0c00000c0c00000fff00000f0f00000fff00000f0f00000fafafafaf0f0f0f0fafafafaf0f0f0f0c8c88888c8c88888c8c88888c8c88888ffc00000ffc00000ffc00000ffc00000ff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000
  | 1, 9 => 0xffffffff00000000000000000000000088008800880088008800880088008800aaaa00aaaaaa00aaaaaa00aaaaaa00aaffccffccffccffccffccffccffccffcc00ff33ff00ff33ff00ff33ff00ff33fff0f0f0f0f0f0f0f0f0f00000f0f00000aaaa8080aaaa8080aaaa8080aaaa8080ffff0000ffff00000000ffff0000ffff
  | 1, 10 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aaaaa000aaaaa000aaaaa000aaaaa00033330000333300003333000033330000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000f0f0c0c0f0f00000f0f0c0c0f0f000000033ffff0033ffff0033ffff0033ffffffffffffffffffffffffffff00000000
  | 1, 11 => 0xffffffffcccc0000cccc0000cccc0000f0f0fffff0f0fffff0f0fffff0f0ffffaaaaaaaaa0a0a0a0aaaaaaaa00000000f0f0f0f0f0f0f0f0c0c00000c0c00000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc0000000033337777333377773333777733337777ffffffffcccccccc0000000000000000
  | 1, 12 => 0xf0f0a000f0f0a000f0f0a000f0f0a000ccccccccccccccccc0c0c0c0c0c0c0c055005500550055005500550055005500cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaaffaaffaaffaaffaaffaaffaaffaaffa0a00000a0a00000a0a00000a0a00000eaeaeaeae0e0e0e0eaeaeaeae0e0e0e015ff15ff15ff15ff15ff15ff15ff15ff
  | 1, 13 => 0xffffffffffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffff00cc00ff00cc00ff000000ff000000ee00cc00ee00cc00ee00cc00ee00cc0000ff00ff00ff00ffff00ff00ff00ff00fa00f000fa00f000fa00f000fa00f000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffaf00000faf00000faf00000faf00000
  | 1, 14 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000ff00c000ff00c000ff00c000ff00c000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffaaff00ffaaff00ffaaff00ffaaff00ccccffffccccffffccccffffccccfffffcfc0000fcfc0000fcfc0000fcfc0000fffffffffffffffff0f00000f0f00000
  | 1, 15 => 0xffff0000cccc0000cccc0000cccc0000ee00aa00ee00aa00ee00aa00ee00aa003f3fffff3f3fffff3f3fffff3f3fffff00ff00ff00ff00ff00ffffff00ffffffeaeac0c0eaeac0c0eaeac0c0eaeac0c0ffffffffff000000ff000000ff000000aaaaaaaa88888888aaaaaaaa88888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 2, 0 => 0xeeeecccceeeecccceeeecccceeeecccc88880000888800008888000088880000f00ff00ff00ff00ff00ff00ff00ff00feeeeeeeecccccccceeeeeeeeccccccccaa88aa88aa88aa88aa00aa00aa00aa00303030303030303030303030303030300000ffff0000ffff00ffffff00ffffff00ff0fff00ff0fff00ff0fff00ff0fff
  | 2, 1 => 0xccc0cc00ccc0cc00ccc0cc00ccc0cc00c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0aa00ffffaa00ffffaa00ffffaa00ffffffffffff00000000aaaaaaaa00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00a000aa00a000aa00a000aa00a000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0555555555f5f5f5f555555555f5f5f5f
  | 2, 2 => 0x55550000555500005555000055550000f0f0a0a0f0f00000f0f0a0a0f0f00000aaffffffaaffffffaaffffffaaffffffc0c08080c0c08080c0c08080c0c08080eac0eac0eac0eac0eac0eac0eac0eac0ffffffffa0a0a0a0ffffffffa0a0a0a0aaaa0000aaaa0000aaaa000000000000aaaaaaaa55555555aaaaaaaa55555555
  | 2, 3 => 0xffff0000fcfc0000ffff0000fcfc0000aa80aa80aa80aa80aa80aa80aa80aa80ffffffffffffffffaaaaaaaaaaaaaaaaffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaa0000000000000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0fcfcccccfcfcccccfcfcccccfcfcccccccccccccc0c0c0c0ccccccccc0c0c0c0
  | 2, 4 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0cccccccccccccccc8888888888888888eeee0000cccc0000eeee0000cccc0000aa88aa00aa88aa00aa88aa00aa88aa00f0c0f0c0f0c0f0c0f000f000f000f000f0f00000f0f00000f0f0f0f0f0f0f0f000000000ffffffff0000fffffffffffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 2, 5 => 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0aaaa0000aaaa0000aa000000aa000000cccc3333cccc3333cccc3333cccc3333ffffffffaaaaaaaaaaaaaaaaaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 2, 6 => 0xfaf00000f0f00000faf00000f0f00000ccccc000ccccc000ccccc000ccccc000fff0f0f0fff0f0f0fff0f0f0fff0f0f0cccc8888cccc0000cccc8888cccc0000fff00000fff00000ff000000ff000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0333333333333333333ff33ff33ff33ff1515ffff1515ffff1515ffff1515ffff
  | 2, 7 => 0xeeeecccceeeeccccaaaa0000aaaa0000ffff0000aaaa0000aaaa0000aaaa0000fff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000f0f0f0f0000000003030f0f03030f0f03030f0f03030f0f0fff0ff00fff0ff00fff0ff00fff0ff00f0f0c000f0f0c000f0f0c000f0f0c000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
  | 2, 8 => 0xeeee0000eeee0000aaaa0000aaaa0000aaff00ffaaff00ffaaff00ffaaff00fff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff000f000f000f000ff00ff00ff00ff00aaaaaaaaaaaaaaaa5555555555555555000fffff000fffff000fffff000fffffc0c0c0c0c0c0c0c0c000c000c000c000
  | 2, 9 => 0xffccccccffccccccffccccccffcccccccc000000cc000000cc000000cc000000ffffffffffff0000ffffffff00000000ff005500ff005500ff005500ff0055005555aaaa5555aaaa5555aaaa5555aaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000
  | 2, 10 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0505ffff0505ffff0505ffff0505ffff55557777555577775555777755557777aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa000f0f00000f0f00000f0f00000f0f0000aaa0aa00aaa0aa00aaa0aa00aaa0aa00fafaaaaaf0f00000fafaaaaaf0f00000
  | 2, 11 => 0xeeeeeeeeeeeeeeee000000000000000000ff000000ff000000ff000000ff0000fafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaaaaaa000000000000333333333333ffff333333333333ffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00550000005500000055000000550000001111ffff1111ffff1111ffff1111ffff
  | 2, 12 => 0xfffffffffcfcfcfc000000000000000055ff000055ff000055ff000055ff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccccccccccc00cccccccccccccc00aaaa0000aa000000aaaa0000aa000000e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c0aaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f000f0f00000f0f0f000f0f00000
  | 2, 13 => 0xff00f000ff00f000ff000000ff000000aaaaaa00aaaaaa00aaaa0000aaaa00003f3f00003f3f00003f3f00003f3f00000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccc00cccc0000cccccc00cccc0000cccccccccccccccc3333333333333333aa00aa00aa00aa00aa000000aa000000
  | 2, 14 => 0x99999999999999999999999999999999e000e000e000e000e000e000e000e000fafaf0f0f0f0f0f0fafaf0f0f0f0f0f00f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f000f000f000f000ff00ffffff00ffffff00ffffff00fffff0f0f000f0f0f000f0f00000f0f00000
  | 2, 15 => 0x5500ff005500ff005500ff005500ff00ffffffffff00ff00ff00ff00ff00ff00cccccccccccccccccc88cc88cc88cc88cccccccc33333333cccccccc33333333aaaaa0a0aaaa0000aaaaa0a0aaaa0000fffffffff000f000fffffffff000f000ffccffccffccffccff00ff00ff00ff00aaaaaaaaa000a000aaaaaaaaa000a000
  | 3, 0 => 0xeeeecccccccccccceeeeccccccccccccf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8000000000f0f0f0fffffffffffffffff55555555555555555555ffff5555ffff00ffff0000ffff0000ffff0000ffff000000ffff0f0fffff0000ffff0f0fffffffff0000ffcc0000ff000000ff000000
  | 3, 1 => 0xffffffff0000000000000000ffffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000fffff0f00000000055555f5f55555f5f55555f5f55555f5faaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0ffff0000ffff0000ffff000000000000aaaa8888aaaa8888aaaa0000aaaa0000cccccc00cccccc00cccc0000cccc0000
  | 3, 2 => 0xa000a000a000a000a000a000a000a000f0f08080f0f08080f0f08080f0f08080ffffffffc0c0c0c0c0c0c0c0c0c0c0c0ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffaa0000ffaa0000ffaa0000ffaa0000fafaaaaafafaaaaafafaaaaafafaaaaa
  | 3, 3 => 0xffff0000ffffffff0000ffff0000ccc0ccc0ccc0ccc0cc00cc00cc00cc00fffffffffffffffff000f000f000f0005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5feeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00f000ff00f000ff00aa00ff00aa00ff000000ff000000f0f0f0f0f0f0f0f0c000c000c000c000
  | 3, 4 => 0x555555555555ffff555555555555ffffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaa5555aaaa5555aaaa5555aaaa55550f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fc0c0ffffc0c0ffffc0c0ffffc0c0fffffffffffff0f0f0f0ffffffff00000000f0f0a0a0f0f0a0a0f0f00000f0f00000ccccc0c0cccc0000ccccc0c0cccc0000
  | 3, 5 => 0xffffcc00ffffcc00ffffcc00ffffcc00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfcccccccc11ff11ff11ff11ff11ff11ff11ff11ffaa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ffaaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 3, 6 => 0x44444444444444444444444444444444ffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffff0000ffff00000000000000000000ffff0000ffff00000000ff000000ff000000ff000000ff00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaa0aaa0aa00aa00aaa0aaa0aa00aa00
  | 3, 7 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ffffffff0000ffffdddddddddddddddddddddddddddddddd
  | 3, 8 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffaa00aa00aa00aa00aa00aa00f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f555505550555055505550555055505550ffffffffffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000033333333333300003333333333330000ffffffffaaaaaaaaffffffff00000000
  | 3, 9 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccff00ff00ff00ff00ffff00ff00cc00cc00ff00ff00cc00cc00f0f0fff0f0f0fff0f0f0fff0f0f0fff00f0f0f0f0f0f0f0fffffffffffffffff
  | 3, 10 => 0xa0a0a0a0a0a0a0a00000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffccff00ffccff00ffccff00ffccff00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00
  | 3, 11 => 0xffffffff0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffffffffffffffffffffff00ff0fff00ff0fff00ff0fff00ff0ffff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000ccccfaf0faf0faf0faf0faf0faf0faf0faf0aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 3, 12 => 0xffff0505ffff0505ffff0505ffff05050f000f000f000f000f000f000f000f00ffffffff00000000ffffffff555555550c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0caa00ff00aa00ff00aa00ff00aa00ff000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00
  | 3, 13 => 0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccffffffffffffffffcc00cc00cc00cc00
  | 3, 14 => 0x555555555555555555ff55ff55ff55ffffffccccffffccccffffccccffffccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0f000f000f000f0000000000000000000ffffffffcccc0000ffffffffcccc0000aaaaaaaaaa88aa88aaaaaaaaaa88aa88ff00ff00ff00ff00ff00cc00ff00cc00000000000000000000ff00ff00ff00ff
  | 3, 15 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0ccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000f0f00000f0f00000f0f00000f0f0
  | 4, 0 => 0xf0f05050f0f05050f0f05050f0f05050aa00aa00aa00aa00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa0000000000cfcfcfcfcfcfcfcfccccccccccccccccffaaffaaff00ff00ffaaffaaff00ff00d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5aaaaaaaaaaaaaaaaaa00aa000000000055554444555544445555444455554444
  | 4, 1 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0dddddddddddddddd555555555555555533333030333330303333303033333030f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 4, 2 => 0xff00ffccff00ffccff00ffccff00ffcc0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f111111111111111111111111111111115555555550505050555555555050505000ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 4, 3 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceeccffffaaaaffff0000ffffaaaaffff00001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffffffafafafa000000000000000033333333333333333030303030303030ff00ff00ff00ff00f000f000f000f000aa00aaaaaa00aaaaaa00aaaaaa00aaaa
  | 4, 4 => 0x5555555555ff55ff5555555555ff55ffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa05555555555555555550055005500550055555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaa000055550000555500005555000055550000ffff0000ffff0000000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 4, 5 => 0x3030303030303030303030303030303f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffff00aa00ff000000ff00aa00ff000000ff0fff0fff0fff0fff0fff0fff0fff0fc0c0ccccc0c0ccccc0c0ccccc0c0ccccfffff0f0fffff0f0ffff0000ffff0000
  | 4, 6 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff050505050f0f0f0f050505050f0f0f0fffccffccffccffcc00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f000005ff05ff05ff05ff05ff05ff05ff05ff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f0
  | 4, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffaa00ffffaa00ffffaa00ffffaa00cccceeeecccceeeecccceeeecccceeeeffffffff0000ffffffffffff0000fffff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 4, 8 => 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affffffffffffffffcccc0000cccc0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa000000000000000000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f
  | 4, 9 => 0x555555555555555555555555000000000000ffff0000ffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffffc0c0c0c0c0c0c0c0
  | 4, 10 => 0xff00ff00ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a00000333300003333000033330000333300000000000000000000ffff0000ffffffffc0c0ffffc0c0ffffc0c0ffffc0c0ccccffffccccffffccccccccccccccccffff1111ffff1111ffff1111ffff111115151515151515151515151515151515
  | 4, 11 => 0xffff8888ffff8888ffff8888ffff8888ffff0000ffff0000cccc0000cccc0000f0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffccffccff00ff00ff00ff00aaaa8800aaaa8800aaaa8800aaaa8800
  | 4, 12 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0aaaaafafaaaaafafaaaaafafaaaaafafffffffffffffffff0000ffff0000fffffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaaaaaaaaaaa0000aaaaaaaa00000000ffffffff0f0f0f0fffffffff0f0f0f0fffee0000ffee0000ffee0000ffee0000
  | 4, 13 => 0xffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffffff00000000aaaaaaaacfcfcccccfcfcccccfcfcccccfcfccccffff0000ffff0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaa
  | 4, 14 => 0xffffffffeeeeeeee0000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdaaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0aaaaaaaaaa00aa00aa00aa00aa00aa00
  | 4, 15 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ffaaff00ffaaff00ffaaff00ffaaff55ff55ff55ff55ff55ff55ff55ff55f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ee00ee00ee00ee00aa00aa00aa00aa00ffffffff0000ffff0000ffff0000fffffffff000fffff000fffff000fffff00055775577557755775577557755775577
  | 5, 0 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff11ff11ff11ff11ff11ff11ff11ff11ffff0000eeee0000ffff0000eeee0000
  | 5, 1 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 5, 2 => 0x33333333333333333333000033330000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c05555555555550000555555555555000000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f00
  | 5, 3 => 0xfcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ff00ee00ff00ee00ff00ee00ff00ee00ffff0000ff000000ffff0000ff00000033333333333333333300330033003300333322223333222233332222333322220000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0
  | 5, 4 => 0x1111111133333333111111113333333300000000ffff000000000000ffff0000ffffffffaa00aa00ffffffffaa00aa00aa00aa0000000000aa00aa0000000000ffffffff555555555555555555555555ffffffffffffffffffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000
  | 5, 5 => 0xafafafafafafafafafafafafafafafafccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0ff0fff0fff0fff0fff00ff00ff00ff00ffffccccffffccccffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffffff00ff00ff00ff00ff00ff00ff
  | 5, 6 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccffff0000ffff0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffcecececececececececececececececeffffffffffffaaaa0000000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
  | 5, 7 => 0xff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaf
  | 5, 8 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaaeecceecceecceeccaa00aa00aa00aa00ff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0000000000000ffff000000000000ffffc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
  | 5, 9 => 0xffffffffffffffff000000000f0f0f0fffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000faaafaaafaaafaaafaaafaaafaaafaaa000000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c00000f0f0c0c0f0f0c0c0f0f00000f0f00000
  | 5, 10 => 0xf0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffff0fff00000000000000000ffffffffffffffff00ff00ff00ff00ffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000ff000000ff000000ff00ff00ff00ff00ff000f00ff000f00ff000f00ff000f000000000000000000ff00ff00ff00ff00
  | 5, 11 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00ffffffffaaaaaaaa00000000000000000000aaaa0000aaaa0000aaaa0000aaaaececececececececececececececececaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 5, 12 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff00000f0f0f0f0f0f0f0f0000000000000000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555555ff555555ff555555ff555555ff00330033003300330033003300330033
  | 5, 13 => 0xccffccffccccccccccffccffcccccccceecceecccccccccceecceeccccccccccaafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcf0000eeee0000eeee0000eeee0000eeeeffffff00ffffff00ff00ff00ff00ff00ffff0033ffff0033ffff0033ffff0033aaaafafaaaaafafaaaaafafaaaaafafa
  | 5, 14 => 0x555555555555555555555555ffffffff55445544554455445544554455445544ccccddddccccddddccccddddccccddddaaaa8888aaaa0000aaaa8888aaaa0000000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000f
  | 5, 15 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfff0fff0fff0fff0ff00ff00ff00ff0000000000555555550000000055555555fcfcfcfcfcfcfcfc0000000000000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 6, 0 => 0x3300330033003300ff00ff00ff00fffefe0000fefe0000fefe0000fefe0000ffffff00ffffff000000000000000000ff008800ff008800ff008800ff008800cc88cc88cc88cc88cc88cc88cc88cc88ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff
  | 6, 1 => 0xffcc0000ffcc0000ffcc0000ffccaaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff33ff00ff33ff00ff33ff00ff330e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ec0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0
  | 6, 2 => 0xffffffffffccffcc0000000000000000ffffff00ffffff00ffff0000ffff000055555555555555555555555500000000ffff00ffffff0000ffff00ffffff0000aaaaaa00aaaa0000aaaaaa00aaaa00000f0f0f0f000000000f0f0f0f00000000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000
  | 6, 3 => 0xffff0000ffcc0000ffff0000ffcc0000f0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c050505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000eecceecceecceeccccccccccccccccccff00ff00ff00aa00ff00ff00ff00aa00
  | 6, 4 => 0xff00ff00ff00ff00cc00cc00cc00cc0000000000000000000f0f0f0f0f0f0f0fff88ff88ff88ff88ff88ff88ff88ff88cccc4444cccc4444cccc4444cccc4444afafafaf0f0f0f0fafafafaf0f0f0f0ffaf0faf0f0f0f0f0faf0faf0f0f0f0f000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 6, 5 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff00aaaaaaaaaa00aa00aaaaaaaa00000000ff00ff00ff00ff00ff00ff00ff000000aa88aa88aa00aa00aa88aa88aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa0000000000ff00ff00ff000000ff00ff00ff0000
  | 6, 6 => 0x333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaa00aaaaaa00aa00aa00aa00aa005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 6, 7 => 0xff00ff0000000000ff00ff00ee00ee00ee00ee00ee00ee00ee00eef0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffff00000000aa00aa0000000000555f555f555f555f555f555f555f555f00ff00cc00ff00cc00ff00cc00ff00ccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 6, 8 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffffffffffffffffaaffaaffaaffaafcccfcccfcccfcccfcccfcccfcccfccc00000000333333333333333333333333ff00ff00fa00fa00ff00ff00fa00fa00ff00ff00ff00ff00fa00fa00fa00fa00
  | 6, 9 => 0x55005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000033303330333033303330333033303330ffffffffffffcccc0000000000000000
  | 6, 10 => 0xff00ff00ff0fff0fff00ff00ff0fff0ffffffffffffffffffffff0f0fffff0f00000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccfcccfcccfcccfcccfcccfcccfcccfffffccccffff0000ffffccccffff0000ffff0000ffff0000aaaa0000aaaa0000
  | 6, 11 => 0x55555500555555005555550055555500ff00cc00ff000000ff00cc00ff000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f33333333303030303333333330303030f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c000aa00aa00aa00aa00aa00aa00aa00aa
  | 6, 12 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccffffccccccccccccffffccccccccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000
  | 6, 13 => 0xffaaffaaffaaffaa0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa8888888888888888
  | 6, 14 => 0xffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffccffccff00ff00ffccffccff00ff00
  | 6, 15 => 0x22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaa
  | 7, 0 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefefffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffcc
  | 7, 1 => 0x33333333000000003333333300000000ffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa
  | 7, 2 => 0xffffffffffffffffffffccccffffccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa33333333333333330000000000000000ff00ff00aa00aa00ff00ff00aa00aa00
  | 7, 3 => 0xfffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 7, 4 => 0xffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffff8888888888888888fafafafafafafafaaaaaaaaaaaaaaaaa33003300330033003300330033003300
  | 7, 5 => 0xcccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00
  | 7, 6 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffcccccccccc
  | 7, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x60880b084005000060240b040005000060242007c0050000307802074005000060080102c00500006070040400050000606c1a04000500006030070641850180c02c100000f60000605c16054005000060501304800501809044100000f6000060380d010005000060300b028005000060240801c0050000600405010005
  | 5, 0, 1 => 0x60c00b084005000060082f0400050000605c0b054005000060b8110400050002d05c0b064185000060b0040ac0050182a044100000f6000060782901c0050000605c0b0842850000305c0209c00500006008260100050000605c0b084185000060080101c00500006008250400050000605c2401000500c0c02c19000236
  | 5, 0, 2 => 0x60d416064005000060d0050cc0050000605c2401c0050182a01010000236000060c80b064005000060780d01c285000060300b0c40050180c02c1000023600c1702c21000236000060c02701c005000060380d01c0050000602408010005000060a80b0400050000605c2701c2850181702c10000236000060040501c005
  | 5, 0, 3 => 0x60300b0642850181702c100000f6000060300b06418500003030020f4005000060f03b0e8005000060e4110400050180c02c38000236000060082601c0050000600801010005000060dc36010005
  | 6, 0, 0 => 0x60781b130190018000181e0c0070640060180c0100b0640008dc0012c0605c1b0844a6000490b41702c1900180603002010480400070000603002010470018000181e05c460c40060001706c11084450018000184406c040e00060000605c43010210018000b44206c040644160000603002010400018000180c06c110fc006000060dc35010190018000183e06c110e0006
  | 6, 0, 1 => 0x616c02010380018000181e05c071680060000603002010590018000180c1600415c0060001715802010210018000181702c211540060181e05c070400003dc000180e150040640060005306c3b06445001800018170dc460640060000614851010210018000180c0083d02c0060005005c020104f0018000180c138040640060000606c250e04d0018000180c00807040006
  | 6, 0, 2 => 0x60f81b010191a1800018170080419c0060000c06c19128450018000181706c660840060000606c11084650018000181e05c07190006000631881b044190018000180c044211540060180c024110640003dc0001861008040640060000605c02044470018000180c06c600cc0060000617c1b010380018000180c178040640060000605c27174040018000180c17004064416
  | 6, 0, 3 => 0xe05c73010190a18000180c044720640060004b0301b044191158000181e034070000f60004b0180c06c710658000180c06c70064006018170a8040840008dc000181e010381bc006000061b8091b419001800018170dc040e00060000605c1b0446c0018000186b008040e0006000061a802010190018000180e05c0716400600006078390443800180005c02010191a4006
  | 6, 0, 4 => 0x60305c010380018000180c1e81106400600017008041e4450018000181706c0b11c0060000616c02010191e18000180c06c11100006000061dc020102100180012c0605c0201c2160000605c37058190018000180e05c07054006000060301106475001800018171d804084006000060780c01c190a180005c04084751140060000605c2701c120018000180c06c111d0006
  | 6, 0, 5 => 0x605c02010820018000181e010192040060005005c1b0444f0018000180c008382000060180c008040400008dc00018170087f0840060000605c1b1f8210018000181e0c07d01c006000060787c01c380018000183e1e8040640060180c06c1112010001c000180c06c1111c0060000605c370101900180012c060781b0340760000605c020107b0018000186b00804064006
  | 6, 0, 6 => 0x605c1b044670018000180c0080b0e0006000870181e034040018000180c008192180060000616c02010192158000180c17004064006000060c802010190018000180c01c19000236000060788401c190018000180c00883064006000060301b044590018000180c06c1a064006000171581b0442100180001817044101540060000c00807064450018000180c008040c4006
  | 6, 0, 7 => 0x62301b010191058001b80901019114006000060301b01c191058000181e06c25040006000060300222c19001800018170083f2000060001e2281b010190018000181e0c0192240060000605c02010211058000180c00819200006000060381701c310018000180c160110640060181e05c0b0e00003dc0605c02010381200070000603088044190018060782a010100000f7
  | 6, 0, 8 => 0x607807064950018000180c010591d40060000616c1b044191e180001817008940840060000624c020102121580003002010211140060000605c0202c3f0018000181e06c920e00060004b0180c06c91065800018020103f240006000060300202c190018000180c07004064006000060301b0101923d8000181e06c0101c0060004b0188e05c070658060302a01c190008d7
  | 6, 0, 9 => 0x623043010190018000181e06c2601000600003030020101900180005c020442111400600006008340101900180001817008710840060009905c02010380018000181e0b8040400060000603807064900018000181701019260006000060303c04419001800018171440411c0060000610802010210018000181e06c2525c0060000605c0209c040018000181706c11258006
  | 6, 0, 10 => 0x605c60014330018000181706c602840060000605ca0044210018000181706c9f084006000060309e0441903d800018170080407c006000060c81b044190018000183e06c382000060001e06c250e0450018000180c06c9d064006000060c81b270190018000180c06c040844160000605c1b26c330018000b41706c9a064416000060301b044310018000181e05c07164286
  | 6, 0, 11 => 0x61ac0406475001800018a9008a80640060000604419154650018000181e01c3829c006000060301b250210018000180c0240b0640060000603058010590018000b41700804064416000060781b298380018000181709c07154006000060781b010a500180001817008040840060004b018a406c110658000180c008a30640060000605c1b04421105800018a215004048006
  | 6, 0, 12 => 0x49030b00101900180012c060301b2681960000c06c11084450018000181706c112bc006000060301b1c4210018000181706cae0840060000617c02010190018000185306c3b0e8006000062b402010190018000181700847200006000062b0020101900180005c02010101140060001706c0b084450018000181706cab084006000060301b2a8190018000180c06c27010006
  | 6, 0, 13 => 0x62901b044960018001242d05c07064006000060301b2d8190018000180c1709a0640060181e030070400003dc00018170080b11c006000061081b044210018000180201047240006000060301b064b500180001802010b424000600006030b30645500180005cb2008040640060004b0180c008040e18000189306c1108485600006078390e0800018000181e05c042c4006
  | 6, 0, 14 => 0x6044211549000180012c06030020101960000603002010be0018000181b180332400060000603002010bd0018000180c064801d4006000060781b010bc0018000180901c381340060000605c02010bb2e98000181e05c070c42860000606c340441900180001802010101940060000605c02010b90018000181e0345d0100060000606c04064b8001800018a406c112dc006
  | 6, 0, 15 => 0x60300b064750018000181706c9c0840060001e1581b094380018000180c06c1306400600006078c40d8040018000180c178110640060000614c1b0ec380018000b40c06c04064416000060300230c1900180012c0605c020103f6000060300204459001800018c2024040640060000605c1b0441f0018000181e3040706400600006078c001c190018000181706cbf084006
  | 6, 1, 0 => 0x60787a0ecbe00180001817328110840060000605c0201cc90018000181706c04064c860000629002010210018000181e31c070e0006000060301b080190018000b41706c110644160004b0180e05c070658002a40201019114006000060301b0e04a00180001817010c60840060181e024110e00003dc00018c5024040640060000605c1b044210018000181e03407048006
  | 6, 1, 1 => 0x606c3b064d10018003400c00804064cf60004b0180c06c110e18000180c144110640060000605c1b26cce0018000180c0dc04064006000171440408445001800018170e4110840060000603002010b70018000180c008041ec0060000605c02010cd001800018ad06c110640060001706c11040450018000181e01c1924028600006330020ec210018000181b0441932c006
  | 6, 1, 2 => 0x4b0183e06c040e18000180c044101540060000605c02010d600180005ca2010121140060000606c1111c900018000180c00819354006000062a41b010191058000181701c311340060000605c5d044210018003500c0080434c0060000617c2c010190018000180c06c1912800600006030d2010190018000181b044b4240006000060301b02c590018000180c16019200006
  | 6, 1, 3 => 0x201019194450018000180c06cdf06400600006030de044190018000181706c112ecba6000060781701cdd00180001817044dc084006000db05c0236821001800018170dc110640060000605c1b084d90018000181e05c72064d860000606c11040650018000181735c112dc0060000605c1b044b900180001817008112dc006000060f81b068380018000186b00811064006
  | 6, 1, 4 => 0x60305c044190018000181e06c2f0400060000605ca2010e20018000183e06c042f8006000060300201c380018000181e0c0071640060000605c04084750018000181e05ce101c0060004b0180c06c110658000180c06c112f8006000060301b044bd00180021c171cc110840060000605c02268210018000180c28c191d4006000060781b010e000180026417010191d4006
  | 6, 1, 5 => 0x1e0c073010190a18000181b01019194416000062301b27c190018000185f06c040ac00600017008212004500180001817288040c4006000060301b0101906180012c0605c0201047600006030040645510580001817008041e40060000605c21128550018000180c00804394006000060781b068380018000180e0c8070640060000605c02390210018000180c0080438c006
  | 6, 1, 6 => 0x605c0201c3f00180012c0605c1b180336000060501b04c190018000186e024040e00060000623002010190018000180c008070640060000605c023982100180012c06078390103860000603002284190018000180c008042bc006000060300209419001800018a406c110840060000605cc4044210018000183e070040e0006000060780901c100018000785606c25064856
  | 6, 1, 7 => 0x63a009010380018003500c06c1134c0060000605ce7010210018000181702c210002360000617c1b010590018003400c06c11064cf6000db0181706c270018000181709c050100060000624c020101000180005c0202c21114006000060301b044b70018000180c06c111ec0060000201021240450018000181706c113340060004b01817044211558000181e0080d010006
  | 6, 1, 8 => 0x1706c2701c450018000180c1c4191540060000603004064ee001800018ed0080406400600006078020740b0018000181e0240725c00600006008ec0102100180012c060300406475600006078eb06c040658000181e070040e0006000870181702c210018000183401404064006000063a80201021001800078173a4040640060181b0a80404000235c000180c06c9a084006
  | 6, 1, 9 => 0x63d80201c190018003d4f4008040840060001e024070e045001800018f3008040400060000605c370105900180001817008f2084006000061ac02010590018000181706c471280060001b04419194450018000180c3c4070640060000605cf00102108d8003bc060301b01019600006030020101f0018000181b1c419194006000061b809010190018000301106455114006
  | 6, 1, 10 => 0x605c023ec07001800018fa06c040648d6000060301b044e50018000180c06c1138c0060000605c05010210018000183e06c250e00060000603002010210018000181706c603e4006000060780d01c550018000180c008f80640060180c008040e00008dc000180c3dc040640060009905c020103f001800018e802404064006000060783001c310018002640c00804064006
  | 6, 1, 11 => 0x4b0180c160040658000181b09c042400060000605cd7044210018000181700811084006000060301b044af0018000181b25021240006000060305c010590018060302a044190000f70009905c0204419001800018170dc040540060000c008040404500180001817008213f40060000605c3c0102100180012c0605c1b044476000060f81b01c3800180001802010193f0006
  | 6, 1, 12 => 0x606c040e1010018000181e0240b0e00060000624c1b0441000180001802010194000060000614c020ec1900180006c1108490114006000060301b3fc190018000181b180360cc0060000606c0d01c4d0018000181b3f811084006000062301b04419001800030b2008040640060000603002164800018000180c0087d01c0060000603002080190018000180e05c07084006
  | 6, 1, 13 => 0x607839094380018000180c0081912800600006079090ec380018000181e05c07420006000060300202c59001800018a206c360100060000605c0241d060018000181b3b0110840060000607905010190018000181700904084006000063a81b04421001800018170080711c0060000617c1b011030018000181700821408006000060301b010101058000180c008042e4006
  | 6, 1, 14 => 0x605c02010100018000181706c0b084006000063cc1b04410001800018170dc040c40060000605c02438210018000180c06c04434006000060307e0645500180001817010791d4006000060302e0441900180005c1b18004430006000060783901c380018000186e0240442c0060000603002064890018000781701c311140060000607817174f90018000186b00804428006
  | 6, 1, 15 => 0x607836174330018004481e05c0734c0060000606c600d0330018000181700804444006000061501b180040018000180c02c19388006000060301b0442100180012c06030020441960001e05c1b011100018000180c06d0f064006000060782e0103800180012c1700804084456000990301b044190018003d4f406c110840060004903073010190018000180e05c7d010006
  | 6, 2, 0 => 0x1817008040400003dc000180c0080445c0060000616c1b010102358000180c0080406418600006031160101900180001802011151940060000c06c11040450018000181706c0801c0060000605c37064800018060301b01c100008d70000605c51450210018000180c06c710400060000605c1b2b8100018000186b00819200006000060780944c070018000180c01c191d4006
  | 6, 2, 1 => 0x60305c0648000180007817174044300060001e1580901c190018000183701019240006000061ac0202c190018000180c1609d064006000062a40201038001800030b206c1106400600006050020102100180001817144940840060000605c4e010210018000180c02c190000f60009905c020105900180605c0402c21000237000060781702c310018000180c00918064006
  | 6, 2, 2 => 0x603002010190a180012c0605c1b09c046000060305801c1900180001817008042ed1b6000060300408475001800018a9008040640060000607817468190a180012c0605c1b2502160000607854174040018000301b010191144160001706c211284500180012c060301b02c196000060301b044b90018000180c4640b06400601817024110840003dc00018a404419154006
  | 6, 2, 3 => 0x605c11084750018000181714404084006000870181709c070018000180201038194006000060781701c210a18000180c008044751b60001e05c074301200180001817044720840060004b05c1b044211158000180c008041e40060000606c9a064650018000180c0091c0640060000605c1b1c0210018000181706c110400060181e030070e00003dc000180c26819154006
  | 6, 2, 4 => 0x605c02044790018000181e150070480060000605ca2010120018000191f05c0706400600006030020bc19001800018c505c07064006000060381701c190a1800018171e8110840060004b0181e05c0716980012c06030020105960000607854284120018000181b09c0101c006000060780901d1e0018000181706c114440060004b0181e0c0070658000180e05ce6064006
  | 6, 2, 5 => 0x605c02494190018000181b044b72400060001700807084450018000180c06c114900060000600804064650018000181e48c040e00060000614c7a0ec1900180036c060781b03400600006031220101900180605c1b044100000f7000060301b0451700180005c020101948400600006079200103800180605c0c02c190002370000c06c71064450018000181b04515194006
  | 6, 2, 6 => 0x4b0185f06c040658000b417170040644160000614c1b0ec5900180000c0c0080b0640060000607802094380018000781b03407114006000060301b011281058000180c00804028006000060302a02c1900180026417170040640060000605c1b30c210018000180c16004084006001270181706c270018000181e06c364980060000605c0209c0b0018000181706c1a084006
  | 6, 2, 7 => 0x6078094bc380018000180c06c110642860000605c020112e0018000181706d2d064006000060301b1644a0018000180c008044b00060000605d2b044e2001800018170088b0840060000605c020848000180001817160110840060000605c88044210018000192a008040400060000605c040407500180001817008044a40060009905c02064800018000181700821218006
  | 6, 2, 8 => 0x6030bf06455001800018170080b0840060000600804084900018000181b044381940060000605c1c010210018000180c06c114751b60004b018170dc04065800018174c811084006000060301b044790018000181e06c384c40060004b0186b00804065800264170080b06400600006030110e05500180026402010192400060000605c1b011300018000186e02411064006
  | 6, 2, 9 => 0x60301b268100018000181e06c2f0e00060009905c1b2a0192358000180c06d34064006000064cc1b010380018000181739c0404000600006030110645500180012c060305c0101960000605c050442100180012c060301b0445960000606c27034040018000180c06d250640060000603002044210018000180c0090f064006000060f8040e0550018000300201019430006
  | 6, 2, 10 => 0x60300201c590018000180c4e404064006000060781701c1500180001817278110840f6000060313804419001800018a9010191d4006000060f80901c190018000181e024070e00060000605d370103800180012c06030020648060000605ce801012001800018530f03b064006000060301b4d819001800019350a8110640060000606c110646500180000c1700804084006
  | 6, 2, 11 => 0x6030021b419001800018170240b0840060000605c1b0452e0018000180c06c114b00060000605c600cc550018000180c00804040006000060301b02c2100180001817008a30840060004b0180c0080b065800038174f004064006000060301b0653b0018000181e05ce60642860000605c27174070018000192a06c11040006000064e82a010210018000180c06cb3064006
  | 6, 2, 12 => 0x602404065410018002901b044191140060000607884118190018000181e06d400e00060000c06c110650c0018000186e024041640060000605c020441000180001817008044fc0060000606c1108490001800264a906c040648d60000605c022a03f00180001817008044f8006000064f4090442100180012c0605c1b044b7600006030022a019001800018170dc04048006
  | 6, 2, 13 => 0x605c1b2d82100180001817514040640060000606c042d0650018005101706c040640060000600804334900018000181e50c070640060000607817284310018000180c0080425c006000060300b064120018000181e0c0070840060000605cb3084550018000181e05c1b0114260180c008040400003dc00124172c00408400600006010191d4650018000183901038134006
  | 6, 2, 14 => 0x605c020114600180012c0605c020102160001700804084690018000181e0a8070400060000605c212007500180003002010381140060000605c3701c19001800018c0008040640060004b26417008040658000301b26819114006000061ac0201c190018000181709c04048006000060383001c190018000180e024040e00060000607839500380018000181e05c070c4006
  | 6, 2, 15 => 0x60305c01c190018000185f06c0408400600006010211d4900018000181706c13084006000062a4020103f00180001817008792000060000605c070644d0a180001817178110840060004b0181e06c0d0118000181706c0b0400060000603002524195218000181706c2007c0060000605c020103a00180001817008c30840060000605c02011470018000181704447154006
  | 6, 3, 0 => 0x6008041e4900018000183e06c04040006000062a4020441900180005c020103f11400600006078090e0890018000180c144040840060000605c1b080210018000181e0240742c006000060305c2a8190018000180c06c040e04160000c008040644500180021c060780d01c006000061600406465001800124060300b0640060000605c0b084750018000180c06c11040006
  | 6, 3, 1 => 0x60301b044970018000181706c211280060180c06c110400003dc003401700804084cf60000e05c07064450018000181714411084006000060782202c19001800018170dc0408400600006030a2010120018000186b00804084006000061b82a010190018000186b008f8064006000061481b250210018000181706c114f8006000060781752812001800018170080b1e4006
  | 6, 3, 2 => 0x605c0209c070018000181737811084006000060f81b010970018000181728811048006000061b809064800018000194f0094e0640060014d0301b0101933d8000180c06c9a4a0006000060301b011470018000194c00804064006000060781b0040400180049c060781b0340060000606c11334900018000181706c0452c006000060301b010191058000181700821354006
  | 6, 3, 3 => 0x600836010210018000180c010101d40060000605ca3084750018000181706c1155400600006030020112900180001802044191940060000605c02011540018000301b044381140060000603002011530018000180c04419548006000060301b1c4380018000181e025180e0006000060305c010210018000180c008045440060000603150010190018000181706cdf084006
  | 6, 3, 4 => 0x605c5c044210018000181e05c312240060004b0185306c3b0658000185306c3b2f8006000060300255c330018000f81b010381140060000605c1b0443a0018000180c008212000060000605c04049560018000181e06c2601c0060000605c1b045460018000181e0e4040400060000616c1b0103823580012c0605c1b0442160181e05c0b0e00008dc0005c1b044211a4006
  | 6, 3, 5 => 0x4b0180c06c1912980001817008250840060009905c0201c190018000181700804570006000060300202c210018000180c06c1956c0060000c06c11064450018000181e02407568006000060782a02c380018000180c008045640060000603043010190018000181706c33560006000060381702c190018000180c008044a00060000600809010100018000181e06c36284006
  | 6, 3, 6 => 0x606c0b064650018000180c58004064006000170080411c450018000186b06c110840060001e05c1b0110c57d8000180201021578006000062a402010590018001580c00804064006000060300b064550018000181e0c007064286000060315d0441200180001817008070840060000607809010380a18000181e0e40425c0060000605c02284210018000185f48c04064006
  | 6, 3, 7 => 0x65301b0441900180000c1e05c020f40060004b01817010211d5800018170242701c0060001e0e4040e0450018000181709c041540060000605c021f81900180001822008040840060000607817588380018000180c160040400060000605c02011610018003401706c11084cf60000605c94084550018000180c06c2701c006000060081108490001800018020103b040006
  | 6, 3, 8 => 0x607817594190018002641700804084006000060301b590190018000181b0d8110840060180c0a8040640008dc000181e0345d01c0060000605c02011630018000180c06c114a40060000605c02040800018000180c06c1154c0060004b01817008041e5800018173c40708400600006288140101200180005c11084551140060001706c600cc45001800018020114e040006
  | 6, 3, 9 => 0x600804040900018000181b02c21240006000062381701c190018000180c06c114a00060000606c090441000180012c060300201c196000062a402011680018000181e05c07065676000064cc09010190018000180c1d80406400600006008041646500180001817008f8084006000060f81b011530018000180c06c045980060000607817588190018000300406475114006
  | 6, 3, 10 => 0x60301b244190018000180c06c9a06441600006078170116b0018000180c008110400060000605c1b250470018000183001c19134006000060301b5a8190018000181e05c1b065696000560f81b010380018000180c06c115640060001e05c07064450a18000181e05c0b0641860000605c0204c210018000180c0083d0100060000605c0202c10001800018c202407064006
  | 6, 3, 11 => 0x605c020116e001800018a917004064006000060780c01c310018000181e05c072080060004b0186e0240406580005c1b044471140060000606c110855e0018000181706cff084006000560301b044190018000185f010191540060000605c020656d0018000186b008041e40060000605c3755c040018000180c0087f064006000060301b1f8190018000181e05d6c010196
  | 6, 3, 12 => 0x60781b010195cd8000180c5c804064006000065c402010210018000180c00804064416000062a4020648000180001817008043240060000605c020844a0018000180c008044540060000c1600406445001800018a406c110e0006000060783201c19001800018fa008040640060000603170010190018000181731060010006000065bc02010190018000181b0d011084006
  | 6, 3, 13 => 0x605d75044210018000181b04459194006000062a40202c190018000180c06c9a0e00060000605c5108480001800018170f0040e80060000603011164550018002641706c110840060000605c1b045630018000180c06c0b0400060000605c7e08455001800078560e4040e00060000603004065740018000181e05c0b0642860000605c020848900180012c0603002010216
  | 6, 3, 14 => 0x614404084900018000181e05c1b5dc0060000614c1b0ec2100180012c060781b094386000061480201021001800018172881220000600006170040646500180012406030070640060000603002250190018000181b044102400060000605c07084750018000181e0357601c0060000605c0b084e20018000181e06c073800060004b01817008110858000180c06c7115c006
  | 6, 3, 15 => 0x63a802010190018000197900804084006000060301b268190018000181702c210000f60000605c7e064750018000181e05c075e00060000c00811064450018000181e05ce1010006000560f81b01019215800018170091808400600006030021c41900180001802064801940060000605c0201c7900180026417328040648d60000605c02010210618000181745804084006
  | 6, 4, 0 => 0x60301b27c19001800018174640b084006000065f802010210018000181e06c252f80060000605c1b0692e0018000181e06d7d0e00060001e05c1b5f0190018000181e088070640060000605c020117b0018000181e05c0b0280060017a078f401c190018000180c06c211280060000628804048900018000181e0246d0e00060000607923011030018000180c008040e0006
  | 6, 4, 1 => 0x4b0180c06c110858000197106c11084006000066001b010190018000180c06c110644160000605c112dc550018000180e05c070e00060000605c27014070018000180c06cae0e0006000060301b045150018000180c280110640060004b018170080404180001817008045fc0060004b0181706c0b085800018fa06c110640060000607802034070018000180202c19194006
  | 6, 4, 2 => 0x1e15839010192158000301b02c19114006000060082120090001800018170091c0840060000605c023e079001800018170080460c006000060783001c6400180001817008040842860000606c04065820018000180c06c110e80060000605c020103f0018000181e1e83b0e00060180c008040e00003dc000185b008040400060000605c07065810018000180c00804064006
  | 6, 4, 3 => 0x605c1b0404a0018000181b26c3b0e0006000060781701d85001800610060781701c196000060080b084900018000180c00807084006000061481b0442100180005c1b09c04114006000060782a01c380018000180e05c070640060001706c940844500180001817070044b8006000060301b2b8190018000180e05ca10640060181e024040400003dc000186e02407064006
  | 6, 4, 4 => 0x605c2a02c210018000180c170040400060000605c023ec040018000180c06cbf0640060000606c2701c9000180012c062a4020101960000c00804164450018000181e0240d01c006000060780d010550018000180c06c110e00060000606cec044190018000181e05c040658660002d05c02010190618000186e0240407c0060001e0c00706445001800018f600804064006
  | 6, 4, 5 => 0x60301b044190018000181e0246d42c00600006030020110b00180012c0605c510102160000605c02011890018000180c06d88064006000060301b270190018000180c008102000060000606c9b0ec1900180001817009870840060004b0181706c110418000181706c115fc006000061b8090102100180000c170080b084006000060f81b010380018000197e06c11084006
  | 6, 4, 6 => 0x61b8090801900180001817008042d00060005f06c04064450018000194c008041640060004b01817288040498006281700804064cf600006030ca044190018000181706c11084286000060301b010591058000181710c041b00060001e06c360110c0018000181b03404134006000060f839010380018000185b06c110400060000603004318190018000180c0087d010006
  | 6, 4, 7 => 0x62900204419001800018140080406400600006038171f40700180001817008070400060000605c0243c2100180012c0600804064656018170080412010001c000180c0e4110640060004b0180c4880406580005c020110c0840060000605cbf08455001800018170080411c0060000605c020118c0018000181e05c0762c006000060300202c100018000181e0c00b064006
  | 6, 4, 8 => 0x6030113701900180036c0c008da0640060000605c1b4d02100180001817044211540060000615002010210018000198e008040400060009905c02010192358001ac02010191140060018d05c02010190018000181e0e4040e0006000060305d044190018000181706d250840060181e0a8040e00008dc00018a435c1106400600006030040e0750018000181e05c07064186
  | 6, 4, 9 => 0x66440201038001800018170103f1d4006000060780944c040018000180c010191d40060000605c02010150018000180e05c1922400600006078070c4900018000301b044591140060008703073044190018000180c0089a0640060000603190010e2001800018530ec191540060004b01817008212018000180c06c711640060001e05c1b0101963d8000181e05c070e0286
  | 6, 4, 10 => 0x4b018170080b0858000180c00804568006000060781701c190a18000180c160710640060004b01802010212418000181706c214ec00600006030191285500180001837210040640060000605c60174330018000180c06c042d00060000603002390190018000181706cb30840060018a0301b0101933d8000181706c080100060000c17004064450018000180c0080415c006
  | 6, 4, 11 => 0x603002398190018000199406c040640060018a05c1b0441933d800018170086d084006000060781706c0464d8000180c310110640060000605c020116800180026417008a80640060000603058010380018000180c39c040e00060000605c04065920018000180c06c1142c0060000c00819200450018000181b0644a1940060000605c2701c0003d8000180201146240006
  | 6, 4, 12 => 0x18170300b0640003dc0605c1b044480400070000c0080b0644500180005c1b0450c0840060000605c020110a0018000181706c1111c0060004b0180c0441915580012c0605c1b09c076000990301b010192358000181e5c8040e00060000605c1b044b4001800018a900807064006000065301b0445900180001817008a80840060000605ca2174040018000181e05d950640f6
  | 6, 4, 13 => 0x66381b044100018002641706c110648d60001706c112dc450018000181765804084006000870180c02c19001800018171440708400600006030580101900180012c060780901c3860000605c0b084120018000180c39c04064006000060300b0640008d8000180c06c19200416000060501b0441900180605c02010100002370004b0181b044191958000183000804084006
  | 6, 4, 14 => 0x60300204438001800264a9008040640060000605c1b044150018000180c170044a00060004b0180c00804041800030b206c040648d600006030023c81900180021c0605c270100060000605c1b270150018000181e05c070280060000606c2112890001800018172880704800600006030f00101908d800018020a8040400060000605ca2284120018000185406c11084006
  | 6, 4, 15 => 0x60303c010190018000181e05c7d01c286000060301b0455a00180012c0606c110849060000666402010190018000180c0140406400600006030020103f0018000183e008040e00060000605c0252421521800018a900804084006000060301b044570018000199106c110e00060000607804660380018000180201c191940060000605ce8011970018000181b09c01010006
  | 6, 5, 0 => 0x605c020443f0018000180e0300706400600006030d7044190018000181e06d9e0e00060000603002044190018000181e674040e00f60180c06c040400008dc0005c02010211140060000605ca20119c0018001240605c0b08400600006030020119b0018000180c008193f4006000061b804064a700180001817010471d40060000666802010190018000181b04546240006
  | 6, 5, 1 => 0x6008070849000180018c62008040640060000603002065020018000180c06c10128006000060301b2981900180001817280040840060000607817064890a18000180c06c0b0e00060000605c1b01d300018000183006c110840060000607802074040018000181706c604980060004b0181e05c070c58000781b034041140060000667c1706c0406580012c060794301c196
  | 6, 5, 2 => 0x4b0180c06c110418030781702c190002370000605c020106c00180001817044215480060000605c1b4502100180001817540040840060000605c02180330018000180c06da00640060000606c2a044100018000181b09c0d01c006000062901b044590018000180c06c8b0640060000605c1b27c6c0018000180c009040640060000600804084650018000181728813048006
  | 6, 5, 3 => 0x180c06c9a164006000062a41b044210018000181706c046940060000605c04085a40018000180c008041d0006000060783001c3800180012c0c008040644560000605c0268c190018000181e094381540060000614c1b094190018006881e05c07064cf60000605da1010210018000180c06c0b064006
  | 7, 0, 0 => 0x614c1706c040e0007000060780201019578007000d40181700804084007000060781706c043580070000607817278192000f7000060781706c046a0007000060781706c040e0287000060781735c070640070000605c1b52411084007000000181706c270100060000605c02010212400070000607817008070640070000605c1b0241108400700006078171f404048007000060781706c0469c007000060781b698040e0007
  | 7, 0, 1 => 0x607802044192400070000005c1b04421114006000060793d0a8040640070000605c0201021001487000060781b010196ac007000db0781706cda084007000060784206c046a80070004b018172881b0101970001e03004064551140070000605c1b0101111c007000060781b0e080240007000060781706c112dc007000066a41b01019578007000060786b06c11064007000060781706d1c0e00070000605cde01021134007
  | 7, 0, 2 => 0x66bc0c06c040640070000605c1b044210008570004b0181e05c041c81970000605c1b6b8110840070004b0181706c040844d7000d00781706c11064cf7000060781706c046b40070004b0180c06c1106400700006078176b0191540070001e06c0406465114007000066a41b044192400070000607817250191540070000607893010191548570000605c1b010191344170001e06c0706490114007000060781b01031240007
  | 7, 0, 3 => 0x605c1b044196cc0070001706cf20644d114007000060781706c046c8007000060781714404164007000060301b044190480070000605c0c04419154007000060789e010192400f7000060781706c046c40070004b0181e05c04064757000060781706c046c0007000060784201019154007000060781706c9a084007000060782200804064007000000181e0c007064006000060781737804100007000d40781706c1134c007
  | 7, 0, 4 => 0x4b0181e05c7a010197000060793d0241920000700006078171e8042f8007000060781706c04064287000060781706db86dc007000066d80c06c040640070001e05c1106455114007000066d417008a80640070000605c1b04419194007000060781757404388007000060780c06c070e00070004b0181e05c1b010407000066d0170080406400700006078171c419154007000000180c008041640060000607817010193b8007
  | 7, 0, 5 => 0x66e81700807064007000060781706c041e40070000607817574040c4007000060780c06c04394007000060781b06480240007000060781706ce4084007000060780c06c0438c0070000605c3e0101915400700006078170103815400700006078173c407064007001b90781706c040640070000605c02010195480070000614c1706c04064007000ef0181e05c1b0101970001e05c1b01153114007000063301700804084007
  | 7, 0, 6 => 0xf50181706c110840070000605c0201021418007000060781b0d811064007000066d40c06c040648d70001e05c1b0848011400700087078171cd18064007001bd0180c06c040640070000605c6001019154007000870181e150040640070004b0181e05c1b0104770000605c1b6f0191340070000c06c040644d114007000060781706c044751b70000605dbb06c110840070000603002010190840070000607817024070e0007
  | 7, 0, 7 => 0xf5078f406c07064007000060781706c197040070000605c1b0101934400700006078173dc04064007000062a41b008040640070001e05c1b55c33114007001c00781706c0434c007000066d41706c040fc8d70000607809010380000f7000066fc5206c040840070181e0302a010190000f80001e26417008040640070000605c1b25019134007000060781706c046f80070000607817378041640070000624c1b01019134857
  | 7, 0, 8 => 0x60781b010383940070004b0181e05c1b0105970000605d3306c040640070001e05c1b01128114007000060781735c04084007000060781b010e30e0007000060780c06ca10640070000605c1920055134007000060781706c046a8007000060781700804084007000060780c06c042bc007000061081b01019134007000060780c06c250640070000607817008f80640070181e05c0201038000238000067081706c9f064007
  | 7, 0, 9 => 0x60781706c04710007000063081706c07064007000060781706c070fc0070001706c110644d114007000060788c06c040640070000605c0c008040400070000605c0204419084007000065c4de01019134007000060781b02c192400070000605c1b1c419134007000060781706c11394007000060780c06c07064007000060781706c1138c0070000605c7300804084007000060781706ce6084007001c30b41706c044a0007
  | 7, 0, 10 => 0x870181e05c071640070000605c1b14404084007000060381700804064007000060789306c040400070004b0181e06c090103870000607817170041640070000607817024070640070000670817008040640070000605c1b01038134007000060781701019154007000066d41706c110648d7000060798e06c110e0007000060781706c047180070001e06c0408490114007000000185f06c04064006000060781771407164007
  | 7, 0, 11 => 0x605c1b04421240007000d00180c008040640070000605c020103804000700006078ea06c040840070000605dc9010191340070004b0181e05c580101970000603002010110640070004b0181e05c8801019700006010191549013400700006078020a8040e0007000066d81701021154007001c80181e05c9e010197000060781b094190e00070004b0197106c040644d7000060781771c040640070000605c1b0104745c007
  | 7, 0, 12 => 0x87078171cc04064287000060781701c19730007000060781706c0402800700006078174e004064007000060781b04419578007000060781706cff0640070000605ca206c04048007000066d4a90080406400700006078ed06c04064007000d40181706c11084007000060781b0101972c00700006079ca06c040e00070001e05c1b0110c0011b7000060781b3b00408400700006078170085920000700006078170087d01c007
  | 7, 0, 13 => 0x60781773c04064007000060786b06c041640070000605c1b010191340070000606c0201019194007000060780c0b804064007001c30180c06c192000070001e05c1b0110c0e0007000060781773804064007000060781706c04065cd70004b0186e05c1b01019700000018170dc04064006000060300201019154007000066e81700804084007000060781727804064287000066e817008f8064007000000186b00804064006
  | 7, 0, 14 => 0xd00781706c04164cf7000060781701c1974c00700006078170080b164007000060789306c0425c0070001e2640c06c0406400700006078f606c07064007000f5078f406c0408400700006079d206c040e0007000060780201059240007001b505c020101911400700006078f306c04040007000060781701c211540070004b0181e06c040ec3870000605dd101c19134007000060781706c04740007000060781706cf2084007
  | 7, 0, 15 => 0x60780c06c04084007000060781701c19001d770001e05c07064450000f70004b0181e0300201019700006079d601019754007000060781706c59354007000060780c06cf80640070000605c1b180110840070000605c02010190400070000605c1b02c190840070000607971008040640070001e2641706c040fc007000000180c06c111640060000605cca01019134007000060781700819128007000067500c06c11064007
  | 7, 1, 0 => 0x1e05c04164551140070000605c1b3c8197680070000605ca206ca106400700006078177640465c007000060781731157010007000060781706c0443400700006078171f819154007000060781b010193f0007000060301b04419084007000060781706cfb01c0070000605c3901019134007000000180c170040640060000605c1b011d8134007000060785406c040e0007000063301706c11084007000060781700819224007
  | 7, 1, 1 => 0x60781714419200007000060b417010191d4007000060380c06c040640070001706c041004d11400700006079dc05c070640070000603002010190cc007000063305306c3b0640070000605c1b00821200007000067080c06c040640070000605ca206c070640070001e2641706c110640070001e0301b010101140070001e24c1b010381140070000676c1b010191340070000605c1b1800447400700049078171cc04064007
  | 7, 1, 2 => 0x60301b01019768007000060781b0d804164007000060781702c19388007000060781706c1108400700006078171c8070640070004b0781706c070644570004b0181e05c1b0103170004b0181e05c02044197000066d41706c040644170000605c1b01c2113400700006079dd06c04064007000000180c008192000060000605c5d01019134007000060301b0101933c8d70004b0181e50c1b0101970004b0181e05c1b0e0807
  | 7, 1, 3 => 0x60780c06c59200007000060781739019790007000060780c06c7d01c007000060781701c191d4007000060781706c0478c0070000607817010197880070000605c020102111c007000066fc17010211540070000607817784040640070000605c1b1cc11084007000060381702404064007000067800c0101915400700006078170101977c0070000605c1b0109408400700006078170e540064007001de0180c06c04064007
  | 7, 1, 4 => 0x60785306c3b06400700006078171f404154007000060781706c0710000700006078170110b154007000060781706c04065ea7000060781b7a419240007000060781b011e80e0007000060785406c040640070000679c1706c04064007000060781701c19798007000060785200804064007001e50781706c04064007000060381706c9c064007000067801b010191940070000605c0c06c110400070001e030b206c04064007
  | 7, 1, 5 => 0x6078a4010191540070000605c0201021164007000060781b011eb24000700006078174580406400700006078171e8070640070004b0181e06c040e0907000060381706c110640070000605c1b0080b08400700006078510101924000700006078170247d01c007000067081706c110640070000607817378192000070000606c0201021240007000870181e05c070c4007000060781b01019400007000170300201019114007
  | 7, 1, 6 => 0x6078cc0ec1915400700006078177b007064007000066d41706c041648d7000060781706cbd200007000060795d06c36010007000060781706c21408007000060781700918064007000060780c06c042e400700006078170080445c0070001706c041644d114007000000180c0080b064006000060797106cf20640070181e05c09010210000f80001706c04044211140070008705c7301019134007000060781700804064187
  | 7, 1, 7 => 0x60781706c25164007000060786b06c04428007000060780c06c19128007000060781706c6d0e000700006078171609d064007000060781706d07418007000060781706d04084007000060783001007064007000d00180c06c11064007001ed0181e05c1b010197000060797900804064007000060781702c190000f70000605c1b044380400070004b0181e05c1b064807000060781706c0711c007000060781706cbe200007
  | 7, 1, 8 => 0x605c0406475548007000060797e008040640070000605d5d0080408400700006078177bc19200007000060781706c07164007000060301b010380008d7000060781717019200007000060301b04419154007000066e81706c11084007000060780c06c1922400700006078de01019240007000000181706c112dc006000067b81706c04064007000060781706ca11640070000605c0706412134007000060781706ca80e0007
  | 7, 1, 9 => 0x60781b010be2400070000605ca206c04084007000060781706d0e08400700006078173c0040640f70000605c1b1f404134007000060781b010bd24000700006079f106c04064007000060781b010387c00070000605c0c06c040644170000605c1b0110b134007000060783006c040e0007000060300201019194007000060781b010595780070004b0181e4f40901019700006078174640b064007001a20781706c04064cf7
  | 7, 1, 10 => 0x4b0781706c04084457000060781b024070e0007001c30b41706c04064417000062901b01019134007000067d417008040640070001e05c1b01019114417000060781b044592400070000605cc401019134007000060781706c04040007000060781701c19001f470004b0181e05c1b02c197001f30180c06c04064007000060781717404474007000060781702419224007000060781706c047c80070004b0181e06c04064907
  | 7, 1, 11 => 0x60785c01019240007000060781701c197e40070000607817010211d40070000605cde010197e0007000db07817368191540070004b0181e0301b0441970000605ca206c13064007000060781706c047dc0070000605c1b04419040007000063301b0ec19134007000060797106c11064007000060300255c04064007000067d81706c110e0007000065c41b01c19134007000060781739038154007000060781701072084007
  | 7, 1, 12 => 0x60781706cb7200007000060781726819154007000060786b06c192000070000607817008040642870000605c1b010195600070000607817011fc1540070000605c510101908400700006078177ec040640070004b01817010191544d7000db0181e06c36064007000066fc1706c0411c0070004b0181e05c1b7e8197000060781716007064007000870181e01c19240007000060781706c04444007000060781722007064007
  | 7, 1, 13 => 0xd00781706c19200cf7000061b81706c07064007000060781b01115194007000060301b00804040007000002641700804064006000060783006c040640070000607817010385480070000607817008041e40070000607817328a806400700006078020648024000700006078170091c064007000060789306c0454c0070000607817010127f40070000614c170080406400700006078171e804084007000060301b010190008d7
  | 7, 1, 14 => 0x1e05c1b250191140070000607a0306c040e0007000060b40c008040640070001e24c1b01019114857000000181700804084006000060781706e0201c007000060780c06d180640070181e05c1b010100000f8000060781706c048040070000605ca201019048007000060780c06c0445c007000d40781706cd3200007000060781701057154007000060781706c04800007001ff0181e05dfe0101970000607817008044751b7
  | 7, 1, 15 => 0x6078170115a15400700006078f402407064007000060781706d490e14870000605c02010213880070000607a0606c040640070000607817424040e0007000060781706c04814007000060781706e0406400700006078a906c040e00070001e24c5606c040e00070000605c1b0442111c007000060781701d1d048007000060781706c0425c0070000607817390191540070001e2641706c04164007000060781706c04168007
  | 7, 2, 0 => 0x60780c00807064007000060781782404064007000170301b04419114007001c30b44206c04064007000000181e06c0d0100060004b0181e05c1b0120870000605c0c06c710640070001e05c19200551140070004b0181e05c020105970001e1081b01019114007000060781702518064007000db05c1b36819134007000060785206c11064007000060781781c04064007000060781706cf8164007000060781b010b7240007
  | 7, 2, 1 => 0x605c0201038134007000068341706c04064007000060781b064d5240007000060781706c1145c007000d40781b010d32400070000607a0c010192400070000605c1b268191340070000605c5b06c040648d7000060781706c0482c0070000605c1b04421164007000060781706c198280070001e05c1b1c419114007000d00781b01019240cf7000db0180c00804064007000060780202c19240007000060781706c04190007
  | 7, 2, 2 => 0x60381706c04164007000060781706c11490007000068441706c0445c007000065c41b01021134007001c30b41706c040e0007000060781701019840007000067081706c041640070020f0181e05c1b0120e7000170f81b010191140070001e05c1b01038114007000060781b0d8192000070004b70c060301b010197000060b41700811064007000060781739819154007000060781701019548007000060781748804064007
  | 7, 2, 3 => 0x6078a906c04064007000060781706c070c40070000605c1b39019134007000060301b01011164007000060781706c0d01c0070000607817160040840070000605c02010210000f7000065e45f06c04064007000060781b0101984c0070001e0101915490114007000060781722004084007000066e817008041e40070001706c60010191140070000607a1206c040640070000605c1b01057134007000061b81706c0407c007
  | 7, 2, 4 => 0x605c1b0115a134007000060781700804028007000060781701019858007000060781706ce5200007000060797106c041000070000605d5d06c1108400700006078170a80b06400700006078174ac04388007000066381700804084007000060781706c33854007000067800c06c04040007000060781706ce3200007000060781706c04850007000060781706c042ed1b7000060781742404064007001c30180c17004064007
  | 7, 2, 5 => 0x60781b864040e00070000607817278070640f7000061b81706c0408400700006078a932804064007000060786e02404064007000066d41706c192008d7000060798e06c38200007000060780c06c04064287000060781706c048600070000685c1b0101913400700003078170080b064007000060301b044191940070001706c192004d1140070000605c0206421200007000060797e06c11064007000060781706c044a0417
  | 7, 2, 6 => 0x60781b01038194007000060780c06c044751b70000605cd701019134007000060781b01c382400070000605c0201019134007000060781706c040661b700006078174c804084007000060780c06c041e4007000060381706c04054007000066fc0c00804064007000060780c06d1c0640070000605d1900804084007000060780c010381540070000614c0c06c04064007000060781706c1986800700087078301cc04064007
  | 7, 2, 7 => 0x605c0202c190840070000600804064212400070000607817010198700070000607817008044b0007000060781b010e5240007000060781706c6d42c007000060781b010e32400070000012c06030020101960000603002010192000070004b0181e05c510101970000605c1b398191340070001e05dd101c19114007000060301b55c110640070004b0181706c02010217000060781b010197c0857000060781702404064287
  | 7, 2, 8 => 0x60781788004064007000060781706c0487c0070004b0181e0301b010597000060781b8783b0e0007000066d41b010192408d70000605c1b3c838134007000060781706c11064287000060781757404048007000060780c00804084007000060797106c0416400700006078173c819154007000060781b064805780070001b010192404d114007000068741706c040840070001e05cca01019114007000060781706c59128007
  | 7, 2, 9 => 0x4b0181e05cde010197000060781b09419240007000064e80c06c04064007000060781706c114751b70000605c1b010218880070001e05c3901019114007000061b81706c20064007000060301b01019002217000060781706c111e40070000605c02010192ec007000060781b1f0040e0007000060781704438154007000f5078f401019154007000060780c06c2f0640070000614c1706c11064007000060781706c59224007
  | 7, 2, 10 => 0x60781b0101919400700006078170090f064007000060781b01c1924000700006078170103f154007000060b40c06c11064007000060780c02407064007000000181706c1108400600006030020100b064007000060784206c044a0007000060301b010381340070001e05c02010194300070000c06c020101911400700006078172fc19154007000060780c01019154007000060793d02407064007000060781b28419240007
  | 7, 2, 11 => 0x60781706c0489c0070001e05c1b01c2111400700006030020111d064007000060781706c04898007000060781700811084007000060301b010190002370000605c1b0442138800700006079350a804064007000060781706c04894007000060788406c040640070004b0181e05c1b010be70001e05c5d010191140070000605c1b09c070640070004b0181e05c1b010bd7000060781706c04890007000060781706c0488c007
  | 7, 2, 12 => 0x60785400804064007000060781b8783b064007000060780c4e0040640070000607a2a010381540070000605cde8a4191340070000605c1b3c8191340070001e24c5606c04064857000db0180c06c110640070000605c1b55c600cc007000000185306c3b0640060000605c3e06c044b800700006078170119b154007000067d8a406c110640070004b0181e05c1b044597000068a01700804064007000060781706d25064007
  | 7, 2, 13 => 0x607a2b06c04064007000060781706c044a40070001e2641706c19200007000060381706c040c4007000060781706c0454c0070000624c0c008040640070000605c1b04438134007000f53d01b010191340070004b21c060781701c197000060781706c04544007000060781704419154007000060785206c041640070000607817278040840f70004b0181e05c5c010197000060780901c190e00070000605c0706455134007
  | 7, 2, 14 => 0x60781b0d80434c0070000607a2d06c04064007000060b417008041640070000605ca206d570100070000605c1b0103f1340070004b0188e05c1b010197000060781706c212000070000605c1b044210000f70180c06c2a010190008d8000060781706d181640070004b0181e05c02064807000000180c06c19128006000060781706e2c064007000060301b01019134007000060792a06c04040007000060781701c1933c0f7
  | 7, 2, 15 => 0x60781706c044b8007000060781b010198c80070000605c1b0119b1340070000607817010198c40070001e05c0706412114007000060781706502154007000060300201019040007000060781706d13010007000060781b010198c0007000060780c06c044b0007000171583e06c040640070001e05c5606c040e0007000066381706c11084007000060781701c198bc007000060781706e2e064007000060797906c04164007
  | 7, 3, 0 => 0x60781706c04564007000060789306c040663470004b0181e05c1b010b77000060381706c192000070004b0181e1ac1b010197000060781706cb3064007000067081706c192000070001e2641b010192400070000607817410191540070000605c020a8040840070000607817008071640070000607817010198cc00700006078174e404064007001bf05c1b01021114007000060781706c044a0007001e00301b01019114007
  | 7, 3, 1 => 0x607a3606c04064007000d00781706c042f4cf7000060781b01021240007001c301817008040840070001e05c1b1f4041140070004b0181e008040649070000607817010198d40070001e05c1b0110b114007000060781b3e0192400070000605ca2008040840070000605c02010d3084007000060781706c194ec0070000605c1b04419134007000060797e06c04164007000060793d02404084007000066fc0c06c11064007
  | 7, 3, 2 => 0x606c1106421240007000066d417008040e00070004b0181e05c1b064d57000060781b01019254007000060781706c114b00070001e05c1b010198dc0070004b3501e05c1b010d37001c30180c06c070640070001e2901b010191140070000001817010211d40060000614c171e8040640070000012c060301b0441960001e0301b01019430007000060781700804040007000060781706c0b0840070004b0181e05c0202c197
  | 7, 3, 3 => 0x607817008a8064007000060381b01019240007000067d80c00804064007000060781706c048fa3d7000060781755c5d0cc007000067081b0101924000700006078170086d064007000068f01706c040840070000605cf000804084007000068ec0c06c040e0007000060780c06c110840070000605ca2010191540070001e3301b0ec191140070000605c1b8e819134007002390180c06c0406400700006078178e004064007
  | 7, 3, 4 => 0x1e05c1b044194300070000605c1b410191340070000605c1b010217e0007000060781706c041642870000605c1b90819134007000060781706c049040070000603002010190008d7000060781701c193880070000605ca406c110640070000605c1b065021340070000001817008041e40060004b07817010191544570000605c0408455134007000060781701c380000f7000069001706c040640070000607817010198fc007
  | 7, 3, 5 => 0x60797106c19200007000060301b0451d0640070004b0181e06c360101970000605c1b1f42701c0070000607817010401540070000605c1b918110840070000624c3e06c040e0007000060781706d95064007000060781706c04914007000060781701c190c4007000060781706c04912437000060781b16480240007000060781b1f407240007000060781706d1c1640070000607830008040640070000614c1706c04164007
  | 7, 3, 6 => 0x180c0080706400600017378040644d114007000060781765804064007000060781739019548007000067d81735c110640070004b0181e05c1b01c387000060781714407064007000067d81700811064007000066d4170080406400700006078170080425c00700006078c4210040640070000605c1b008070840070000607817012471540070004b0181e0301b064807000060781702c190480070001e05c560e404064007
  | 7, 3, 7 => 0x4b05c1b01019134457000069281706c040640070000624c0c06c110640070000605c0c06c9a0640070004b01817008040642170000605d2b008040840070004b0181e05c1b010e57000060781701c190000f70004b0181e05c1b010e37000060781722004064287000060781706e49064007000060785406c110640070000607817010471540070000607817920070640f7000068ec0c06c04064007000060381757404064007
  | 7, 3, 8 => 0x60781737807064007001c30180c06c040840070001e05c02010381140070000607817930040640070000607817010591540070000605c0406475134007000060781706d180c4007001c30b41706c9a0640070000605dd1008040840070001e05c1b26819114007000060781706c0492d1b7000060781b0644a2400070004b0181e6381b0103870000605c0c008040e0007000060780c06c071640070000605c041c819134007
  | 7, 3, 9 => 0x605c7a0101913400700006079d601c192400070000605c1b010199380070001e05c1b01057114007000060797906c0440c0070004b0181e05c1b2841970000607817464070640070000605c1b010401340070004b0181e05c1b094197000060781b0103829c007000060781706c04478007000060780c06c04040007000060789306c040e0007000060781702407164007000060781b064892400070023905c1b01019934007
  | 7, 3, 10 => 0x694c17008070640070000605c1b948191340070000607817009490654870001e05c1b39019114007000067081706c041b000700006078090103815400700006078a900804064007000060787706c04064007000069441706c040640070004b0181e05c1b01c197000060785206c19200007000060781706c072f8007000060781706c07940007000060301b04419040007000060781706c072f4007000060781706c0493c007
  | 7, 3, 11 => 0x4b0181e06c11064907000060781b0101995c0070000605c1b044d3084007000060781706ca80fc007000069581706c04084007000060781706c044f80070001e05c1b0115a1140070000605c1b01047134007000060780c06ca80640070000605c1b04419954007000060784206c04064417000000186e024040640060004b0181e06c040655e7000060780c06c6d0640070000605c0201019950007000065c40406455134007
  | 7, 3, 12 => 0x605c1b01019970007000490181e05c0b064007000060b41700819200007000060781706c1104000700006078170246d0640070000696c1706c040640070000607817170070640070000605c0c008040640070000607a5a06c0406400700006078930e4040e0007001f30180c06c11064007000060781706c044fc0070000607a5906c04064007000060781706c04960007001c30181706c11084007000060781706d17200007
  | 7, 3, 13 => 0x61b817010191540070000607802010e324000700006078f306c040e0007000490b41706c040640070181e0301b010100000f80000614c170f0040640070000607817144040840070001e05c1b398191140070000607817170aa064007001c30b41700804064007000062885406c040640070001e05cd7010191140070000605c1b01059134007000060781706c040e04170001e05c02010191140070000605e5d01019134007
  | 7, 3, 14 => 0x69801706c04064007000060781b460192400070000606c09010381340070000605c1b06421128007000060301b044190008d700006078040ec38154007000060781b01117240007000060781706c040c4287000060781b010cd240007000060797e06c192000070000697c1706c04084007000067d80c06c11064007000060301b0125e064007000060780c06c0425c007000060780c39019154007000000180c00804084006
  | 7, 3, 15 => 0x181703002010190000f80004b0181700804084007002610181e05c07064007000060781728004064007000060781706c072dc007000060786b06c070640070000607817378040840070000605c58010191340070000616c0c06c040648d70000605c8801019134007000064e80c00804064007000060783006c11064007000060781b674040e0007000060b4170080b064007000060781728804048007000060b40201019240007
  | 7, 4, 0 => 0x69901706c04064007000060781706c04554007000060780201019194007000060781706c1998c007000060781706c1125c0070001e0301b01038114007000060780201c192400070001e05c1b0110c16400700006078171e83b064007000000181700811084006000060781706c04988007000060780c0101954800700006078c106c0406400700006078c006c04064007000060781706c044540070004b0789905c1b010197
  | 7, 4, 1 => 0x60781701267064007000060781706c04998007000d40781706c0734c007000060781706c04518007000060319000804064007000060300201019000237000060781706c940e00070004b0181e05c1b0102170001e05c1b010211a40070000624c3e06c04064857000060789306c040e08570181706c04044210000f80004b0181e05c1b3e0197000d00781706c07064cf70000605c0201019994007000060781706c04064417
  | 7, 4, 2 => 0x614c1706c19200007000060784206c040e00070004b0181706c110642170000605c1b9a4191340070000605d2b06c1108400700006078171f4070000f7000060781701268154007000060781706c040e8007000870180c008040640070014d0781706c04064cf7000000181e06c250e0006000060781706c19200287001ba05c0201019114007000060781706c9a4a0007000060781706c0451c0070000605c0201021048007
  | 7, 4, 3 => 0x60781701031154007000060781717004084007000060781700804544007000060781706d1d2011b70000607817540040640070000606c040ec381340070001e05c1b3c8191140070000605c1b41c1106400700006078a906c040fc0070000605c0c06c110e0007000060781706c792000070000605c023c819134007000069ac1706c04064007000069a8170101915400700006078170e080154007000060780c06d49065487
  | 7, 4, 4 => 0x605c3e06c040e000700006078176840406400700006078179b01915400700006078170a80706400700006078c706c040e00070000606c04064655780070001e05c1b0443811400700006078170080454c0070004b0180e05c1b010197000060781704419548007000060781706c710e00070004b019c205c1b010197000870181e05c070840070000605dd106c11084007000060785406c041640070001e05c0706455114007
  | 7, 4, 5 => 0x605c1b0102145c0070001e05c1b0103f1140070000605c1b180040e00070004b0181e05c1b1648070004b0181e05c1b1f4077000060781b0d807064007001c30b40c06c04064007000060781700821200007000060781b010192402870026f0781706c049b8007000060781701019690007000060781706dbc0640070001e0301b010191140070001e05c1b010199b40070004b0180c06c04044197000060300201019134007
  | 7, 4, 6 => 0x607817008044a0007000060780c574040480070000607817064890000f7000060781706c199c9487000060781706e71064007000060781b0111d2411b700006078174ac04048007000060781b010792400070000607817009570cc007000060797e06c049c0007000060781b47019240007000870180e05c0706400700006078040e0552400070000614c1b01019240007000060789306c0406485700006078a906c11064007
  | 7, 4, 7 => 0x60786b06c04084007000060781706c07394007000000181700804040006000060781710c04064007000000181706c0b084006000060781b9cc04064007000060781706c0738c0070000614c0c06c11064007000060786b06cf80640070000605c0c06c110640070000605c1b0e08013400700006030020101911400700006078170648015400700006078171c819001487000060784206c040640070001e05c1b0119b114007
  | 7, 4, 8 => 0x66d41706c070648d7000060798e06c070e0007001c30b41706c11064007000060780201021240007000060781706e75064007000060301b010190004170001e05c1b04419114007000060793d0101929c0070001706c070644d1140070000605c1b01031134007000060781b010e35780070000605c0204419134007000060797137804064007000060794f06c3b064007000060781706c049d00070000605c0201c19084007
  | 7, 4, 9 => 0x66d417010191d4007000060781b034070640070004b0181e05c1b0644a70000607817744070e0007000000180c06c110840060000605c3e06c04064007000060781706c040e0007000060781b044e32400070000607a7606c040e0007000d00781706c04084cf700006078930e4040648570004901817008040840070004b0181e06c041649070001e05c5606c0456800700006078170080b0840070000603002010da064007
  | 7, 4, 10 => 0x607817328040e00070001e05c5600804064007000060781702c19154007000060794c06c04064007000060781706c04066777000060300201007064007000870181e05c7d010007000060780406455240007000060781706c043740070000607817574110480070000607852144040640070004b0181e05c1b0648970000605c1b180040640070000605c9e010191340f70004b0181e5c41b010197000060781706c21354007
  | 7, 4, 11 => 0x60781706c2701c0070000605c1b06480134007000069e417008040640070001e05c1b06502114007000060781706c049e0007000060781b01c19578007000060301b3c8191340070001e05c0408455114007000060781706ca8164007000f5078f406c0454c007000060781758004064007000060781706c6d164007000060794f06d4e064007000060781772404064007000060780901c192400070000606c040e090134007
  | 7, 4, 12 => 0x60781706d2c200007000060301b008040e0007000060780c06c044a4007000060783006c04164007000060781b04419194007000060781706c04550007001c3018a906c04064007000060780c06c0454c0070000605c1b010199e80070000605c3e0e40406400700006078170e4040e0007018170301b044190000f80004b0181706c11084007000060781706c044755f7000060301b010590008d7000060780c04419154007
  | 7, 4, 13 => 0x4b0181e1481b010197000060780c06d570cc007000066d81706c04084007000067d81706c11164007000064f409010191340070000607817390591540070000607a7d06c0439400700006078179f004064007000870180c06c11064007000060383206c04064007000060780c06c212000070000607817174040e00070000607817524720654870000605c1b04421048007000060781706c049ec007000060781b0d804084007
  | 7, 4, 14 => 0x607817310460640070000605c0c010191d40070001e05c041c8191140070001706c040844d1140070001e05c1b0650c200007000069f81b01019134007000060781706c1154c007000060780c06c044a0007000060781b02404040007001b52641706c040648d70000605c1b02c19134007000060781781c041640070000606c0406490134007000172881b010191140070000607817328040640070000605c6017404064007
  | 7, 4, 15 => 0x6a001706c040640070000605d5d288040480070004b0182d05c02010197000060301b0441913400700006078179fc0406400700006078170e4040640070004b0181e05c1b460197000066fc1706c94084007000064a80c00804064007000060781706c04760007000066d41706c040848d7000060780c06c04564007000060781b0112c2400070004b0181e05c1b011177000061b81706c6d0640070181e05c2a01019000238
  | 7, 5, 0 => 0x60781706c250840070000607a8106c040640070000605c020104013400700006078171d80406400700006079db06c040640070001e2641706c07064007000060781706c04570007000060781706c04598007000060780c00804040007000060301b008040640070000607893008040e000700087078171cc040e0007001ff12c060781701c1970000607817010595480070004b0181e5e41b0101970001e05c0406475114007
  | 7, 5, 1 => 0x60781b01282240007000065c41b010196cc007001c30180c01019154007000060781706c114a0007000060781706c07084007000060785406c192000070000607877008040640070001e05c7a010191140070004b0181e05c0201c197000067800c06c71064007000063d00c00804064007000060781717404064007000060781706ca10840070001e05c1b010401140070000605c1b008040fc00700000018a900804064006
  | 7, 5, 2 => 0x6a141706c040640070001e05c1b01047114007001c30181b010191940070000607a8406c04064007000000181706c11040006000067800c06c040e0007000060781706e83064007000060781706d49165487000060781b01021578007000060781701c380480070004b0181e5f81b01019700006078170083d01000700006078a906c041640070001e1580c06c04064007000060301b044191140070001e06c040650c240007
  | 7, 5, 3 => 0x607a8902407064007000066441700804064007000060781b1f40d01c0070001e05c1b01288114007000060381706c070640070000607a8706c040640070001e05c1b01019a18cf7000060781706c9a064417000060781706c04584007000000181714404084006000067081706c07064007000060781b0240425c007000069e40c06c04064007000060781b044212400070000607817010dc064007000060781b0103b040007
  | 7, 5, 4 => 0x17a0181e05c07064007000066d40c0080406400700006030f106c040640070001e05c5606c11064007000060781706c04a2c007000060781706e8a064007000490b41700804064007001c30b41706c0416400700006078a406c040e00070001e05c1b01059114007000d001817008040840070000607817310040e00070000605c020105913400700006078170087f064007000060781706c7e0640070000605c0201011084007
  | 7, 5, 5 => 0x4b0185305c1b01019700006079d9024040e00070014d0180c06c040640070000614c1706c042f8007000060781b01019a380070000605c0201021154007000060781b01019a34007000066d417008040fc007000060781728419048007000000181728804048006000060781b010250e0007000060781b0114e0400070000605c1b01019a300070004b019b405c0201019700006078cc06c3b0e0007000065c41b01218134007
  | 7, 5, 6 => 0x605c1b3c8401340070000605c0c16004064007000066fc1706c040840070017106c040644d1140070004b0181e05c1b010797000067800c06c04064007000060780c01c190000f70004b0181e06c19200907000060781706c04a440070004b0181e05c1b4701970001e06c0901038114007000060781701019a40007000870181e05ce60640070004b0181e05c040e0557000060781701c19048007000060781701019a3c007
  | 7, 5, 7 => 0x67501706c11084007000060780c010591540070001e2641706c04084007000060781706c0442c007000060781b0103b25c007000870181e05c070642870000605c020102113c0070001e05c580101911400700000018020101919400600006078175c004064007000060781706c0458c007001bd12c060301b010197000060781706c04a480070000605c1b68c19134007000060781706c10200007000060783006c040c4007
  | 7, 5, 8 => 0x6078a906c045a0007000060797106c070640070000607817010195d00070004b0181e05c0201021700006078a406c04064007000060301b0104013400700006078175d404084007000060781b01059194007000060781706cf808400700006078175c8040640070000605c0201019a50007000060309e00804064007000060781b01c5924000700006078170080406441700006a4c1b01019134007000066d41700811064007
  | 7, 5, 9 => 0x64a80c06c110640070004b0181e05c040645570000605c1b3c8591340070000607817010be15400700006079d90240406400700063078f406c04064007000060783006c192000070000607817010bd154007000db0781706cda0e0007000060781706c04a54007000060781b010102400070006e05c1b01019114007000060301b064800008d70004b0181e0301b01c197000060784206c9a0640070000605cde01038134007
  | 7, 5, 10 => 0x60789306c110e0007000060781706c9a0e0007000060781739007064007000060789306c04568857000060381706c04084007000060793d0246d0640070000605c02010210cc007000064f40c00804064007000060781704459154007000067081706c040840070004b0181e05c0901c1970004b0181706c040e04d70000653c1706c110640070000605c51010191340070001e06c040ec38114007000060781701296064007
  | 7, 5, 11 => 0x60301b01059134007000063d00c06c11064007000060301b010110840070001e0300201019114007000060792a06c040e00070000605c1b010217680070000603002010190011b700006078179b019548007000060781b2a019240007000060781706c7115c007000060781706c972000070000605c1b04440134007000060781b1b419240007000000181700821200006000060781706c19a5c007000060780c06c11040007
  | 7, 5, 12 => 0x605c1b0080411c007000060784200804064007000060785206c070640070000603002010190e0007000060781706c19a6c007000060781706ce40e00070000605cde01019134007000060781706c19a680070000605c1b01019a640070000605c1b01019a60007000060781706c195b4007000490181e05c07064007000060781700894064007000060789300804064857000060786b06c041e400700006078171f45d010007
  | 7, 5, 13 => 0x605c1b010be134007000067d81b04419240007000060781706c045b8007000060781701198064007000060781706c04420007000060781b0109724000700006078e4064552400070000605c1b010bd13400700000018170080b0840060001e05c1b0e0801140070000001802010212400060000607817064805480070000605c0c0081106400700006a70170080406400700006030022c0040640070000605c3e06c04568007
  | 7, 5, 14 => 0x60781b0e4040e0007000060780c06c04454007000d00181706c11084007000060781706c0745c00700006078fa06c040640070000605c1b044591340070000607817a7c070640070001e05c1b010311140070001e05c0204419114007000066441706c11064007000060796f06c04064007000060781706c047f00070001e05c0706445a780070000607a9d06c040640070000607817008710640070004b0181706c040644d7
  | 7, 5, 15 => 0x605c5c010191340070000607817a8007064007000060797106c04084007000060780c06c040644170000607817010b7154007000060786b01019154007000060781706ce60e000700006078a906c19200007000066d40c06c11064007000060781706c04324007000060781706c211280070004b0181e05c1b0112c7000060781735c040e0007000060b417008070640070000605c3e008040640070000607817008040e0007
  | 7, 6, 0 => 0x2a50781706c04a900070001e06c040e090114007000060781706c04a8c00700006078171f407048007000d00781701019154cf700006078040655224000700006a8817008040640070000605c1b04421154007000060781706c212240070000607817a8404064007000060300201019000cf7000060781706c0415c0070001e05c9e010191140f7000870181701c191340070004b0181e0301b0102170000605c0218004064007
  | 7, 6, 1 => 0x605c02010190fc0070000605c0206480134007000060781706c19a9c007000000181b04419194006000060781706c045680070000607817674040640f7000060797e06c070640070000607817064d5154007000d407817010d3154007000060789306c040646870000c06c0406445a98007001c30180c06c04040007000060781706ce4064007000000180c044191540060001e05c5606c04164007000000181706c2701c006
  | 7, 6, 2 => 0x60309e06c11064007000060301b010191d4007000060780c0a8070640070000605c0255c04084007000060781b38c8024000700006aa40c06c04064007000060781706c11064417000060781b52419241487001120781706c0434c007001c30b41706c19200007000060781b01019aa00070000605c1b0442113c007000060781706cae0e00070001e05c1b064801140070000607817280110640070004b0781706c040650c7
  | 7, 6, 3 => 0x605c0c06c0b064007000060780c06c94064007000066d417008041640070000605c1b010b7134007000061ac1b010191340070000607817012ac0640070000607817574122000070181e05c02010380000f8000060781735c04064007001bd019b405c1b0101970000607817008040640070000607aab0101915400700006aa817008040640070004b0181e05c1b044217000064d41700804064007000000181e024070e0006
  | 7, 6, 4 => 0x1c30b41b01019240007000d005c1b01019134cf7000060781706412224007000060781706c04ac00070001e06c04064901140070000605c0202c191340070000607836010191540070000600804064901340070000607817012af7300070004b0181e1501b01019700006078170e404568007000060785206c04084007000060781bab819ab4007000060781b3f804064007000066e817008040e00070001e4f40901019114007
  | 7, 6, 5 => 0xf5078f406c040e0007000060781706c071e4007000060781706c04066b17000000180c00804040006000630180c008040640070000605c1b064d5134007000060781701c381540070000614c1706c07064007000d405c1b010d3134007000060781706cf20e0007000060781701c590000f7000060780c06480154007000064f40c06c110640070000605c1b010110400070001e05c1b02c19114007000060781706c07064287
  | 7, 6, 6 => 0x607817010e515400700006078ea06c04064007000060797906c04084007002b30181e24c1b010197000060795d010122400070000607817010e31540070001e0301b04419114007000870181728804064007000060b41700804084007000060301b044190011b7000060781706c074751b70000607817ac819154007000060781706d18084007000060780c06c71064007000060781b06480194007000060781706e1e0cc007
  | 7, 6, 7 => 0x60301b18004064007000060781706c04ae0007000060781706c045ec0070000607817adc04064007000066d417010191548d7000060798e010381540070000607817ad819154007000060301bad4040640070000607817ad00406400700017010191544d114007000060f80c06c04064007000060780c06c040e0007000060781b3b004064007000060789306c11064857000060781b0121f2400070001e1581b02404064007
  | 7, 6, 8 => 0x60781706d532000070000607817aec04064007000060797e06c04084007000000181b0442124000600006a701706c11064007000066e817008040640070000605c620080406400700006ae81706c040640070000607ab906c04064007000060381706d180640070004b0181e05c1b01c597000db018170080408400700006078931e804064007000060784206c11064007000060301b044190e0007000060781700807084007
  | 7, 6, 9 => 0x67800c06c0415c007000060781701c19154007000060f81b010190e00070004b0181e05c1b010107000060301b06480134007000060781706c045fc007000060781706c04af8007000060781737a29064007000060781706cf20640070181e0300401c190000f8000060781b012bd2400070000607817284191540070000606c3601019134007000060781706c04af000700006078170c007064007000060781709419154007
  | 7, 6, 10 => 0x60781706ec0164007000060781106455240007000060301b04419000cf70000605c1b010e51340070000605c1b180110640070001e05c02010591140070000605c1b010e31340070000606cf206490134007000060781706d070cc007000060780406455578007000060301b160040640070000605c3e06c11064007000060781706c110e00070000605c0c008041640070000607abf06c040640070000605c1b01c38134007
  | 7, 6, 11 => 0x607817b08040640070001e05c1b0110c048007000066381b01038134007000063081706c04064007000060781706c040fc007000060781b01153240007000060301b01019b04007000061101706c04064007000000181e05c070c40060004b0181e05c1b2a0197000060781706d282000070181e0301b010380000f8000060785b06c04040007000060780c744070640070004b0181e05c1b1b4197000060780c06c04064007
  | 7, 6, 12 => 0x4b0181e0c01b010197000060781b08480240007000060781706c04b1c007000067800c00804064007000060781706c04b18007000060781706d1c084007000060781706cf81e4007001c30301b010191140070000614c1706c04084007000060781706c0460c00700006b141b01019134007000060780c328040640070004b0180c06c040648d70000607ac406c04064007000060781706c040842870000607817b0c04064007
  | 7, 6, 13 => 0x6078170080442c007000060780c0e4040640070000605c1b01c191340070000605c02010212000070000653c0c008040640070000607a2a06c040e0007000060781706d040e0007000060781b55c332400070000605c1b55c110840070000607817b20040640070000603002010190007870000605c1b284191340070000605c1b09419134007000060781706c384080070000607817328040fc007000066fc1700804084007
  | 7, 6, 14 => 0x606c040655e1340070004b019f605c1b044197000870181e024040e0007000060781b011282400070001e05c7301019b280070181e05c1b044380000f80004b0181e05c1b010977000063141706c040640070004b0181e05ce4064557000060381706c040642870000607817010c60640070000605c5b008040640070004b0181e05c1b0105a700006078170087d010007000060781732ac90640070000012c0605c02010216
  | 7, 6, 15 => 0x606c11064901340070000607817328110640070000607817b340406400700006b301700804064007000060781706c074b000700006078a435c040640070000605c5f06c04064007000060781706c0416441700006078a400804064007000870181e0c0070640070004b0181e8181b0101970001e05c5606c192000070000607acb06c040e00070000605c020101911c007000060785406c040480070000647c1706c04064007
  | 7, 7, 0 => 0x630180c06c1106400700006078173e0191540070000607839010190e0007000060781706c04066cf7000060793a02404064007000066d417170040640070000605ca206c040e00070000603002524040640070000605c1bb3804064007000060300202404064007000060780c06c07084007000060781b0d8044740070001e2641701019154007000060781706e3a06400700006078cc0083b064007000060780c17404064007
  | 7, 7, 1 => 0x6078f606c04064007000060b41706c110840070000607817010720e00070000607ad1010191540070004b0781706c040e0457000060781702407084007000060781706c194080070001e05c51010191140070000605c020100b0840070004b0181e05c0406552700006078170e4110640070004b0181e05d220101970001706c0201021114007000060781701021154007000000180c06c110400060000607ad006c040e0007
  | 7, 7, 2 => 0x605c6b008040640070000603002010190008570000605d9006c04084007000067088c06c040640070000605c020111d0840070000607817010381d4007000500781706c0434c007000066d417008192000070000607ad206c040640070000605c11064211540070001e1581b010192400070001e05c1b01c19430007000060301b008110640070000605c1b180190cc007000060781706e42064007000000300201019114006
  | 7, 7, 3 => 0x60785406ca1064007000060781706c9416400700006078171e8040e0007000060781706c04b50007000060789306c04164857000060797948c04064007000060781706cfb0100070000607817010191bc007000db0181706c1108400700006b4c1706c040640070000603817010191540070004b0181e2a41b0101970001e0301b01059114007000067081701019154007000870780c1cc04064007000060781717411064007
  | 7, 7, 4 => 0x6078171f407154007000060780c01c19048007000060784206c04164007000060781706d870840070000607817044dc064007000db07817008da064007000067d81706c112dc007000060785406c070640070000605ca206c040640070000624c1700804084007000060781b01038b5400700006030020103b0640070009905c1b010191340070000603004044191540070000605c02010199340070001e05cde01019114007
  | 7, 7, 5 => 0x4b0781706c040644570001e05c1b010be1140070000605c1b01021134007000060780c06c10200007000060789306c382000070001e05c1b010bd114007000066d4170080b0640070004b01817008040644d7000060781706c04066d670000605c0c06c11164007000066fc0c06c040840070000605c1b3e019134007000066d402010192400070180c06c04064100008d80000606c0404419194007000060781716480154007
  | 7, 7, 6 => 0xf50180c008040640070000607809010070e00070004b0181e06c0438c907000060780c06c0442c0070001e05c1b04459114007000000180c06c0406441600087078171cc1106400700006078170089a064007000060781706c046240070000607817640043880070004b70c2d05c1b010197000060781706c71164007000000181706c21128006000060781706c041d00070000605c1b10080134007000060781701072064007
  | 7, 7, 7 => 0x1e05c1b010d3002db70000605c0201019b680070000607817b6407064007000060781706c041000070004b0181e05d5d010127000060780c310040640070000605c020102104000700006030020114e0640070000605c3e06c04164007001c30180c06c044a00070000605c1b012d81340070000605c0c17004064007000060781701019b5c0070000607807064900000f7000060780c06c7d0100070000607817010191d4007
  | 7, 7, 8 => 0x60781706c0491c007000067800c06c11064007000060794c06c041640070000605c0201021000ba700006078171f00706400700006078171e8040640070000607804164552400070001e6281706c04064cf700006b300c06c04064007000060781701019b740070000605c1b18004164007001c30b41717004064007000870781701c191140070001e05c1b01019b700070001e05c5c0101911400700006078170080415c007
  | 7, 7, 9 => 0x60781700804568007000060781716071064007000060301b04419000787000060781706c046300070000607971010191540070000606c0410090134007000060781706e52064007000060781b0ec19b800070000607adf06c0406400700006078170644a1540070000605c0c00819200007000060781706e1e338007000066fc1706c11084007000060781706c042d00070000607817008e4064007000060781706c04b78007
  | 7, 7, 10 => 0x181e05c1b010480400080000012c0605c1b044216000060781706c1142c0070000605c1b164801340070000605c1b1f407134007000060781706c04b880070001e05c1b0110c0840070001e05c02064801140070000607817064891540070000653c0c06c11064007000060781706c04b84007000060781706c0411c0070004b0181e03004064557000063cc1700804084007000065c41b010381340070000605c1b26c040e0007
  | 7, 7, 11 => 0x6078a406c11064007000060781406c0406400700006b9017008040640070000607817310110640070000605cde3c8191340070000605c1b0441911c0070000603002010191d40070000607817160040e0007000060781706c070400070004b0181e06c040646570000607817220040e0007000066d41706ca80648d7000060781739c040e00070000607817174190cc007000060781701c19002e370004b0181e06c07064907
  | 7, 7, 12 => 0x4b0181706cf20644d7000060781701019b9c0070001e1ac1b01019114007000060301b52411064007000060300201019240007000060301b02411064007000060781774407164007000060781706c19b98007000067d817008040840070000607817008e6064007000060781706c04164007000066a417008040640070000605d5d06c60010007000060781b01019b94007000060781706d18064287000060781797404064007
  | 7, 7, 13 => 0x1e05c0202c191140070000606c04164901340070000607817328041640070000606c04044212400070001e00804064901140070004b0181e05c1106455700006030de01019134007000060785406c04084007000060798e06c04040007000061b81706c040e00070001e2641706c040648d7000d40180c008040640070000605c02010210008d7000066e817010191d40070000605c0c0080b0640070001e05c1b010b7114007
  | 7, 7, 14 => 0x60783006c0706400700006ba41706c040640070001e05c1b064d51140070000605c1b012e8134007001c80181e05c07064007000065c41b010191340070000605c1b26c04064007000000301b04419114006000060f81b02404064007000060781b024040e00070000605c1b0644a134007000060300201019001487000db0780c06cda064007000060301b01c190008d7000000180c06c710640060004b0181e05c1b011537
  | 7, 7, 15 => 0x60781716004064007000060780c06c9a0640070000605c1b01019bac00700006ba80c06c040640070004b0181e05c1b08480700006078170e404164007000060781739c04064007000060301b044190008570000605c1b06489134007000060301b6b811064007000060781702c190002370000605c1b0451d084007000066d81701019548007000060785201019154007000060781706c192004170004b0180c06c040644d7
  | 7, 8, 0 => 0x60f81b010190008570000607817460191540070000607817011171540070000605cde04419134007000067081706c040648d7000060781706c04bb4007000060781706c0725c007000060781706eec064007000068ec1706c040840070004b0181e05c1b55c337000060780c008040e0007000060301b00804164007000000181700807084006000060781706c04054007000870181e05c0b0640070000605ce806c040e0007
  | 7, 8, 1 => 0x6078173c004064237000db0181706c60064007000061b81706c04064007000063300c008040640070000605c6001404064007000060781776404048007000000181e06c0d01c006000060781701c190002870000607979010191540070000605cde008040640070000624c1706c11084007000060780c06c0415c0070004b0181e05c1b011287000060781717404164007000060799106c040e00070000607817010070c4007
  | 7, 8, 2 => 0x66d4a906c040648d7000060781b01146240007000060780c06c045680070004b0181e06c040849070000607817008f2064007000060781706e02010007000060781706eee0e000700006031bb06c11064007000060798e06c0425c0070001e06c360101911400700006078174c8040640070004b0181706c110644d7000060781b01019240417000060781706e69064007000060780c06ce406400700006078172211a064007
  | 7, 8, 3 => 0x605c1b04421040007000060781706c045a00070001e2641706ca8064007000060789306c19200857000061481b010191340070000605ef101019134007000060797e010191540070001e05c1b01c381140070000607817008110e000700006bc01706c04064007000f5078f400804064007000f50180c06c11064007000060781701c195480070001e0301b064801140070000607817170044a0007000060781bbbc19240007
  | 7, 8, 4 => 0xf50183e06c04064007000170080406421114007000060781706c6d084007000060780c35c040640070001e05c1b010e51140070004b078171581b010197000060780c0080406400700087078171cc041640070001e05c1b010e3114007000060781706c1115c0070000605c1b04419b6800700006078175745d0100070000605c1b012f213400700006b900c06c04064007000064d40c008040640070000605ce806c04064007
  | 7, 8, 5 => 0x66281700804064007000060301b010210008d7000060301b01019bcc007001b505c1b010191148d70001e6381b010381140070000605c1b460191340070000605c1b0111713400700006078a906c070640070000607817014040640070000607817278040e00f70000607817008040fc007000060307300804064007000060781706ca8084007000060784206c19200007000060780c06ce60640070000605c1b04421000ba7
  | 7, 8, 6 => 0x60781b250192400070001e05c1b09419114007000067800c06c04164007000060781706c049a0007000060783006c0408400700006078cc1e83b064007000060301b01011040007000060781701c1216400700006078170080466c0070000607817008193f4007000060781706c04428007000065e41b01019134007000063cc1706c1108400700006078170f004064007001f30181706c11084007000060781706c11568007
  | 7, 8, 7 => 0x1e05c1b01c19114007000060781706c040c4007000060781706c04bd0007000060781700811064007000060301b010195780070000605c0201c19134007000060781706c0d010007000060781701c19a78007000060781701019154287000066d80c01019154007000060781706d573e4007000060794306c040640070001e05c1b28419114007000069a81706c040640070000605c3e06c19200007000060781706c38200007
  | 7, 8, 8 => 0x1e06c040655e114007000060781701079154007000060781920055240007000065f81b01019134007000067d81706c11084007000060780e05c070640070000605c1b0125e084007000060781747019154007000060781739021154007000066a41706c11064007000060781706ef5064007001c30b41706c070640070004b019b505c020101970000605c1b180192000070000614c1701019154007000060781735c11064007
  | 7, 8, 9 => 0x60781b1c419240007000061ac1b00804064007000d40180c06c1106400700006078a406c041640070000605c1b044210008d7000060781706e6c0640070000607817574a1048007000060781b3f811064007000060781731004164007000060383006c0406400700006078170111d1551b7000060781b01ce3240007000068441700804064007000060301b04419240007000060781706c0440c007000060781706c04bd8007
  | 7, 8, 10 => 0x60781b0a8040400070000605c1b012f81340070000605cde01040134007000064e81700804084007000066e80c00804064007000067800c16004064007000060306200804064007000060781706c04bdc007000db0181e05c5d06400700006078cc06c3b164007000060781757407048007000060793d024040e00070000605c3706c040640070000607817278040640f70001e06c11064901140070004b0181e05c070640f7
  | 7, 8, 11 => 0x4b0181e0301b0101070004b0181e24c1b010387000060780c06cf20640070000606c60010192400070000607817008194080070000607817010215480070004b0181e05c041645570001e05c1b010d3be8007000060781701c19002f97001c30180c06c04064417000060781b0121f578007000060301b01019a98007000060781706c0b0e0007000060781706c19218007000060f81b01019240007000060781b01038240007
  | 7, 8, 12 => 0x607817328192000070000605c1b470191340070000605c040e055134007000870181700804084007000060781b01c191940070000605c1b010191342870000605d90008040840070000607afb06c040e00070000605c0201021000237000060780c06c110e0007000060781b55c360cc0070001e264a906c040640070004b0181706c041004d7000060781700904064007000060781701c1929c007000060780c01c19154007
  | 7, 8, 13 => 0x60781706efe0640070000605c1b01040b68007000060799906c04064007000060780c06c040fc007000060783e06c040e0007000061b81706c0442c0070000605c1b0111d1351b7000063300c06c11064007000060301b17004064007000066e81700811064007000060781b01019b56fd7000060781706d490854870000605c1b0107913400700006078a906c04084007002fc0181e05c070640070000606c1920090134007
  | 7, 8, 14 => 0xf5078f406c11064007000060780c06c0466c007000db0781706cda16400700006079d101c19240007000060799a06c04064007000060781b010192400070004b0181703002010197000060781706c04bfc00700006078170e419200007000060781757404670007000060781b0240442c007000066280c06c040640070000605ca2008040640070000605c1b250190840070000605cde01059134007000060793d02404064007
  | 7, 8, 15 => 0x87078171cc040c4007000064d40c06c11064007001c30b41706c04084007000060789306c042f80070001e05c1b010211140070004b0181706c041644d70004b0181706c040442170004b07817008040644570000607a7e06c04064007003000781706c040640070001e05c1b3e0191140070000605c0201021134007000060301b00819200007000060781706c0754c0070000605c1b09c04064007000063303e06c04064007
  | 7, 9, 0 => 0x1e05c1b0111d4311b7003020181eb401b010197000060781700804100007000db0181e05c1b1f40070000605c0406455134007000060781706c110fc007000060301b1cc110640070001706c11064211140070001e05c1b55c044300070000616c0c00804064007000060780c06c11064007000060781706c9a1640070000607817174192000070000607b0106c04064007000060301b01c1913400700006078ca01019240007
  | 7, 9, 1 => 0x60301b01019003057000060301b0080b064007000060781706ce41640070000607b0406c0406400700006078170112c1540070000605c02010bb084007000060781706c074a00070001e05c1b010bd000cf70000607817145140640070000e05c1b010191140070000605c0201021114007000060781b013030e0007000060783901019240007000060781706d1301c007000066281706c110640070000605c0901c19134007
  | 7, 9, 2 => 0x1e05c1b164801140070001e05c1b1f40711400700087078171cc19200007000060780c06c1940800700000018a406c11064006000060785406d57010007000060785d01019240007000060781706c049c0007000060780c010211540070181e03009010190000f80000c06c040441911400700006078170080411c0070000605c02010da084007000060300201019164007000060301b01071064007001c30180c06c040e0007
  | 7, 9, 3 => 0x605dce0101913400700006078171600415c0070000605f0606c040640070001e05c5606c250640070000605c020100708400700006078170083d02c007000068441706c110640070000607817310040c4007000060781714494064007000060780c06d04064007000060781713804064007000060781b010211940070181e05c0402c190002380000614c1706c3b064007000060781b01c21240007000630786206c04064007
  | 7, 9, 4 => 0x66e80c06c11064007000067800c06c192000070001e05c5606c07064007000060781706c04c20007000060781b01019c1c007000060306206c11064007000060781706d4a0640070000605d2b00804064007000060783006d18064007000500181700804084007000060781706ce61640070000605c1b1800434c007000060781706c04820007000060781735c041640070000607817008041640070001e05c040650c154007
  | 7, 9, 5 => 0x1e06c0416490114007000060781706c041b0007000065c40c06c040640070000607817c24040640070008707873010192400070000605c0c06c191280070000607817044211540070181e05c09044190000f8000060781706c600cc007000060797106c04860007000060781717804064007000060315d008040640070000605cc40dc04064007000066fc1706c212000070000607817170040644170000605c1b3c821134007
  | 7, 9, 6 => 0x60301b01021134007000060781706cf21000070001e5c41b010191140070000607817144040e0007000000180c06c9a064006000060781706ca3064007000065c402010191340070001e05c1b0644a114007000060781bc2c19240007000060780901019c28007000060781706d0b200007001c30180c06c040640070000605c1b0112c1340070000607802024040e0007000060781731c0706400700006030a206c04064007
  | 7, 9, 7 => 0x605c1b0110d1340070000607b0d06c04064007000060780c010191d40070004b0181e05c1b250197000060780706412240007000870181706c110840070001e05c1b0648911400700006078a406c19200007000060780c06c041d0007000060780c010720640070000607817310192000070004b0780c06c04064457000060781706da3064007000060781701019c30007000060785401019154007000000180c008040e0006
  | 7, 9, 8 => 0x605c1b01019c3c0070004b018170301b044197000060781b0110b240007000062a41b010190008d70000605ca206c110640070004b0181e05c192005570004b0181e1081b010197000060781706c04c38007000060780c06c041000070001706c040650c134007000060793d0240442c007000060781b024045680070000607a9306c04064007000066fc1b01021240007000066d41700807064007000067d41e05c07064007
  | 7, 9, 9 => 0x60780c06c0411c00700006078020103b0e0007000060789306c250e00070000607817044720640070004b0781706c1106445700006078c4010192400070000605c1b044211340070000605c1b1f4270100070004b0181e05c1b1c4197000066e81700804164007001120181e05c070640070009905c1b008040640070000607817378040e0007000061b81700804064007000060781b1f404240007000060780c1e804064007
  | 7, 9, 10 => 0x6c4417008040640070000616c0c06c11064007000060781706c047ac007000060783006c040642870000607817044191d40070181e0301b01048040008000060781701c591540070004b018170f81b0101970004b0181e05c1b0103870000607817144040640070000607842170040640070000607817640040480070000605c1b011e3134007000060781706cf216400700006c4017008040640070000605c1b00804084007
  | 7, 9, 11 => 0x60781706c11100007000500781706c0413c0070004b0181706c600101970000605c1b01c401340070000001817008040fc0060001e1481b01019114007000060781706c074780070000605cf400804084007000061501b010191340070000607817012480640f7000060780c06c07040007000060789306c070e00070000605c3e06c1a064007000f5078f406c041640070000607abf06c04164007000000180c00804064006
  | 7, 9, 12 => 0x870181e05c070e00070000605c1b044bb084007000065c41b3c8191340070000607817170040e0007000060785b06c040e000700006078171740434c007000060780c06c0416400700006078171e8110640070001e05c5606c040840070000607817010101540070000605c1b04421114007000060300201019388007002610781701019c480070000605cde064801340070004b0181e010191549070000605c1b01019558007
  | 7, 9, 13 => 0x60781706c04c54007001b526417008040640070000605c0c0080706400700006c501b0101924000700006078172a01915400700006078171b419154007000060781706c04c4c0070001e5e41b01019114007000060781737804064007000060786106c04064007000060781706c1111c007000060301b044191640070004b0181706c192004d70001e05c1b46019114007000060781701c213880070001e05c1b01117114007
  | 7, 9, 14 => 0x605c1b01c591340070000607a2a01019798007000060781706c040671770001e05c0201c191140070000607817008040c40070004b0181e05dd101c1970004b0181e05c1b0101970000603004064550008d7000063780406490134007000060781706c042f8007000060781706c04940007000060781706c042f4007000060781706c0419c00700006c581700804064007000000180e05c07064006000060781700838200007
  | 7, 9, 15 => 0x6078177140706400700006c681706c04064007000060781706f190e0007000500181706c110840070000606c04064650008d7000060783001019154007000db0781b36819240007000060780c160040640070000603002010190000f70000694c1700804064007000060781706c11164007000066d417008040840070000607b1806c04064007000060781706c572000070000605cf106c04084007000060780c22004064007
  | 7, 10, 0 => 0x870181e05c07064007000060781b26819240007000060781706d5a200007000060781717004064007000060781701c210000f7000060786b06c040e00070000605c1b01010134007000060315d06c110640070000607817c7004064007000060786a06c040640070004b0181b010192404d7000870181e05ca1064007000066380c008040640070004b0181e05cca010197000060781701c19000237000060781771404c6c007
  | 7, 10, 1 => 0xd00781706c040e0cf700006031190080406400700006078170080b0e0007000060781781019154007000060781701cd3048007000065c41b044191340070000605c0241c04084007000061b80c06c04064007000060781700819218007000060780201038240007000060781706c04c74007000060781b024110e0007000067d817044191540070000605c3e070040640070000607817278e60640f7000060781701097154007
  | 7, 10, 2 => 0x605c9e008040840070000605c1b2a01913400700006078170081920000700006078171601106400700006c7c1706c04064007000060781706c594080070004b0180c06c02010197000060781706c38354007000060781b010572400070000605c1b1b4191340070000607817220110640070000607b1e01019240007000000180c06c110e0006000060781706c040656770000605c1b8a4191340070004b0181e05c39010197
  | 7, 10, 3 => 0x60781701323064007000000183e06c040e00060001e05c1b01019114287000060781706c070644170004b0181e05c5d0101970000607817c88040e0007000060781b3901924000700006078170088b064007000060781706d04164007000060781706d49064d87000060781b01019c84007001a20181e05c07064007000060781706f20064007000061b81702404064007000062381706c04064007000060781735c19200007
  | 7, 10, 4 => 0x60781706d2f0e0007000060781706c040648f70001e05c1b01079114007000060785b06c040647870001e06c1920090114007000060781706f19064007000060c01b010191340070001e05c040e0551140070005305c1b01019114007000060781b010973940070000607aea06c040e0007001de019b505c1b010197000060781b0115a2400070004b0181e05c1b01c217000068740c06c0406400749c060781701c190000f8
  | 7, 10, 5 => 0x6c401706c110640070000605c0c008040840070000607802010192400070000605c1b010971340070000605ce406455134007000060781707004064007000064f41700804084007000060781706f24164007000060781706c042dc007000060781706c041ec007000062881406c04064007000060786b06c04064007000060781706c042580070001e05c1b0111d1151b7000066fc1714404084007000061b81706c11064007
  | 7, 10, 6 => 0x60780c06c382000070000605cf406c110840070001e05c02010211140070000607817830040640070000605c02010210011b70000605c1b6b804084007000000180c06c110640060004b0181e05c1b244197000060781b398192400070000605c1b044192dc007000060781752419155487000060781b0d8040e000700006078170080b06400700006078d70101924000700006078a9010191540070000605ca206c04164007
  | 7, 10, 7 => 0x60789306c07064857000066e817008192000070000607b2506c040e00070000607817010591d4007000068f017008040640070001e0301b01c19114007000060780c06c040c4007000060780c00811064007000060781706c04208007000060789306c250648570000607817010721640070004b0781706c041644570000606c600d80406400700006c580c06c040640070004b21c1e05c73010197000060781706c19354007
  | 7, 10, 8 => 0x18170080411c006000060780c278040640f70004b019e00301b010197000060781701019c980f7000060783206c040640070000605c022c0040840070000607aab06c040640070001e05c0901c191140070004b0181e05c07064127000060781701c3865c0070001706c040e04d114007001c30b417010191540070000605c04065521340070000605c02010210e00070001e05c0406455114007000060780c06c83064007
  | 7, 10, 9 => 0x607b2c06c04064007000060781706c04cac007000060781706c04ca8007018170300201019000238000030781700804064007000060781706c04ca51b7000f5078f406c19200007000060781b01019ca0007000060781b013270e0007000060785b06c0406485700006078171e804164007000060784206c07064007001c30180c06c9a064007000060780438c552400070004b019bf05c1b010217000066d41706c040e08d7
  | 7, 10, 10 => 0x60301b044190000f7000065c41b01040134007000066d41706c110840070181e05c1b01038120008000060781706c04cb4007000060781706ca10e00070000605c1b52419135487000060781706c110c40070004b0181e05c1b1f4047000062a41b010191340070000605c3e06c25064007000060781706c250e0007000060301b0109a064007000060781b0d8040640070004b0181e05c1b0110b7000068ec1706c04040007
  | 7, 10, 11 => 0x60781706c04cc0007000066380c06c110640070000607817cbc040640070000605c0201021000cf7000060781706c3f2000070000605c1b012181340070032e0180c06c04064007000066e8170080b0640070000605c3e06c07064007000060781706c070e00070004b0181e2901b010197000066e802010192400070004b0181e05cc4010197000060781706c04084417000060780c06c19200007000000181e0e4040e0006
  | 7, 10, 12 => 0x60780406455194007000060781706c04394007000870181e05c7d01c007000060781706c04cc4007000060780706455240007000060781706c0438c0070000001817044211540060000607817278110640f700006079dc024040640070000605c1b18007064007000060781b3c819240007000000181706c600cc0060004b0181e3301b0ec197000060781706eb2064007000060781b0103857800700006078cc06c3b2f8007
  | 7, 10, 13 => 0x6030020101934c0070000606c0438c90134007000060781706c04ccc007002a50781706c0434c007000066d41706c040648d7000060798e06c040e0007000060781706eb6064007000060793a0a804064007000067081706c04064417000060781701c1965c0070000605c1b41c110840070001706c040644d114007000060781b0443824000700006030020a804064007003320181e05c1b0111d70000605c0201019084007
  | 7, 10, 14 => 0x180c010191d40060000605d5d01012134007000065c41b01059134007000060781b0103f2400070000605cf2064551340070000606c600d004064007000490180c06c04064007000060780c06c0b0640070000607817008a30640070000605c9e06c110840070000605c1b010211d4007000060781b03404064007001c30180c008040640070001e05c1b36819cdc0070000607b3606c04064007003350181e05c1bcd0197
  | 7, 10, 15 => 0x60781706c049111b7000060781706c9408400700006078170240b064007000060789306c04084857000060781716004164007000db0181e05c72064007000060301b010100008d7000060781b01019ce80070000607817011531540070000607817220041640070000607817ce4070640070001e0301b01021114007000060783617404064007000066d417328040648d7000060781701019ce0007000060781706c042bc007
  | 7, 11, 0 => 0x69581700804064007000060784206c04084007000064f41706c11084007000060781706c27010007000060793d02411064007000060781b01019cf80070000603004064551340070000605c1b008041e4007000060781b010195780070004b01817378040644d70000607817cf4040640070001e05c1b01038cf00070000605c1b01019404007000060781b0119b240007000060781706c04cec00700006030f000804064007
  | 7, 11, 1 => 0x1270181e05c1b1f40070001e3d01b01019cfc00700006078a406c042dc007000060301b010197e0007000000181e05c070642860000606c04064651340070000605c0c06c1108400700006078a406c04258007000060781b044192400070000607afb024040640070000606c0706490134007000060781732807064007000870181e05c192240070000607817084801540070004b36c1e05c1b368197000060781706c045e0007
  | 7, 11, 2 => 0x49078172c0040640070000605c1b010199508d7000060301b918110640070004b0181e05c1b268197000060782206c040640070000605c1b010195040070001e05c1b044211140070000605c1b044210011b70000607b4006c040640070017a078f406c04064007000060781b0d004064007000060781706c710840070001e2641706c040e000700006078170e425064007000061b81706c04164007000060781755c33154007
  | 7, 11, 3 => 0x4b0181e05c1b0105770000605c1b180040840070000605c11064551340070001e1501b01019114007000067081710c04064007000060301b00807064007000067500c06c040640070000605c1bad4040840070000607b4106c0406400700006078172cc191540070000605c3e06c040840070004b0181e05c02010387000060381701007064007000060781706cf80e000700006078170e407064007000060781701128154007
  | 7, 11, 4 => 0x181706c1111c0060000605ca206c192000070004b0181e05c1b390197000060780c00804164007000060781b06502240007000060781706c0407c0070000607817398190000f70000607817d0c07064007000060781706cb606400700006078171709a0640070000607817174070640070000605c1b01153134007000060781706c19d080070000607804084552400070000605c1b044210e00070000607817220040640f7
  | 7, 11, 5 => 0x607b4406c040e00070001e05c56010191540070000605c020101913c00700006031d1008040640070000605c1b0101960400700006078173100404800700006078171c8192000070004b0781706c192004570000605c1b08480134007000060795d150040480070004b0181e05c1b0115a7000060381706c040e0007000060781b410192400070181e05c0401c210000f8000067081706c040e000700006078170b804064007
  | 7, 11, 6 => 0x607817744070840070000605f4606c040640070004b0181e05cd7010197000060781706c040840070000605c1b011281340070000605c1b04421000cf70004b0181e05c020101970000607817008042f8007000060783006c04190007000060781706c04d140070000607817008042f4007000000180c160040640060000607935024040640070000607817064801d4007000060301b010110e00070000605c1b55c33134007
  | 7, 11, 7 => 0x605c1b0441908400700006264170080406400700006078171e819200007000060781706c04067487000061b81b024040640070001e0b41706c04064417000062881b010192400070000607817008c30640070001e05c1b01c591140070000607ad106c04064007000060781706c04d1c00700006078170081116400700087078171cc070640070001e26417328040640070004b0181e05c1b398197000060781706c40200007
  | 7, 11, 8 => 0x60781706c4720000700006078ac06c040640070001e05c1b0101011400700006780170080408400700006078041c8192400070004b0781b01019240457000060781b0101932c0070000605c1b3c811064007000060781706c19d2400700006078a906ca80640070000606c0408490134007000060781732804084007000060781717811064007000060781706c04b60007000068441700804164007000060301b0a811064007
  | 7, 11, 9 => 0x60781702c191d40070000607a89024040640070000607817d3404064007000060785f06c04064007000067800c06c07064007000060781b1f40d010007000061b80c008040640070000605ca900804064007000060780406475240007001c30180c06c110640070000607b4c06c04064007000060381706c0406400700006078ad06c040640070000607817278041640f7000060301b0441934c0070034b0781b01019d28007
  | 7, 11, 10 => 0x1e05c1b2a019114007000060787a010192400070004b0181e0301b010387000060781b01038d3c007000060780c14404064007000060781b01019d38007000060781706c0742c0070001e05c1b1b419114007000060301b00804084007000060797106c040e0007000171581b01019134007000060781b01040240007000060781706c3812800700006078170e404084007000060781b0a8040e0007000066fc1706c07084007
  | 7, 11, 11 => 0x60781b010472400070000605c02024040840070000607817378f206400700006078a406c070640070000c06c04064450008d7000060781731007064007000060781706f5206400700006078171740408400700006d440c06c04064007000db0181e06c3b0e0007000060781b010b4240007000060781706c38224007000060781706c04614007001840181e05c1b0101970000605c0201019d40007000060781706c59200007
  | 7, 11, 12 => 0x6d581700804064007003550181e05c1b0101970000607817008042dc007000060786b00804064007000060781701019d50007000060781b02438200007000060781701c19b280070000605c04100551340070000605f53010191340070001e0c01b01019114007000060780c01010154007000060789301038154007000060785206c940640070000614c9306c040640070004b019ba05c020101970000605c0252404084007
  | 7, 11, 13 => 0x60781701c196700070000607817144110640070001e05c1b010971140070001e05ce4064551140070000605c1b00811084007000060780c378040640070000005c0201021114006000060781706c042ecba70004b0181e05c07064557000060793d0240416400700006078170dc040640070004b0181e05c1b3c8197000065c41b06480134007000060781b01010194007000060781735c042dc007000060781706c042e4007
  | 7, 11, 14 => 0xd4078170080434c007000060781b010e3d600070000605c0201021000857000060781734804064007000000180c00811064006000060781706c0b1640070000607b5706c04064007000060781716019200007000060781b01059240007000d00781700804064cf70004b0181e05c1b0443870004b0180c00804064007000060781722019200007001f605c1b04419114007000066a402010192400070004b3d41e3d01b010197
  | 7, 11, 15 => 0x4b0181e05c1b0103f7000060780c06c111640070000607817d640406400700006030020101904800700006078171f45d01c007000060785206c040e00070181e05c0c01c190000f80004b0181e0301b010197000060780c06c042f80070000605c070644d0000f7000060780c06c042f4007000060781706c04ba00070180c06c04044190000f800087078171cc04084007000060797106c04064007000060781700819354007
  | 7, 12, 0 => 0x60301b010101340070004b0181e05c1b012c770000624c1b01038134007000060781737811064007000060781701c210480070001e05c04065521140070000605cde01c191340070000605c04164551340070000605c020103b0840070000605c04064211d40070000605c0404421154007000060781706c04476db70000607817758070640070000605c0201019194007000061b81706c192000070000605c02010196cc007
  | 7, 12, 1 => 0x614c1706c040e8007000060b417008040e0007000060781701019d6ee37000060781706d180e0007000060781706c19d680070000605c1b01040084007000870181e0300706400700006031d106c11064007000060785801019240007000060780c1700406400700087038171cc04064007000060788801019240007000060789302407064007000067800c06c04084007000060781706cdf0640070004b0181e05c1b0119b7
  | 7, 12, 2 => 0x1e2a41b010191140070000605c02010191e4007000f50181700804084007000066e86b008040640070004b0181e05c1b0441970000607817d740406400700006078020d804064007000060781706c112f8007000060781b010387540070004b0181706c070644d7000060781706c112f4007000060781b012ed240007000060781728c191d4007000060797906c040e0007000060781706c04d70007000060381727804064007
  | 7, 12, 3 => 0x6b301706c04084007000060781748004064007000068441706c11164007000060781706c04d80007000060781706c07324007000060781706c0462c007000060301b01019d4000700006078a406c04084007000061b81b010192400070000607817008070e0007000060781731004084007000060781706c04d7c007000060780c008192000070001e05c1b52419115487000064f46e024040640070000607b5e06c04064007
  | 7, 12, 4 => 0x60781706c255680070000607817010191544170000605c1b00804040007000060781700804394007000060781748c04064007000060781706c0715c00700363d881e05c1b01019700006078170080438c007000060781706c04d84007000060781717011064007000060781b01038ab4007000067801706c110840070002d05c1b01019b0400700006078cc06c3b084007000060797e06c040e0007000060785206c04064007
  | 7, 12, 5 => 0x1e06c0438c90114007000060781706c075680070004b0181e05c1b065027000060781706c0445c007000066d417008040648d7000060780c06c042dc007000060780c06c041ec007000060798e008040e0007000060781701007064287000000180c06c0b0640060000605c1b01019996217000060781706c04334007000060781706c040641870004b0181e05c040845570004b0181eb401b01038700017008040644d114007
  | 7, 12, 6 => 0x607817008a1064007000000181706c940840060000607817d94040640070000607817008250640070000605c1bd90191340070000605c1b04419d40007000d00780c06c04064cf7000490180c00804064007001c30180c06c04164007001ff0181e05c07064007000060781706c04490007000060780c0080b0640070004b0181eb481b0101970000605c02010211d4007000060781706c312000070004b0181e05c1b410197
  | 7, 12, 7 => 0x60780c06c19354007000d40780c06c0434c0070001e05d5d010121140070000607b6606c04064007
  | 8, 0, 0 => 0xdb0181e05c1b010590020000181e05c1b878040e0008000060789305c1b044190020000181706c0410019134008000060780c06c04064100020000181e24c1b010190e0008000000181e5f81b01019001c000181e05f6706c040640080001e05c1b0103b064450020000181e05c1b0101965c008000060781706c04067580020000181e05c0406459154008000068ec1e05c1b01019002000000060781700807064007000060782d05c1b010590020000181e06c0406455240008
  | 8, 0, 1 => 0x60781b010190cc900020000181706c0404419084008000db0181e05c1b55c19002000000060781706c04064287000060781706cca010190020000181e05c1b01019da0008000066d41e05c1b010380020000181e05d5d0101915400800006078177441b01c1900200070c060781706c04084008000060781706f39010190020003d41e05c1b01019114008000060781706c0434c210020000181e05c1b01019002db8000060792a05c1b010190020000181e05c1b01019954008
  | 8, 0, 2 => 0x607817d0c1b010190020000181e05c1b1740406400800006078172781b01038002000019bf0781706c04164008000060781706c39010190020007cc060781706c11064008000000181e05c1b0111d46dc000181e0301b010190008d8000060781706e1e01019002000000060781706c041e4007000000181e06c1920090001c00000060781706d1c064007000000181e05c040e055001c000000614c1706c04064007000067d81e0301b010190020000181706c0406459134008
  | 8, 0, 3 => 0x181e05c0406455001c00019b507817328040640080001e05c1b01019114005220000181e05c1b044190008d8000000181e0301b01c19001c000181706c040644d934008000d40781706c0406445002000019f60781706c11064008000060781706c0497819002000018175741b01019134008000066d41e05c1b010190020000004b0181e05c1b010597000060781706c04164800020000181e05c1bda4040640080001e05c1b0101924045002000000060781700804084007
  | 8, 0, 4 => 0x60781706c040e00046e00021c1e05c1b1cc04064008000060781706d57064800020000181e05dd106c04084008000060781706c04dac190020000181e05c1b012af064008000060781706d07010190020000181e05c0c06c040e0008000060793a05c0201019002000000060781702407064007000000181706c040e04d001c003d4060781706c0454c008000060793d05c1b0103800200012c060781706c0406421800006078174ac1b010210020000181eda81706c04064008
  | 8, 0, 5 => 0x60781b55c04064900020000181e05f6d06c04064008003350181e05c1b010190020003d41e05cf406c04064008000060781706c040665400200001a530781706c07064008000060781706c070641200200021c0607817008040640080001e3301706c0406445002000db0060781706c04064008000060781706c04474590020000181e05d90008040640080000607817008040640008e0000181706c040644db6800800006078172781b0101900200012c060781706c07064008
  | 8, 0, 6 => 0x60781706c040664b002000000060781706c044b0007000d00181e05c1b010bd0020000181e05cc406c04064008000060781706c040640046e00012c060781706c040441980000607817008040644d0020000181e6381701019154008000060795d1501b010190020000181e0b41706c1920000800006078170301b010190020000181e24c1706c04164008000000181706c040644d001c000181e05c04064550000f800006db81e05c1b010190020000181e4f41706c04064008
  | 8, 0, 7 => 0x605c1b010191340003e0000181e05c1b01019000418000000781706c040650c001c000181e0b41b01019240008000060781706c040659c0020000181e05c02010191140080004b0181e05c1b010191560000181e05c1b010190e0008000060781706c04064008d20000181e05c1b01038a90008000db0181e05c1b064800020000181e05c1b01019b28008000000181e0301b01021001c000181e05c1b01038000cf80004b340060781706c0406600070c1e0b41706c04064008
  | 8, 0, 8 => 0x60781706c0406400dbe0006e81e05c1b01019114008000000181e1501b01019001c000181e24c1b0240406400800006078170080401c190020000181e05c1b010210480080000605cde06c040644d0020000181e05c1b01019be800800006078177581b010190020000181e05c1b01019994008000db0181e06c04064900020000198e05c1b01019134008000000181e05c1b04421001c06078170301b010190000f90004b0181e05c1b010210020000181e05c02010da064008
  | 8, 0, 9 => 0x60781706c040670a0020000181e05c1b008040e00080000012c060781706c19201c000181e05c1b010590023d80000607817b2c1b0101900200012c060781706c04064338000870181e05c09010190020000181e05f7206c04064008000060781706c0416400236000019bf0781706c192000080000607a2a05c1b010190020000181e05c1b3c819134008000060781706f7101019002000019f60781706c041640080000607b7005c1b0101900200021c060780c06c04064008
  | 8, 0, 10 => 0x181e05c1b01010001c0018c060781706c04064008001ff0181e05c1b010190020000004b0181e06c04064907000060780c06c04064450020000181e06c0406480240008000060781706d1c010190020000181e4f41706c0442c008000000181e05c1b01c59001c00019bf0781b010192400080000607817b401b0101900200021c060781706c11064008000060781706d57010d3002000984060781701019154008000060780c06c040644d0020000181e24c1b01019000858
  | 8, 0, 11 => 0x60781706c11064450020000181e0301b01007064008001c30181e05c04064550020000181e05c04064d3154008000000181e05c1b2a019001c00019e00781706c71064008000060781706c04066d50020000181e05cf400804064008000000181e05c1b1b419001c000181e05c1b35c04064008000060781706c02010190020003d4060789306c04064008000060780c06c04368190020000181e05c1b47419200008000060781706c110644d0020000181e05c1b01c19084008
  | 8, 0, 12 => 0x19f605c1b04419001c00000060781706c0425c007000000181e05ce406455001c0012c060781706d57010198000000000605c02010210018000181e05c0901007064008000069e41e05c1b010190020000181e06c0447419240008000060781706c049201900200012c06d881e05c1b010198000000181e0c01b01019001c000781706c0406459114008000067801e05c1b010380020000181e24c1706c19200008000060781706c04064f9002000000060301b010190008d7
  | 8, 0, 13 => 0x1c30181706c040644d00200001b740781706c040640080000605c1b0101934c4d0020000181e05c1b1f404064008000065c41706c040644d0020000181e05c1b524040e0008000060781706c040650b0020000181e05c1b024040e0008000066e81706c0201019002000078175741b01019114008000060789306c0406490002000340060781706c07064008000066d41e05c02010190020000181e05c1bdcc0406400800006078173c41b01019002000019bf05c1b01019084008
  | 8, 0, 14 => 0x60781706c040e00021600012c060782d05c1b010198000060794f05c1b010190020000181e4a80c06c0406400800006de01e05c1b010190020000181e05c1b01019000788001bd12c060781706c040660000001e05c1b01038114007000060781706c0406737002000000060781701019548007000060781706c070645500200001b770781706c04064008000067801e05c1b010190020000781706c0406445dd8008000060781706f7501019002000534060781706c04064008
  | 8, 0, 15 => 0x60781706c040ec3800200012cdb0181e05c1b01019800006078cc24c1b010190020000181e05c1b02404064008000060781706c19200002360000181e05dd101019154008000060781706c04165b70020000181e3d00c06c04064008003630181e05c1b01019002000000060781706d4906548700006078177141b010590020000181e05c9e06ce6064008000000181e2a41b01019001c00019f60781706c19200008000060781706c041004d0020000181e05c9e00804064008
  | 8, 1, 0 => 0x60781706c04065cc0020000181e05c1b01019000858000000181e06c0438c90001c000181e05c1b6b804064008000067d81e06c04064900020003d4060781706c040e00080000607817de81b01019002000001c30b41706c04064007003790181e05c1b010190020000181e05c0c00804064008000000781706c0406445001c000000605c0201019134007000060793d05c0201019002000019bf0781714404064008000060781706d490101900200021c060781706c04164008
  | 8, 1, 1 => 0x607817008b0010190020000181e05c1b0102115400800006078170080406438002000018177441b010191340080020f12c060781706c04066000019b50781706c040fc0080004b0181e6d01706c04066000019b50780c06c04064008000000181e05d5d01012001c00340060781706c04084008000060781b01019240002360000181e05c1b0105913400800006078173d01b044190020000181e05c1b01011084008000060799105c1b010190020000181e05c02010190011b8
  | 8, 1, 2 => 0x60781706c04368590020000181e05c1b0102113c008000060781706c040640075e0000781706c04064450000f80004b0181e05c1b01019202000000060781b010191940070004b0181e05c1b7f804066000000060781b01c1924000700006078176ec1b010190020000181e06d570d804064008000000000605c1b044210018000181e05c1b0101915c008000060781706c04065d3002000000060780c010191540070004b019bf0781706c040660000181e05c1b01059114008
  | 8, 1, 3 => 0x1e05c1b01019116a60020000181e7701706c04064008000000181e05c1106455001c000181e05c1b010071640080004b0181e05c04064550020000000605c1b3c819134007000d40181e05c1b010380020000181e05c0201019000cf8000060781706c040e0900020000181e05c1b01019a50008000060780c2781b010190020000798e05c1b01019114008000060781706c040655a0020000181e05c1b01019c98008000066d41e05c1b044190020003d4060781706c04064008
  | 8, 1, 4 => 0x60781706c04065e600200012c060781706c0447419800006078172781b044190020000181e05c1b010191d4008000000181e05c1b08480001c0001aa90781706c04064008000000180c06c040644d001c000181e05c1b010210cc008000060793d0301b010190020000181edf41706c04064008000060781706c0406400df20000181e05c0406412154008000060781706c041c8190020000181e05c1b01038001488000000181e05c1b01153001c000181e05c1b01019dec008
  | 8, 1, 5 => 0x60793d05c1b044190020000181e0301b010190e00080004b0181e24c1706c040660000181e05c1b7b004064008000060781706c0406400bf600012c0605c1b01019134008000d40181e05c1b010190020000181e3301706c040e0008000000181e05c1b01128001c000181e05c1b1e804064008000060781706c040649000200021c060781706c040c4008000060793d05c09010190020000181e05c1b55c07064008000000181e05c1b55c33001c000181e0301b010190011b8
  | 8, 1, 6 => 0x60781706c0406686002000a94060781706c040e0008000060781706c040677f0020000181e05ce401019154008000060781706c040663e002000df8060781706c040640080000605c1b010190484d0020000181e05c1b06480354008000060781706c110640046e00070c066d41706c040640080000607afb05c1b01019002000000060781b0102124000700006078170301b044190020000181ea701706c04064008000060781706c040660e0020000000605c1b04419134007
  | 8, 1, 7 => 0x60781706c0406400e0600036c060781706c0706400800006078cc05c1b010190020000181ea881706c04064008000060781706c04064007d20000181e0301b01019000cf8000060781706c11064380020000181e05cf406c04164008000060781706c6001019002000e00060781706c04064008000060781706c73010380020000001e05c5606c04064007000060781706eb50101900200021c060781706c19200008000060782d05c1b01c190020000181e05c3e06c04064008
  | 8, 1, 8 => 0x60781701019155e40020000181e05c1b04419000cf800006aa81e05c1b01019002000a94060781706c04064008000060781706c0466c190020000181e4d41706c040640080000607817e081b01019002000000066d41700804064007000060781706d57010210020000181e05c1b16004064008000870181e06c04064900020000181e05c8806c04064008000060781706c04065f9002000019e00781706c0415c008000060781706c040643f0020000181e05c1b06480134008
  | 8, 1, 9 => 0x870181e05d5d010190020000181e05c1b6e004064008000000181e05c0416455001c000181e05c1b0111d048008000067801e05c020101900200070c1e05c1b01019114008000060781b010192404d002000c08060781706c040640080004b0181e05c1b01019236000019ba0781706c040e0008000000181e05c070640003dc0070c0605c0c06c04064008000066d41e05c1b010590020000181e05c1b06480114008000060781706c04066c100200012c067d81e05c1b010198
  | 8, 1, 10 => 0x60781700809010190020000181706c040644d7e00080000607817e0c1b010190020000181e05c9e06c041640080000012c060781706c07065c000181e05c0406421154008000060781b01019240450020000181e0301b00804064008000060782d05c1b010210020000000605c1b0104013400700006078f406c09010190020000181ea241706c04064008000066fc1e05c1b01c19002000000060780c06c04040007000000181e24c1b01038001c0018c060780c06c04064008
  | 8, 1, 11 => 0x3850181e05c1b010190020000181e05c0c06c04164008000060781b01007064900020000181e05c1b00811064008000000181706c041644d001c000181e4f41706c04164008000000181706c0404421001c000001e05c0201019114007003840181e05c1b01019002000019f60781706c042dc008000060781706c04065fd0020000000605c0c00804064007000066e81e05c1b010190020000181e05c0252404064008000db0181e05c1b010210020000181e06c0436819240008
  | 8, 1, 12 => 0x66fc1e05c1b01021002000019e00780c06c04064008000060781706c040e059002000340060781701019154008000060781bab80406490002000078177441b010191140080000607817008040ec190020000181e05c0404419154008000060789305c1b094190020000181706cf2010191340080000607817e181b010190020000181e05c9e06c040640f80000605c1b010190844d0020000181e05c1b01d1d064008000060781706c041640046e0000181e05c0201019000858
  | 8, 1, 13 => 0x607acc05c1b010190020000181e05c1b01019000688000060781706c04064470020000193d1b81706c04064008001c30181e05c1b011280020000181e05c5b06c04064008000f50181e05c02010190020000004b0181e05c1b01021700006078173d01b064800020000181e05c1b01021200008000060794f0301b01019002000000060781706c04064417000060781b01019243580020000181e0301b01019000788000060781706c04100190020000181e24c1706c07064008
  | 8, 1, 14 => 0x181e05c1b25019001c000181e05c1b0111d084008000000181e24c1b01019215c00019b50781706c19200008000060781700804064750020000001e0301b0101911400700006078f406c04064900020003400605c1b01019134008000060781706c04064590020000181706c0404419134008000060780c06d49010190020000181e0301b02404064008000067801e05c1b044190020000181e05c1b01059000cf8000060793d06c09010190020000181e05d5d06c040e0008
  | 8, 1, 15 => 0x18170301b04419001c000181e05cde0101913400800006078175741b01019002000350060781700804064008000067d81e05c1b01c19002000000060781706480154007000000181e1081b01019001c000181e05c1b52411064008000060781700804064900020000181e05c1b024110640080000607817010190cc5500200012c870181e05c1b010198000060781b02404064380020000181706c040645513400800006078171ac1b010190020000181e0301b01019000858
  | 8, 2, 0 => 0x4b0181e05c1b01019136000019b50781b01019240008002b30181e05c1b010190020000181e05c1b010198bc008000060781706c04067760020000001e05c1b04419114007000060781700804064005220000181e24c1706c04084008000060781706c0706400236000000060781706c710640070004b0781706c04064450020000181e0301b0103b064008000060781706c04066720020000181e06c0406490d2800800006e1c1e05c1b010190020000181e05c1b0101933c0f8
  | 8, 2, 1 => 0x60781706c04084100020000181e0301b0114e064008000060781b0103b06438002000000060780406455240007000060781706c02010590020003d4060780c06c04064008000000181706c6001019001c000181e05f8906c040640080001e05c1b01019048450020000181eba81706c04064008003880181e05c1b010190020000181e05c1b0441900085800000018170f81b01019001c00000060781706c040e000700006078172781b064800020000181e05c1b6b811064008
  | 8, 2, 2 => 0x60781706c192000046e0000181e3cc1706c040840080004b0181e05c1b010da0660000181e05dbb06c11064008000060789e06c04064900020000181e05c0c06c19200008000000181706c192004d001c000181e05c1b01021000ba8000060793d05c1b064800020000181e3301700804064008000060781706c360101900200012c060781706c040644580000607817010070640003e0000181706c0406433134008000060781706c04066da002000e28060781706c04064008
  | 8, 2, 3 => 0x181b010192404d001c00000060781732804064007000060781706c190e0800020000181e4f41b01019240008000066a41e05c1b010190020000181e6381706c040e00080000607817524041c81900200012c060781706c0401c198000060781706c04064e200200001ae40781706c04064008000060781706c040e00003e0000000607817744070640070000607b2505c1b01019002000000060781706c04064007000066fc1e1481b010190020003d4060781706c11064008
  | 8, 2, 4 => 0x66d81e05c04064550020000181e05c1b14404064008000060780c06c0406400522000019e00781706c04164008000000181e05c3901019001c000181e06c04064900011b8000d40181e0301b010190020000181e05c1b010210008d8000060781706c04066f30020000181e05d5701019154008000060781706c04064310020000781706c04064450038b8000060780c06c04064900020000181e05c7300804064008000067d81e05c1b010210020000181e05c1b01327064008
  | 8, 2, 5 => 0x67801e05c58010190020000181e05cde06c04064008000060782d05c040645500200001b8c0781706c04064008000060798e05c1b01019002000350060781706c11064008000000181e05c1b01c21001c000181e05c1b044192400080000605c1b01019135b3002000000060781717404064007000060781706c040640003e0000181e05c1b06480000cf800006078170101915400b8e0000181e06c0406438240008000060781706c040655e002000000060301b00804064007
  | 8, 2, 6 => 0xdb0181e05c0406455002000e38060781706c040640080000021c1e05c7301019001c000181e05c1b010190015f8000060781b010192400033e0000181e7581b01019240008000060781706c04066e000200070c060781706c04064418000060781706c04066a60020000181e05d1906c040640080000605c1b55c040644d0020000181e05c1b524041640080000607b8d05c1b010190020000181e3300c06c04064008000066e81e05c02010190020000181e05c1b02404164008
  | 8, 2, 7 => 0x60781706c192038f002000000067800c06c04064007000000181e05c0706412001c000181e0301b1cc04064008000060781706c040e00090e00021c060781706c070640080000607a7d05c1b010190020000781706c040642111400800006078cc05c1b04419002000700060781706c04064008000060781706c5c010190020000181e4d40c06c04064008000060781706c041640021600012c06078173d01b010198000000781706c0416445001c0049c060781706c07064008
  | 8, 2, 8 => 0x1c30181e1081b0101900200012c066d41e05c1b010198000060781706c0434c0046e0000181e05c0406455548008000db0181706c040644d00200000006078a406c04064007000060781706c070644d002000000060781731004064007000060781706c0491819002000000060781706c7d010007000060781706c0206480002000000060781706c0442c007000060781706c040ec590020000181e6281706c04064008000060b41706c040644d002000000066fc1706c04084007
  | 8, 2, 9 => 0x60781b0080406490002000018170301b010110640080000012c060781701019155c000181ed101706c04064008000060781706c040640090e000984060781706c04064008000060781701019200550020000181e05c1b55c04474008000060781706c0406400e460000181e05f9006c04064008000068441e05c1b0101900200000006078cc06c3b064007000066fc1e05c04064550020000181e05c9e010190000f8000060781706c73044190020003d4060781706c04164008
  | 8, 2, 10 => 0x1e05c1b010191544500200012c060781706c04cd01980004b0181e05c9e06c040660003401e05c1b01019114008000060781b01019b549000200036c060781706d49064008003920181e05c1b010190020000781706c04044191140080000607817008040645900200070c060781706c040e0008000066e81e0301b010190020000181e05c1b01019003058000060781706c0202c190020000181e05c1b01c19114008000060780c1881b010190020000181e05c1b010d30e0008
  | 8, 2, 11 => 0x607817e501b0101900200012c060793d05c1b0101980000605c1b010192004d002000350060781706c0416400800006078170111d064550020000181e05d5d008040640080033512c060781706c04066000000db0781706cda064007000060781706c2a010190020000181e05c1b01059240008000066e81e05c1b04419002000019e00781706c19200008000066fc1706c040644d002000e4c060781706c04064008000870181e05c1b010210020000000605cde01019134007
  | 8, 2, 12 => 0x60781706c048f8590020000181e24c1701019154008000000181e05c0201038001c0012c060781706c040651b8000060781706c040844d00200021c060381706c0406400800006078cc05c7a0101900200036c060781706c3b064008000060781706c0416400522000000060781706c9a064007001c30181e05c1b0101900200012c06078170301b010198000060781706c040674f0020000181e05ca206c04064008000060797105c1b010190020000004b0181706c040644d7
  | 8, 2, 13 => 0x60781706c042ec210020000181e3301706c04164008000000181e05c1b0115a001c000781706c0406433114008000060781706c040844500200012c060781706c04064388000000181e05c1b39019001c00e58060781706c040640080000605c1b00804064210020000181e05c1b52419200008000060781706c09064800020000181e05f9506c04064008000060785b0301b01019002000019e00781b01019240008000060781706cf001019002000000060781706c0415c007
  | 8, 2, 14 => 0x624c1706c040644d0020000181e05c02010193880080004b0181e05c1b0101933e000000060781706ce6064007000060781b5240406490002000000060781735c04064007000060781b024040649000200000006078170080406400700006078171481b010190020000181e05c1b06480000858000060781706c04368210020000181e0301b010191640080000605c1b01019135da0020000181706c044741913400800006078177441b010380020000001e05c1b06480114007
  | 8, 2, 15 => 0x6078177441b010190020000781706c0447419430008000060781b01019240002160009bc060781706c04064008000060781706c11064590020000181e0315d06c04064008000060781706c04065d50020000181e5e41706c04064008000060781706c73010590020000181e05d2b06c04064008000060781706c04064be002000140060781706c04084008000000781b0101924045001c000181e05c1b010192f400800006078173d01b01c190020000181e05c1b01007084008
  | 8, 3, 0 => 0x19ba05c0201019001c000181e6381700804064008000066d41e05c1b01c1900200012c0607817b401b010198003990181e05c1b010190020000181e05c02010190000f8000060781b0103b06490002000e60060781706c04064008000000181e0301b01038001c000181e05c04064550008d8000060797e05c1b010190020000181e05c1b6e004164008000060797106c040644d00200001b970781706c04064008000f50181e05c1b06480002000019f60781701019154008
  | 8, 3, 1 => 0x4b0181e05c1b008040660000181e05c1b69804064008000000181e05c1b04438001c00000f5078f406c040640070001e05c1b55c040644500200012c060781706c040e000800006078174640201019002000019ba0781706c04164008000000181e05c0706455001c000181e1b81706c04064008000f50181e06c0406490002000000060781706cf2064007001ff12c060781706c040660000181e05c0401c1904800800006e681e05c1b010190020000181e05d5d06c11064008
  | 8, 3, 2 => 0x60781706c0406622002000000060781706c0466c007000d40781706c04064d3002000350060781706c19200008000068741e05c1b01019002000000060781706c040fc00700006078173d01b010210020000181e05c9e06c07064008000060781706c19200900020000181706c040644d0008d8000060781706c040e012002000000060780c06c04064007000060781706c04064b70020000181ec401706c04064008000067d81706c040644d00200021c060781706d18064008
  | 8, 3, 3 => 0x60781706c0406400e6e0000181e06c0406490002fd8000060781706c04064120020000181e05c1b01c190011b8000d40181e06c040649000200001b160781706c040640080000605d5d2881b010190020006d41e2641706c0406400800006078170301b01c190020000181e05c1b06480dfc0080017a0181e05c1b01019002000000060781706c11064007000000181706c070644d001c000181e4f41706c070640080004b0181e05c1b010190020000181e05c1b01019cfc008
  | 8, 3, 4 => 0x60781706d0701021002000000060781706c19408007001c30181e05c1b268190020000181e05c1b01c190e0008000000181e05c0408455001c000181e05c09010190000f8000870181e05c1b010190a200012c067801e05c1b010198000060798e0301b010190020000181e05c1be700406400800006078cc05c1b064800020000181e06c0406490001488000060780c06c040640003e00001a530781706c04064008000066d41e05c1b0102100200036c1e05c1b01019114008
  | 8, 3, 5 => 0x60781706ce40101900200012c060781706d49010198000060781706c070640033e00012c060781706c09010198000060798e05c1b04419002000d8c4b0181e05c1b0101980032e0181e05c1b010190020000181e05c1b1cc19200008000060798e06c04064380020000181e3301b0101924000800006078172781b010210020000181e05c1b044190000f80034b0181e05c1b010190020000181e05c1b01019394008000060781706c0438c19002000000060781706d04064007
  | 8, 3, 6 => 0x1c30181e05c020101900200021c060781701019154008000000181e05c041c819001c000004b0781706c040644570000607b9d05c1b010190020000181e05c020101934c008000000181706c040844d001c000781706c0406480114008000060793d05c1b010210020000181e05c1b01019c6c00800006078175741b010590020000181e05c1b010190038b8000d00781706c040640033e0000181e05c020a80406400800000018172881b01019001c006fc1e05c1b01019114008
  | 8, 3, 7 => 0x4b0181e05c1b0103b0660000781706c0406445a780080000607817010191544d002000019ba0781706c19200008000000181e05c7a01019001c0001a3c0781706c0406400800006078173c002010190020000181706c040644d002218000000181e05c1b01040001c000181e05c1b010210011b8000000181e05c0406475001c0012c060781706c04064858000060781b1cc0406490002000124060781706c0406400800006078177281b010190020000181e05c0c06c04084008
  | 8, 3, 8 => 0x60781706c0201c190020000181e7501706c04064008000060781701019154450020000181e05c5406c040640080004b3d4060781706c0406600021c0605c1b01019134008000060781706e46044190020000781706c0447419114008000060781706ea0010190020000182d05c1b00804064008000000181e05c1b01047001c000181e05c1b010190039e8000060781706c04065f80020000181e7481706c04064008000060781706e9f010190020000181e05c1b010210e0008
  | 8, 3, 9 => 0x60781706e4801c190020000181e0301b0101934c008000060781774402010190020000181e05c0401c19154008000000197106c040644d001c000181e05c1b3c804064008000000181e06c0901038001c000181e0301b0a804064008000060781706c040642100200001b9f0781706c04064008000066d41706c04064002360000789305c1b010191140080000607817010da064550020000181e05c1b01021000cf8000066e81e06c0406490002000000060781706c04164007
  | 8, 3, 10 => 0x186e05c1b01019001c000181e05c040675b1540080004b350060781706c040660000181e05c1b01038154008000060781706c041640003e00012c060781706c04064908000060781706c04e84190020000181706c040644d114008000060781706c04067290020000181e05c1b011e8064008000060781706c04067a0002000340060781706c040e0008000000181e05c5801019001c00000060781722004064007001c30181e0301b010190020000181e05c1b010110e0008
  | 8, 3, 11 => 0xd00181e05c1b010190020000181e05c1b008040840080000605c1b010070644d0020008e40605c1b01019134008000000181e06c040ec38001c00019e00781706c07064008001c30181e05c1b0441900200012c060781706c04065488000060781706c11064d300200012c060781706c040660e8000069581e05c1b010190020000181e05c1b06459200008000060781706c7d01c190020000181e05c1b012440e0008000060798e05c1b010590020000181706c0436819134008
  | 8, 3, 12 => 0x607a7d05c1b010590020000181e05c1b02407064008000060781706c040645500200012c06078cc05c1b01019800006078cc05c1b010be0020000181e05d5d06c192000080000697c1e05c1b010190020000181e06c0406459240008000060781706c04065f00020000781706c04064450008d800006078170c01b010190020000181e05c1b01019e8800800006d441e05c1b01019002000000060780c00804064007001f60781706c0406445002000018170301b010190008d8
  | 8, 3, 13 => 0x60795d06c04064900020060781706c04044190000f9000060781706c04066150020000001e05c1b01c19114007000000181e05c1b01031001c00000060781700811064007000060781706d04010190020000181e031d106c040640080004b0181e05c0201019002000000060781706c38200007000060781706c04065020020000181e05fa306c0406400800006078173d004064550020000181e05c1b010380cc008000060781706d4901c190020000181e05c1b01019910008
  | 8, 3, 14 => 0x870181e0c01b01019002000018173d01b0101913400800006078172a41b010190020000789305c5606c0406400800006e901e05c1b01019002000019b5078170101915400800006078177441b044190020000181e80c1706c04064008000067801e05c1b01021002000000060781b01038240007000068441e05c1b01059002000c084b0181e05c1b010198000000181e05c9e0101903dc0012c060781706c73010198000060781700804064120020000181e05c1b01c19000858
  | 8, 3, 15 => 0x781706c0408445001c0001b560781706c04064008000000181e05c1b02c19001c000181e05c1b010e3240008000000181e06c0406490001c000181e05c9e010191540080004b019ba0781706c040660000181e05c1b52404084008000000181e4f40901019001c000181ee941706c04064008000060781706c09010210020000181e05c04abc19154008000060781706c04067500020000181e05c1b0101945c008000f50181e05c1b01c19002000000060781706c19200007
  | 8, 4, 0 => 0x60781703004064550020000181e05c1b864040640080000001817010191544d001c000181e4f41701019154008000060798e05c1b064800020000181706d5718004064008000060781706c0408400216000000060780c06c11064007000060781706c192000003e0001240607817008040640080004b0181e0301b0101900200070c060781706c04164008000066a41e06c04064900020000181e05c1b010d3164008000060781706d5701038002000019b505c1b01019134008
  | 8, 4, 1 => 0x60798e06c04064900020000181e05c1bb6404064008000060781706d5701019002000019af0781706c04064008000060782d05c1b010380020000181e06c04064900000f80004b0181e05c1b04419002000018172781b01019134008000060781b010192415e002000350060781706c07064008000060781706c040ec210020000181e05c1b010191940080000607817010191540046e0000181e05c1b01c19240008000060781706c04065b30020000181e0301b01019048008
  | 8, 4, 2 => 0x60781700804064210020000181e05c1b01019002e380000605c0c06c040644d0020000181e05fa606c04064008000064f41706c040644d00200036c060781706c040e0008000066d81e05c1b01019002000000060781700804164007000060781706c044741946e0000181e05c1b1f004064008000060781706c11064120020000181e05c1b010191e4008000f50181e05c1b01021002000019ba0786b06c04064008000870781706c04064450020000181e05c0406438154008
  | 8, 4, 3 => 0x605c1b010190e04d0020000181e05d57174040640080000607a2a05c04064550020000781706c0406445ea000800006e9c1e05c1b010190020000181e05dd106c041640080026f0181e05c1b01059002000019bf0781706c94064008000066d41e05c1b010192360000181e05c0406455000cf8001bd0181e05c1b01019002000001c30180c06c040640070004b0181e05c1b010191660000781706c040644d1140080000605c1b010191340046e0000181e3301706c07064008
  | 8, 4, 4 => 0x60781706c040e0800020000181e05c0406455c48008000000181706c0201021001c000181706c0406665134008000060781706c04084005220000181e05c1b01019ea8008000066fc1e05c1b01038002000720060781706c04064008000060781706c7301c19002000350060781706c040840080004b0181e05d5d06c040660000181e05c1b01038338008000db0181e05c1b010190020000181e05c1b01021240008000060781706c1920000e46000ea4060781706c04064008
  | 8, 4, 5 => 0x20f0181e05c1b010190020000181eeb01706c04064008000066d41e05c1b2a0190020000181e6d01706c04064008000000181e0301b01059001c000181e05c1beac04064008000060781706c04064000a20003400607817008040640080000607a8905c1b01c190020000781706c0401c1911400800006078170080404419002000000000180c008040640060000605c1b010191340033e0000004b0181e05c1b010387000060781706ce406455002000000060781714404064007
  | 8, 4, 6 => 0x181e05c1b010be001c000181e05c1b01021418008000000181e05c1b010bd001c000181e05c1b7f804064008000060780c06c0406421002000019ba0781706c07064008000066fc1e05c1b0101900200070c060781706c1920000800006078177641b01038002000000060781737804064007000060781706c04065520020000181e05c1b064d3200008000060781706c044b0190020000181e3301706c04084008000060781700804064550020000181e05c1b0111d0011b8
  | 8, 4, 7 => 0x60781706c040669e0020000181e05c0c06c040400080000624c170f81b010190020000181e24c1706c040e0008000060781706c1106421002000000870181e05c07064007000000181e05c5c01019001c0070c060781b01019240008000060781706c04048590020000181e05c1b1cc04084008000060781b0101934c90002000000060781706c1116400700006079d405c1b0441900200012c060781706c041640080000012c060781706c04065c000181e05c1b0111d0e0008
  | 8, 4, 8 => 0x6078175741b010120020000181e05c1b013ad064008000067801e05c04064550020000181e0301b01011064008000060781706c04164e500200012c060781706c040640f8001de0181e05c1b010190020000181e05c1b0111d064008000000181e05c0206480001c000181e05c1b0101933c8d8000060793d05c1b1b4190020000181e0381706c0406400800006078170080406433002000019c20781706c0406400800006078177641b010190020000181706c0201019134008
  | 8, 4, 9 => 0x181e0080406490001c000181e05dd106c19200008000060781706c04064a70020000781706c0406445ebc008000060780c06c0406455002000019ba0781706c04084008000060789305c1b01019002000019ba0781706cf8064008000000181e05c1b010b7001c00000060786b06c04064007000060781706c0406400be60000181e05fae06c04064008000066d41e2a41b0101900200012c060798e05c1b010198000d00181e0301b010190020000181e05c1b01038040008
  | 8, 4, 10 => 0x67801706c040644d0020000181e05c1b01019040008000060781b01019241d5002000019f60781706c040e0008000060781752404064550020006d41e05c1b01019114008000d00181e05c1b04419002000bf0060781706c04064008000000181e05c1b064d5001c000181e05c0901019154008000003501e05c1b010d3001c000181e05c1b01059c6c008000060781706c0706459002000000000180c06c11064006000003401e05c1b0101933dc0000006078170080b064007
  | 8, 4, 11 => 0x1e05c9e06c0406445002000000060781b0d804064007000060781b01019242ad0020000181e3cc1706c04064008001f30181e05c1b010190020000181e05d5d06c07064008000060781701019155cc0020000181e05c040645500085800006078175741b284190020000181e05c1b01019000ba8000060781706c040e0970020000181e7441b01019240008000060781706c040e0002360000181e05c1b0441915400800000078170101915445001c000181e24c170e404064008
  | 8, 4, 12 => 0x5c1b0101913445001c000793d05c1b01019114008000060781706c04064002360000000605c0201019084007000000181e05c1b010e5001c00000060781706c0438c007000067d81e05c1b010190020000181e05c1b0102111c008000060781706d9d010190020000181706d49010191340080000605c1b024040644d002000000060781706c070e000700006078170103b06455002000000060780c06c19200007000060781700957010190020000181e0301b010190cc008
  | 8, 4, 13 => 0x181e05c1b28419001c000181e0b41700804064008000060781706c04067b1002000000060781706c250640070001e05c1b010191140046e0000181e05c1b01021164008000060789305c1b0101921600012c060781706c192000080000605c1b01019134002160000181e05c1b010190023d800000019b505c1b01019235c00000060798e06c040e00070001e05c0c06c04064450020003d40607817010191540080000607bb005c1b010190020000181e05c1b0101925c008
  | 8, 4, 14 => 0x4b0181e05c1b0101934e0003d40605c1b01019134008000060780c06c04064650020000181e05c0406455798008000000181e06c1106490001c000181e05d5d06c04084008000060781706c040640036200012c060781b01019240008000db0181e05c02010190020000181e05cc706c04064008000000181e06c040655e001c000781706c04064381140080000605c1b0103b0644d002000000060781706c07064007000060781706c19048800020000181e05c4206c04064008
  | 8, 4, 15 => 0x1120181e05c1b010190020000181e05c1b01c190000f8000d00181e05c1b0105900200070c0607817170040640080000607817ecc1b010190020000181e05c0406455001488000060781706c04044590020000181e0301b55c04064008000d40181e05c0406455002000019b505c1b00804064008000063305305c1b01019002000019f50781706c04064008000060781b01019048900020000181e05c0406455240008000060781706c0406400eca00012dc30181e05c1b010198
  | 8, 5, 0 => 0x605c1b010192404d002000000060781706cf8064007000060781700804064800020000181e05c1b55c11064008003320181e05c1b010190020000001e2641706c0406400700006078175740406412002000019bf0781700804064008000060781706c04164550020000181e14c1706c040640080034b0181e06c04064900020000181e9d81706c040640080000607bb405c1b0101900200021c060781701007064008000060781b010e3064900020000181e6381706c07064008
  | 8, 5, 1 => 0x60793a05c1b01019002000000060381706c0406400700000019c205c1b01019001c0036c060780c06c04064008000060781706c0406400886000018170301b00804064008000067d81e2901b010190020000181706c040644d001488000000181706c1106421001c000181e05c1b01021388008000870181e05c1b010380020003500605c1b01019134008000060782d0301b01019002000000060781706c0408400700006078cc05c04064550020000004b0181e05c02010197
  | 8, 5, 2 => 0x60781706c040640008e0000181e05c1b52419001488000000181e05c1b16480001c00000060781706c7d01c007000060781706c04064d50020000181e05dc506c04064008000060781706c040cc59002000000060301b0101106400700006078171cc04064550020000181e0b41706c11064008001270181e05c1b010190020000181e05c020100b064008000060781706c040e04d0020000181e05c1bed4040640080001e05c1b008040644500200012c06078177441b010198
  | 8, 5, 3 => 0x60789305c0201019002000ed8060781706c04064008000060781706c19084800020000181e6381706c04084008000060781706c040e0450020000181e05c1b010d3048008000060781706c041651700200036c060781706c11064008000870181e05c1b010190020000181e05c1b010210000f8000060789305c1b0115a002000018cc05c1b01019134008000060781706c04065530020000181e05d9006c04064008000066e81e05c1b010790020000181e05c020111d064008
  | 8, 5, 4 => 0x66e81e05c04064550020000181e0301b0101920000800006edc1e05c1b01019002000000060797106c040640070000605c1b1cc040644d002000000060781706c19128007000d40181e05c1b0111d0020000181e05c1b06480e80008000060781706c040644d0020000181e05c1b010194a0008000000181e06c0416490001c00019bf0780c06c04064008001a20181e05c1b010190020000181e05c1b010da0e0008000060781706c041666e0020000181e05c1b55c190cc008
  | 8, 5, 5 => 0x2390181e05c1b0101900200070c060781706c07064008000d00181e05c1b064800020000181e3301706c3b0640080000012c060781706c11065c000181e05c1b01c1934c00800006078172901b01019002000019bf0781706c11064008000060781706c04064bb0020007801e05c1b01019114008000060781706c04067a80020000181e06c0406421240008000000181e05c1b06489001c00019e005c0c06c04064008000060781706c0401c380020000004b0181e0301b010197
  | 8, 5, 6 => 0x3b80181e05c1b01019002000140060781706c04064008000067d81e05cd70101900200021c060781727804064008000060781706c1920055002000019f60781700804064008000000181e1481b01019001c000781706d4901019114008000066e81706c040644d00200001a280781706c040640080001e05c1b024040644500200012c060781706c04064128000060781706c040e1970020000181e0301b0111d064008000068ec1e05c1b010380020000181e05c1b55c04164008
  | 8, 5, 7 => 0x6078173d01b010380020000181e05c1b0451d064008000060781706eae010190020000181e05d5d06d57010008000060781706c040675b002000000060797906c040640070001e05c1b0101911400216000000060b4170080406400700006078930301b01019002000000060781706d18064007000d00181e06c04064900020000181e05c1b013b9064008000000181e05c1b01117001c000181e05c1b06480408008000060781b01011064900020000181e05c02010190008d8
  | 9, 0, 0 => 0x181e05c1b010190008580001e05c1b010191140070181e05c1b524040640080181e05c1b02404064008019e00781706c040640080181e05c1b008040640080181e05c1b01019000cf80181e05c1b010190e00080181e05c1b010190011b80181e05c0c06c040640080000605c1b010191340070181e4f41706c040640080181e05c9e06c04064008000060781701019154007019b50781706c040640080181e05cf406c04064008
  | 9, 0, 1 => 0x70c060781706c040640080181e05c1b0101934c0080181e6381706c040640080181e05c1b010190000f8000060781706c04064007000060781706c040e00070181e05d5d06c040640080181e05c1b01019164008019ba0781706c040640080181e05c1b1cc040640080181e3301706c040640080181e05c1b01019001488350060781706c040640080181e05c1b010192400083d4060781706c040640080181e05c1b0103b064008
  | 9, 0, 2 => 0x181e0b41706c040640080181e05c1b55c04064008000060781b01019240007000060781706c192000070181e05c1b010190cc0080181e05c1b01019154008340060781706c040640080181e05c1b010110640080181e05c1b01019084008000060781706c041640070181e05c1b01019048008000060781706c1106400712c060781706c04064008000060780c06c040640070181e05dd106c04064008000060781700804064007
  | 9, 0, 3 => 0x181e05c1b010070640080181e05c1b010da0640080181e05c1b010191140080181e05c1b0101913400821c060781706c04064008000060781706c04084007000060781706c070640070181e05c1b010190008d8019f60781706c040640080181e24c1706c040640080181e05c1b0111d0640080004b0181e05c1b0101970181e05c1b01019200008019bf0781706c0406400836c060781706c04064008
  | 10, 0, 0 => 0x60781706c04064007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x780f0003c01e00c000fc0000000000ffffffffffc0000038000000003f0000000e0f078079e33cc1cf1c78e3303bf00000000003ffffffffff00f380f8000000e0fe0000003c3c198000000000000000000ed03ffffffffff00000000000000
  | 0, 1 => 0xe03e07f0fc00000000000000380f8000000fffff800003c3c198007ea00000001fb600ed0fff00000000ff000000003fc00000000000003c000000000f000e000000000cdb66daab830e00007f000380001fc000f00c660000000000f00000003b7c
  | 0, 2 => 0xffc007ff003fc001fff00ff0c000000000000f1800000003c003800000000336c00000e0c3e600000000e0000000003f401801800000003c60000000cf000e019832000cc06602838321e01e00000073c70000000ef0660000000000000000003b40
  | 0, 3 => 0x19b800000000330000000edc3ffffe00000fffff800003ffc1980066a000000019b600ed0b80f8000000e0000000003c00e03e07f0fc383f81fc0f0f0fc78078000001c00000000038019b9966aca80336d9b6aaedcb80f800000000000000000000
  | 0, 4 => 0x19b9900000003f6c00000edf066001e000000000780003b431e01e78cf3070001e38000e0c00e000000000fdb00000383ce03e0000000000000000000038000000000ff0007ffc03c0019b990000000336c00000edc078000000001cf000000003bc
  | 0, 5 => 0x1e01e78cf3070000000000e0380f81fc3f0e0000000003c0000000000003ffffe0000000038000000000e0000000003c00198180000000000000000ed038000000000e0000000003c00000007e000000001fb600e00f80f81fc3f000000000000000
  | 0, 6 => 0xe03e000000383fec00000f0f07e001fb8001c0007ef803bc3e00000000038000000000f0007e000000001c000000003bc018018608c2003061830880ccb8000000000ff000000003c0000380660c800336d9b6aae0cb80001fc000ff0007ffc03c03
  | 0, 7 => 0x19b9966aca80336c00000edc3ffffe00000ff000000003fc019b9966aca803f6d9b6aaedfb8000000000e0f00000003c3c1e00078c00070001e38000e0c660600000000c18000003b70e03e07f0fc380001fc000f00c660019a8000000066d803b42
  | 0, 8 => 0xe6466fffffffcc93fffff123c00001e03c000f1878c32003fffffffffffc0000000000ffffffffe00000ffcdb000003ff0e03e000000383f8000000f0f3ff00000000ff0007ffc03fc0fffff8000000000000000000066e65fffff00cdb7fffffb73
  | 0, 9 => 0x336c00000000380f8000000e0fe0000003c3c000007ffffc00001fffff000c78f87e30331c0e3f8e0cc38300000000003ffffffffffffff87f87fffffe30e3ffffffc43e03e0000003fffffffffff0f3ffffffffff00000000003b40
  | 0, 10 => 0x19b9966a0000336d9b600edc80000000000ff0007ffc000001fc1f80f03c7c07e03f0f0f03e6001fe800e00007fd803f43ffc1e000003ffc7000000fff3ff0019a800ff00066d803fc2e03e0660c8383f81980a0f0f866e6400000fffffffffffb70
  | 0, 11 => 0xffc1e000003fc00000000ff0380001fc000e0f007f0003c3f003807e0f8003f01f80e0e0ff80f8000000e0fe07f03c3c3cffffffffffffc00000000ff0000e019832000cdb66daabb72e6466995357fcc9264955123780f81fc000e0fe07f0003c3f
  | 0, 12 => 0x19b990000000336c00000edc078079823081cf1c0000003bc003fffffffc03ffffffff00fc00001980000000066d803802ffc00000003ffffffffffff000000000000ff000000000000ffc00660003fc00198000ff087ee7c000001cfdf000003bfc
  | 0, 13 => 0x1fc1f80f03c7fffe03fff0ff3fff8000000fffe0000003ffc1e00078cf0073c01e38c00efc66e640000000cdb000003b70ffc007f0003fc001fc000ff0fff079e33ccff000000003fc0000000000000336c000000003ff001ffc0000000000000000
  | 0, 14 => 0xf980066a003800019b600fd0b80f8000000e0fe0000003c3c1fc1ffffffc7c07ffffff0f0c660000000000cdb66daabb400000000000383f81fc0f0000380f81fc3f000f0078030003f1e01e78c00073c71e38000efc780780000000f0000000003c
  | 0, 15 => 0x1e01e78cf3003c000000000f07f07e000001ff1f8000003fc19b997eafa803f6dfb6eaedff80e01fc320e0cc07f0283c3319b9966aca80000000000ed0380001fc3c0e0f007f0303c3f19b99660c800336d980a0edcbff0000000000000000000000
  | 1, 0 => 0xe03e07f0fc3fffffffffff0ff80f8000000e00e0000003c00ffc007ff0000000000000000380001fc000e00007fd803c031e000780f0073c01e00c00efc00e019832000cdb6602838321ffe000ffc07ff8003ff00ff387f861cc33e30e3871ccfc40
  | 1, 1 => 0xffffffff0000000000000000380f8000000fffff800003ffcfffff80000000000000000003ff00000000ff000000003fc00000000000073c71e38cc00f000ffe003ffff0007ffc0003cfffff87f0fffc3fe1ff3fff0380f81fc3f0e0fe07f03c3c3f
  | 1, 2 => 0xe67ff995fffffffe649ff12f466001820000000060c003b421ffff80fffc03ffe000ff0ff078079823081cf1c60c2203beffffffffffffc001fff00ff0c78079e33cc000007800000031e01e00000073c71e38cc0efc00ffe003ff00fff8003fc03c
  | 1, 3 => 0x1e01e00000073c70000000ef3ffffffffffe0fe07f03c3c3f0000078000003c01e000000fc00000000001cf1c00000003c1f81e00000073c7000000eff078078000001cf1c78e3303bc00000000003ffffe0000000007f07ffffff1f004fffffc3c3
  | 1, 4 => 0x1ffff80fffc7fffe03fff0ff078079e30001c00078e000383e6799195cabff36c649aa12c7ff001e3000ff00078e003fc31fc1ffffffc7fc7ffffff0fffe6fe400000e0ffb000003f7c18018788f2003c61e30c80cfc00e019832000fc066028383e
  | 1, 5 => 0x19818608c200306183088edc878079820001cf1c60c0003beffc00000003fc00000000ff03ff00000000ff0007f0003fc01e01e600c0073c71800800ef8000000000000f0078030003cffc007ff003fc00000000ff0078079e33cc1cf1c0000003bc
  | 1, 6 => 0x19b99608c200336d83088edc878078000001cfdf66daa83bce1fe1873fff8c38e1c7fff10066ffe0000000fff800003b7c1fc1f80f03c7fc7e03f0f0ff00000000000ff00000000000006786e65c947f313989a5e2c80000000000e0fe0000000000
  | 1, 7 => 0x1e01e00c03073c700380c0ef0660619ab0800c1866da23b7219b9966aca80336d9b6aa00006619b9a8d500324e6d957b4effffffffffc0336c00000edc066e640000000000000000000e67ffffffffffffffffff12fc00f87fffff00ffffffffc03f
  | 1, 8 => 0xfe0007fc003f0001ff800fe0f80f800000000f0000000003ce03e0000003fff8000000f0f380f81fc3f0e0ffb7fdbebc3f18018608c2003c61830880cfbff00000000fff00000003ffcfe0007fc003fc001fff00fe0f80001fc000ff0007f0003c03
  | 1, 9 => 0x60001820000000060c00030219b99000ca80336c000aaedc3ff079fffccfff1c7fff33fff003ff873ffc03ffe1c7ff00f380f81fc3f0e0fe0000003c3c19b99600c000336d80080edcbffffe00000000007ffffc003
  | 1, 10 => 0xe03e0780f0383f81e00c0f0fc66e659800000cdb660003b72e1fe18000038c38e00000f10066e659ab2afffffffffffb72000000000000336d9b6aa000380f8000000e0fe0780303c3c003e1fffffc0038ffffff000fffffffffffffffffffffc000
  | 1, 11 => 0x1e01e00000073c70000000ef380f81fffffe0fe07fffffc3f00380660c800336d9b6aa000380f81fc3f000f0000000003c1e01e78cf33ffffffffff0efc00000000001cf1c78e330000e1fe19f73df8c38e7cf77f10478079e33cc00000000000000
  | 1, 12 => 0xe03e066000383f8198000f0f878079e33cc00f0078030003fe6400195003fc0006490012047f07fe3fcf1ff1ff8ff3c3ff19bffe6affc03fff9b6ffedf800e000000000cc0000003830003807e0f8003f6dfb6eae0ff99ffe057fffffff8127fc4bc
  | 1, 13 => 0x7ffffffffffffffffffc7f07ffffff1f01f80fc3c3c3ffc0078c003fc00000000ff007e001e30001c00078e003bc3003ff800ffffc001fff00ff0fe6001fc000e00007f0003f431fc1f80f03f83f81fc0f00f03e6f8000000e0fe0000003f7c
  | 1, 14 => 0xe03e07f000383f81fc0f0f0ffff001e0000ff000780003fc3ffc007ff003ffffffffffff0c0000000000ff0007ffc00000fff997ff003ff36dfff00ffcc78079fffff1cf1c7ffffc3bffe3fe000003f3ff000000fef3ffffffffffe0fe0000003c3c
  | 1, 15 => 0x1e01e00000073c70000000ef07e0019a8001c00066d803bc2ffffffffffffc3fffffffff0c00ffe003ff00ffffffffc03f19b99780f0003f6de00c0edffff00000000ff000000003fc018018608c200336d9b6aa0cc878079e03c01cf1c7803003bf
  | 2, 0 => 0x1fb9f78cf3073f7de38cceffc600600000000c18000000330e001fff003f8007ffc00ff00c78079e33cc1cfdf7efbb83bf1981866ac20000019b600ed0b80f801c030e00e00700c3c00000007ffffc03ffffffff00fc00ffe03fff00fff80fffc03c
  | 2, 1 => 0x1e00078c00073c01e38000efc60061e03c000f1878030033f198007ffffc00001fffffed0c000000000000cdb66daa800019b8066ac80033019b6a0edc8660019800000000660003b42000007e0f0003c01f80c0e0ffff1fe67cdfff3249925547cd
  | 2, 2 => 0xe6466800003fcc9200000123380f8000000e0fe0660283c3c19bfffffffc03ffffffffedfc000018030000f0060020003e198007eaf0003c01fb6c0edfc00e0198320fffffffffff83219b990000000336c0000000039919a654d500cdb66daa848d
  | 2, 3 => 0xfe3fe000003ffffe00000fef0660019ab0000c0066da03b72ffffffffffc0336d9b6aaedc878079e33cc1cf1c78e3303bf19b9966aca80000000000000000001e03c000f0078030003ffe3fe78cf33f3ff1e38ccfefc00001e03c01cf1c78e33003f
  | 2, 4 => 0x780f03ffffffffff00fc78079e33cc00c1860c2203321e01e00000073f7c000000ef0660619a80000c1866d803b72e00007f0f0380001fc000f00f80f8000000e0fe07f03c3c3fffffffffffc00001fffffffff80f81fc3f0e0cc07f0283c33
  | 2, 5 => 0x18000788f0003c01e30c00cfc66e640000000000000003b401e01e0730cc73c701c7330ef066e659ab2a00cdb66daabb72f9bf97f0fc383fedfc0f0fdffffe659ab2affcdb66daabff219b80660c8003301980a0edc866e640000000cdb66daabb70
  | 2, 6 => 0xe03e000000383f8000000f0f078079e00001cf1c7800003bffffe07f0fc3fff81fc0f0fffc78078000001cf1c60c2203bcfffe0000003fc00000000ff0000e01e03c000fc078030383fe1fe18730cf8fffe1c7fff1f39919bfffffff024fffffc483
  | 2, 7 => 0x1fb9f78cf300336c00000edc066e640000000cdb000003b70fffe07fffc3fff81ffff0fffc0000000000e0fe07f03c0000e03e07f0fc380381fc0f0f00ffff81ffc00fffe07ffc03fffe03e078000383f81e0000f0ff80001e03c0e0f00780303c3f
  | 2, 8 => 0x1fb9f0000000336c00000edc066ffe003ff00fff8003ffb7ce03e000f03f83f8003f0ff0f000001ffffffffff800000003e00007f0003fc001fff00ff0c66e659ab2aff32499255448d0001ffffffc0007ffffff000c00001e03c000000780000003
  | 2, 9 => 0xffc1e78cf33ffc71e38ccfffc78000000001c000000000380fffff800003ffffffffff0003ff00065400ff000192403fc1e6466e6acabfcc939b6aa123800001e03c000fdb7edba803fffffffffffc73c71e38cc0efc78079e33cc00000000000000
  | 2, 10 => 0x1fb9f7eefb873f7dfbeeeeffc1901bfffff1f004fffffc083e64669f73dffcc927cf77123466e659ab2a00cdb660283b721980066a0000336d9b6aaed087f07e000001f01f8000003c019b8066a000033019b600edcb80f8000000e0ffb66daabc3c
  | 2, 11 => 0x1fb9f7eefb80000000000000000ffe0000000fff80000003cf9bf97fafeb83fedff6fafdfc66e659ab2a00cdb000000000e1fe1ffffff8c38e1c733f10c66e659ab2a0000066d803b42e6400000003fc00000000120381183fffffe3020fffffc403
  | 2, 12 => 0xfe3fe7fcff00000000000000399ffe00000fffff8000004bc01c01f83f0c0fc0fe07c301fc78079e30001cf1c78e3303bf198000000000336c00000ed0000001f83c000f0078030003f19b99660c800336c00000edc380f8000000e0fe07f0003c3c
  | 2, 13 => 0xffc007f0003fc00000000ff0066e659a80000cdb000003b70fffff800003fc3fe00000ff007f07e03c0fe0fe07f03c3c3ff987919a36b80cec6765a1d3478078000001cf1c78e0003bc1e01e78cf338c38e1c733f100660019a80000000000003b40
  | 2, 14 => 0xf8478e19c678f0e3871991cc800001f8000000007e0003803e03e07f0fc383fedfc0f0f0fc7f07e03fff1f01f80fffc3c0ffc007ff00003ffe000ff00f380f81fc000e00007f0003c03ffc007ffffffc001fffffff0f80f81fc000e0fe0000003c3c
  | 2, 15 => 0xe64007ff003fc001fff00120fff001ffc00ff0007ffc03fc31e01e78cf3073061e38880ecf87f861cc331cf1c78e333c4019b990000000336d980a0edc380001fc000fffffffffffc03ffc1e7fff33fc001fff00ff0c000019800000cdb66daab802
  | 3, 0 => 0x1e01e78cf3073f7de38cc0eff80f81fc3f01f01f80fc3c3c018398668ca00336d9b6aaecc87f07e03c0fffffffffffffffe6466995357fcc93fffff123c00fffffc0000ffffffc0003f1fc1ffffffc00001fffff0f0fff07800000ff000000003fc0
  | 3, 1 => 0xffffffe65fff2affcdb7ffeabff300000000003ffffffc0f000039919a67cdfff32499fd7c48d00380660c80033019b6a0e0cbffffe00000fffff80000000019b99608c200336c00000edc078079e30001cf1c0000003bc
  | 3, 2 => 0x6600000000198000e00b80f8180300e0fe0600203c3e00000780f0003c01e00c000ffff000003ffff0000003fffc0e64669953540336d9b6aaedc87f07ffc3f01f01fff03c03c3fff99000003ff36c00000ffc3e6fe59ab2ae0ffb66daabf7e
  | 3, 3 => 0x7fffffffffe00000fff078001e33c01c00078e000383fffffffffff80001fc000f00fff1fe67cdfff33f99fd7c7cd1fb9f7eefb80336d9b6aaedcbff001ffc00ff0007f0003fc3ffc0066a003fc00000000ff0380f81fc3f000000780000003
  | 3, 4 => 0xe6466fffffffcc9264955123c7ee65fbb2a1ccdb7efaabbf319b991953540336c64955edc47f07e67cdf1f01f99fd7c3c1000007ffffc03c01fffff00ff80f81fc3f0ffffffffffc000e03e0660c8383f8000000f0f078078000001cf1c7803003bc
  | 3, 5 => 0xffffff8c003fffffe3800fffc7ee7d9ab2a1cfdf66daabbfe1980066a000000019b600ed0878079e33cc1ff1ff8ff3c3bfe07ff811fff8fffe041ff10f066000000000000066d803b40fffff800fffffffe000fffff066e658230800cdb66daabb72
  | 3, 6 => 0x600618431070c10608440237ffffe03c0ffffff80fc3fffcfffffffffffffffe00000fff00000000000fffff800003ffc000007ff00000001fff00000c660019a80000cdb66d803b4219b9966aca80336d83088edc8660019a80000cc066da83b42
  | 3, 7 => 0xfffffe6acabfffff9b6aafff87fe7f9bf2f00cdb66daabbf2fffff800003fffffffffffffc78079fffcc1cf1c7fff303bffe3fe7f0fc3f3ff1fc0f0feffffffffc3f0fffffff03c3fff00000000003ffffffffff000ff91fbe77ddfff3cf9e7747bf
  | 3, 8 => 0xe03e07f5fd783f81fc9f5f0fc660019a8000000066d803b42e67e6ff5fd7fff93fc9f5f2ff99180654d0ff32019254048dfffff800003fffffffffffff3ffffe00000fffff800003ffce1fe18000038c38e1c733f10066e659ab2affffffffffc000
  | 3, 9 => 0xe03e07f0fc383f81980a0f0fb80f81fffffe0fe07f03c3c3fffffffffffc0000000000000c660640280a0001b00d8283401e3fff8cffc03ffe000ff00f078001e3000ff0007ffc00383e03e07fffc383f81ffff0f0fc7f07e03c0fffffffffffffff
  | 3, 10 => 0x380660c800000000000000380ffffc3ffe0fffff03ffc3f003e0000fc003f80000f000f3ff079ffc00fff1c7ffc03fff18398668ca0033619b0a8eccbffe65fff2aff0007ffc03fc3fe3fe7fcff3f3ff1ff8fcfefc66e659a80000cdb66daabb72
  | 3, 11 => 0x1fc1f80f03c7c07e03f0f0f0000001fffffffffffffffffffffc007ff03ffc001fff0fff0f80f81fc3f0fffe07fffc3c3fffc007ffffffc001fff00ff0c00001e33cc0000078e330003f9be07fafc383f81ff6f0fdfc66e65fff2a00cdb7ffeabb73
  | 3, 12 => 0xfffff805017ffffe00905fff07f00003c001f00000fc003c000000000003ffffffffff1234780780300c1c01c00e030380198007ff00000001fff00ed0c7f07e03c0fff0ff87fcfffc0e03e07f0fc383f81fc0f0f0f3fffffffc00ffffffffc03fff
  | 3, 13 => 0xe03e07f0fc38ff8ffc7f3f0ffe6fe400000fffff800003f7c00000000003fffffffffff0ff80f81fc3f0e0fe07f03c000019bffe6affc0336d9b6aaedcbffffffc3f0000000000000001e01e000f3073c70000cc0ef3ffffffffff1c00078e000383
  | 3, 14 => 0xe6466995357ffffe649ff12f7fffffe33ccffffff8e333fffe03e07f0fc3ffffffc0f0f0ff80001fc000000000000000001e01e000003ffffffffff0ef0660619ab0800cdb66daabb72ffc007ff003fc001e3800ff0c000000000000fff8003fc03c
  | 3, 15 => 0xe03e07f0fc3fffffffffffffc0000000000e0fe07f03c3c3f064068050147c012009050200660659a80a0001b66d82bb42e03e0780f0383f81fc0f0f0fc00001e03c01cf1c78e3303bfe03e07f0fc003301980a0e0c800001fc3f0000007f03c0003
  | 4, 0 => 0xe03e019034383f8064050f0f4660019a800ff0007ffc03fc31980066a000000019b60000007f07fe3fcf1cf1c78e3303bfffc007ff003ff36dfffaaff0f9919be57d5fff24f927544bf19b9966aca8000019b60000039919a610c4ff32498211048d
  | 4, 1 => 0x19b9966acabfffffffffffffc000000000000cdb66daabb72fffff800003fff8000000fff380f80003f0e0fe00003c3c3cfe47ef9df77fcc9264955123787f861c030e30e38700c3c40003807e0f8383f81fc0f0e0fc660019a80000cdb66daabb72
  | 4, 2 => 0xffc007fff33fc001fffccff0c7fffe03c3f1f0ff80fcfc3c0e04608110478c08204111100380180640d0ff32499255440d003fffffffc03ffe000ff00fffe001ff800fc0007ff803fc3fffff995357ffffe64955fff47f07e03c0f1f01f8000003c0
  | 4, 3 => 0x19bffe6aca803fff9b6aaedf87e079fbbcc1cf1c7efb33bfffffff800003fffff9b6aafff3ff1fe07c1fff03f81fc7c7c0f9bf97fafe80000000000000387f861cc33e00e00700c3c00ffc007ff00380001fc000f00c660019ab2a0000066daabb42
  | 4, 4 => 0xe67ff995ffffcc926495512f466e659ab2000cdb66da83b72e6466995357fc0006490012079900065400ff3249925544811fb9f7eefb80336d9b6aaedc800000654d500000192554001000007ffffc0000000000000380f81fc320e0fe07f0283c3f
  | 4, 5 => 0x1c0180300c0c00e00703010000001e03c000f0078030003fffc007fa003fc001ff600ff0c78079e33cc1cf1c7ffffc3bfffc00000003fc0019b600ff03ff07fffc0fff01ffffc3ffc30000078cf3003c01e38cc00ffffffffc3f0fffff800003ffc
  | 4, 6 => 0xffffffffffc0000000000fff3ff001fffffff0007ffc03fc31fc1f80f03c7c012009050f03ff079fffcc000000000000001fc1f8000007c07e03f0f0f0019ffe017ff1ffff8027fc0bc1fc1f80c0307c07e0380c0f0000ffe003f000fff8003c003c
  | 4, 7 => 0x1fc1f80f03c7c07e03f0f0f03ffffffffffff32499255448de646699535400000000000003fffff9ab2afffff800003ffcfffffe6a003fffff9b600fff878079fbbee1cf1c7efbb83bf000007fffffffffffffff000f81f83fc7f1e3fe0ff07c7c3f
  | 4, 8 => 0x19b9900a0280336c0360aedc3ffffffffff1cf1c0000003bc19b9966ac200336d9b688edcbffffffffff0000066d803b421980066a0000000000000000000001fc3f000f007f03c003f19b9966aca803fff9b6ffedfbffffe03c0ffffff800003ffc
  | 4, 9 => 0xe6466995357fcc9264955123400001fffff000007ffffc0030000000000000001fffff000380f87fc3f3e0fe3ff03cfc3f00000000003fcc92649551237fff8000000fffff800003ffc1e01e78ff3c73c71e3fcf0effffffffffff00f0078030003f
  | 4, 10 => 0x3ff800ffc03ffe000ff00f3fffff98320fffffe60283ffe000000730cc000001c73300000000000000000007ffffc003ffffff80f03fffffe00c0fffc78079fffff1cf1c78e3303bffffff811047ffffe04111fff39919a05415ff024812454480
  | 4, 11 => 0xfffffe08c23fffff83088fffbffffe000001cf1c0000003bce03e07fafeb83f81ff6faf0fc00001febfa000007fdbe8003fffff800003ffffe00000f0f3ff001fc000ff0007ffc03fc3ffc1e7fff33fc001fff00ff0c66e658200000cdb60c003b72
  | 4, 12 => 0x3807e0f8003c01e00c000fc66e659bf2f00cdb66febfb72ffffffffffc00001fffff000fffff800000ffffc000003ffce1fe18730038c38e1c700f10066e640000000cdb66daa80001fc1f80f03fffffffffff0f03ffe7c00000fffdf000003ffc
  | 4, 13 => 0xe6466995357ffffffffff12340000000000ff324992554000ffffffffffc0000000000edc87f07fe33cc1ff1ff8e3303fffffff800003ffffe000000ef3ffffe03c0ffffff800003ffc1e01e7fcff073c71ff8fc0efc7fe7f9bf2f00cdb66daabb72
  | 4, 14 => 0x1fb9f7eefb800000000000003ffe01fff20ffcc07ffe83ff31e41ef8df347fc73e39cd0efc66e659ab2a00cdb66daa8332ffc007ff00070001fbe00ef0c0000000000e30e3871ccfc4000000780f0003f01f80e000fc660019a8000000066d803b42
  | 4, 15 => 0xe03e07f0fc383f81fc000f0ffff001fff2aff0007ffeabfc3ffc66fff357fcc93fff55ff3f80e01fc3e0e0fc07f0383c3f1f8007ee000000019b600ed0800001fffff000007ffffc003fffffff0003ffffffc000ffff99f9e654f7ff3e79925dc48d
  | 5, 0 => 0xffc007ff003fc0019b600ff08000000000000000000003ffffffff800003ffffe00000ff03ff001ffcd5ff0007ffd57fc31e01e78cf3073fffe38ff0efc66e7d9abee00fdf66dbbbb7effc60fff047fc083fff11ff0c7ee7c00000fffff800003bfc
  | 5, 1 => 0x1fc1f80f03c7c00003f000f0000fe4003fa00ffb0003e803c003ff800ca803ffe000aa00f000001fffff000007ffc0000319b9966aca80336dfffffedcc78079e33ff1cf1c78e3fc3bfffc007fff03ffc01fffc0fffc7ee7dfbbee00cdb66daabbff
  | 5, 2 => 0xe1fe18730cf8c38e00000f10380001fc3c000f0078030003fe6466800003fcc926495512300000003c0f0000000fc3c000ffc007fffc3fc001ffff0ff0c66e659abff00cdb66dbffb72e0460811047fcc926495512347f07e03c001f01f80fc003c0
  | 5, 3 => 0xfe3fe7fcff073c71e38cc0eff80f81fc3f000000000003c3fffc007ee003fc001fbe00ff0fff00000000fffff800003fc0e1fe18730cf8c0001c700f10387f8618822e30e386188bc40000007fffc000001ffff0000c00001fc3f0000007ffffc003
  | 5, 4 => 0xe1fe18730cf8c08204111f103ffffe0000000000000003ffc1980066a003ffffffffffed0800000000000000066d800000e6466995357fcc92649551237fffffffffffffff800000000e03e07f0fc383f81fc0f0f00f80001fc000e0fe07f03c3c03
  | 5, 5 => 0x1ff9fe6fcbc7f37f9bfafefc878fffe33ff1cffff8e3fc3bf0001e000f3003c70000cc00f380f81e03c000f0078030003fffc1ffff03ffc001fff00ff0ffffffe33ccfffff800003ffcfffff800003ffffffff00fff000ffe003ff00fff8003fc03c
  | 5, 6 => 0xe03e07f0fc383ffffc0fff0fc7f079e3fcc1ff1c78ff303fffffff80000383f8000000f0f380f81fc3ffe0fe07f03ffc3f003ff800ffffffffffffffffc7e07de3bce1cf1f78fb383fffffffe6aca80000000000000066e619ab2800cd866daa3b72
  | 5, 7 => 0xffc66fff357fc001fff00ff0c66e659ab2a00cdb66daabb7019b9966aca803fff9b6ffedc866e659ab2a00cdb66d803b72e03e07f0fc38ff8ffc7f3f1ffffffe00000fffff8003ffffc1f8007ee003fc001fff00ef0c66e7f9ab2f00cdfe6dabfb72
  | 5, 8 => 0x19b990000000336d9b6aaedc87e079fbbcc0000066d803b42ffc007ff003fc001fffffff0fff001ff000ff0007fe003fc3e03e07e0f8383f81f80e0f0ff80f81fc3c0e0fe07f0303c3f000007ffffc0000000000000c18019e13c41cf047823100bf
  | 5, 9 => 0xffffffffffc00000000000f03ffffe000001cfdf000003bfce03e07fffff83f81fc0f0f0fc7807800000fffff8000003bcf9b997facab8336dff6aafdcc7f07e03c0f000000000003c000000780f0003c000000000f380f81e03c0e0fe0000003c3c
  | 5, 10 => 0x1fc1f80f03c7c07ffffff0f0ffff81ffff000000000000000ffffffffffc03ffe000ff00f066e659a32800cdb66c2a3b72ffff9000003fffec00000fff3ff00000000ff0007ffc03fc3ffc0000f003fc00003f00ff000000000000ff0007ffc03fc3
  | 5, 11 => 0xffc007ff003fc001fff000e0c66e659ab2a00cc066da83b721fc1e00f0307c07003f0c0f03ffffffffff00000000003fc319b9966aca800000000000000000019ab2a0000066daa80021e39e7ecfb073f71fb8eceefc66e65fffff00cdb66daabb72
  | 5, 12 => 0x1fc1f80f03c700700380c0e0386f841c832e00e30718cbc40003e0000fc003ffe000ff00f3ffffe00000fffffff03c3ffc1fc1f80f03c0000000000000066e019ab2000cdb66daabb72e6466995ffffcc92649ff123400f8600033000e38000cc000
  | 5, 13 => 0x1e01e78cf3073fffe38ff0efc78079e33cc1cf1c7efb303bf19bf966afe803fed9b6faedf87f07fe3fcf1cf1c78e3303ff000007eefb800001fbeee000ffffffffc00ff0007ffc03fc3fffff8000cfffffe00033fff066e65febfa00cdb7fdbebb73
  | 5, 14 => 0xe6466995357fcc9264955ffff99018654c4ff30419251048d1e01e79df7473c71e79dd0efc66e640000000cdb60c223b7000000000ffc00000000ff000066e659ab2a00cdb7fffffb72e03e07f0fc383f81ffffff0ffffffe0000ffffff80003fffc
  | 5, 15 => 0x19b9966aca8030619b688edc878079e33cc1ff1ff8ff3c3ff003ff800ffc00000000000003f8ff9ff3fcffffffffffffbffffe07fffc3fc001fff00ff0f9919a654d50000000000048dfe3fe7fcff00000000000000066e65fbbee00cdb7efbbbb73
  | 6, 0 => 0x3e18000cc03ffe000ff00f3feffc00000fcfff000003ffcffffffff00000000000000003ff00182000ff00060c003fc21e01878cc2073061e38880ecfff001ffc00ffffffffffffffffc007ff003fc001fffffff0c0000000000ffffffffffc03c
  | 6, 1 => 0x7fff3000001fffcc000c66e65fffff00cdb66daabb73ffc007ff0cffc001fff33ff0c7e07c0380e1c01f00f8383c00001e780f3003c71e00cc00fc0007e0000f0001f80003c000e03e07f0fc003f01f80e0e0fc66e659ab2a00cdb66daab832
  | 6, 2 => 0xffc1e7fff3000000000000003fffffffc00fffff800003ffce6466995357fcc92649550003ffffe00000fffff8003ffffc19b990000000336d9b600edc000000000001f01f80fc3c00000000000003ffffffc0f0000066e6400000fffff800003b70
  | 6, 3 => 0xffc1e000003ffffe00000fff380f81fc3f0e0fffff03ffc3f19bf9e6acec033ef9b6bbedcb80f81fc3f0e0fe0780303c3fe006019034380c80640501037ffffe00000fff1c000003ffc1f81e7eef3073c71e38cc0effff0019a800ff0007ffc03fc2
  | 6, 4 => 0xffc007ff00070001e38000e0c00000000001f01f80fc3c3c0ffc187ffc23ff061fff88ffcc78078610c41cf1c1821103bd1fc1f80f03c7f37f9bfaf0f0380f81fc3f0e0fe07fdbc3c3f003ff800ffc03ffe0000000f078079fffff1cf1c78e3303bf
  | 6, 5 => 0xe03e07f0fc383f81ffffff0fffffffffc00ffffffffffffff1980066a0000336d9b6aa0003ff001ffc00ff0007ffc03fc01980066a000030619b688ed0866e659ab2a00cdb66daabb42ffffffffffc0336d9b6aa000000ffe0000000fff8003fc03c
  | 6, 6 => 0xe1fe18730cc0000000000f103ff001e3000ff0007ffc03fc31e01e78cf33fffffffffffffc00000000001cf1c78e3303bf19b9966a000000019b600ed0b9919a654d5ffffffffffffff19b9966aca80336d9b6aaffff9919a640d0ff32499014048d
  | 6, 7 => 0x3ff800ffc000000000000f000e7c003ee00fdf0003b803ce00007f0f0383f81fc0f0f0fc00000000000000066d800000e647f99537ffccfe6495f123400ffe003cc00fff80033003c00380660c8383f81fc0f0e0c87f07e1fc3f1f01f87fcfc3c0
  | 6, 8 => 0x19b8066ac80000019b600ed0bffffe00000e0ffb000003f7c19b99660c800336d9b6aaedcbffffffffffffcdb7ffeabff3fe01e7fcf33f3c71ff8ccfeff87f861cc33e30e3871ccfc40f98007fa003fc001fff00fd0fff001ffc00e00007fd803f43
  | 6, 9 => 0x6680035400c9200055003000ffe657ff00fff9927fc03de03e07f0fc383f81fc0f000ffff001ffc00ff0007ffc03c03003ff800fffffffffffff00f0000000000000fff8003fc000e1fe00730c38c3801c730f103fffffe33cc00000000000000
  | 6, 10 => 0xffc1ffff03ffc001fff00ff0ffffffffffffffffff03c3fff00000000003fffffffffffff07f07e0280a1f01f80d8283c0e03e07fcff383f81ff8fcf0fc7807fe33cf1cf1ff8e33c3bffffff800003fffffe38ccfff3ffffe0000000cdb000003b70
  | 6, 11 => 0xe6466995003fcc92649001237ff00000000ff00078e003fc0e03e0660c8383f81fc0f0f0f866fff9abff00cdb66daabb7effffffffffc7c07e03f0f0f0380f801c030e30e3871ccfc00e03e07f0fc383c01fc0c0f0fc00e640032a00cdb0002a8030
  | 6, 12 => 0x19b9966acab83fedff6faedcbff01bffc05ff004fffc17fc3e03e07f3fcf83f81fc7f3f0fc78079e33cc1cf1c7ffffc3bf00000000003fffffffffffffc0000000000ffffffffffc00019b9967bcec0336d9f7bbedcb9919a654d5ff32480000048c
  | 6, 13 => 0xfff997ffca800000000000003ffffffffccfffffffff33ffffe3fe7fcff383f81fc0f0f0fc7ee7dfbbeefffffffffffbffffffffffffc73c71e38cc0003ffff9ffffcffffc7ffff3fff19b9966aca873f7dfbeeeedc866e659ab2a00c1860c220332
  | 6, 14 => 0xffffffffffffffff9b6aafff866e659ab2a00000000003b72ffffffffffc73f7dfbeeeeffc78079e33ccffffff8e3303bfffffff8cf3073c71e38cc0effe0fe1fe3f8e0ff87fc3e3f3f00000780f0383f81fc0f000ffff001ffc00fff1c7fff33fc3
  | 6, 15 => 0x1b810620880030c18622e103fff81ffff0fffffffffffffffff9f7fffbbfff7dfffeefffffffffe33cc00000000000000ffc007ff000000019b600ed0bff001ffc00ff0007ffc000001e01e78cf33ffffffffff0003ffffffff2affffffffeabfff
  | 7, 0 => 0x19b9966acabfffff9b6aaedcbffffffffffff0007ffc00000ffffffffffffffffffffff0ffffffffffffffffffffffffc3ffbff7feffbf3ffdffefeffffffffffffffe0ffb7fdbebf7ffffffe6aca800000000000003ff079fffccffffffffffffff
  | 7, 1 => 0x38c38e1c7330003ff001ffc00ffffffffffc00019b9966acabff36dfffaaedcbfffffff3fcfffffffe3f3fffffffffffffc00000000000003fffffe33ccffffffffffffff1e01e78cf33f3ff1ff8fc0efffffff9ab2afffffffffffffe
  | 7, 2 => 0xffffffffffffffffe38ccfffc6006182308ffffffffffc332ffffffffffff3ff1ff8fcfefff8f81ff3f0fcfe07fe3c3fbffff997ffcabffffffffffffcfe6fe5febfaffffffffffff7fe1fe18730cc00000000000000660019a800ff0007ffc03b42
  | 7, 3 => 0xfffffffffc3fffffffff0fffffff81ffff000000000000000fffffffffffffc71fffccffffff079fffcc1cf1c78e3303bff9bf97fafe800000000000003ffffffebfafffffffdbebfff1e00078c003ffffffffff0e0ffffffffffffffffffffffb72
  | 7, 4 => 0xffffffeefbbffffffbeeeffffe6fe5febfae0fe07f03c3c3fffc007ff003fff81ffff0ff0fff001ffc00ffffffffc03fc3fffe07fffc383f81fc0f0f0ffffffffffff00c1860c220332f9bf97fafe80336d9b6aaedcb870001cc00e3000071c03c40
  | 7, 5 => 0x1e01e78cf3000000000000eff80f81fc3f0fcffc7fe3f3c3ffff997ffca80336d9b6aaedcbfffffffffffffe07fffc3ffffffffffffff83f81fc0f0000066e659ab2a00cc0660283832ffffffffffffffffffffffff3ff001ffc0000000000003fc3
  | 7, 6 => 0xfffffffffffffffffff00ffffffffffc3f0ffffffffffffff1fb9f7eefb873c71e38cc0efffffe5ffffaffffb7fffebffffffffff0fc383f81fc0f0f0ffffffffc3f000000000000000ffffffffffc03301980a0e0c878079e33ccfff1c7fff303bf
  | 7, 7 => 0xfffffe6aca80336d9b6aaedcbffffffffffffffffffffc3bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4a0aa780f0123c01e00c036fe5595757ebfffffffffffd2406abaa2a0501a3f00a8000f6fd782f9e33cc5cf1c78e330fbfdf6fffdffffffffffffff7fffaafa8a8140e8fe02a0003dbf7b9002a0001b5524a9200ff5fffffffffff92ab6d5b7fe028
  | 0, 1 => 0xeabea7f0fc202a81540f080a3ffffea8140fffffaa4803fff7b9007ea001b5525fb600ff5fff400a8000ff5492a4803fd74a0aa28050123c00a000036fce6e659ab2a25cdb66daabb72ea9007f0003a1501fc000f65dee6a8a81406df492a4803fff
  | 0, 2 => 0xffd007ff003fd525fff00ff5d682e8a01404cf18284000fbf39b992204009736c89200edcbee400a8000ed5492a4803fd75a0ba28050133c60a10003efca2e219832020cc06602839325e0be28050173c70a10003efce64008800025449224803b52
  | 0, 3 => 0x39b882204009732489200edcbffffea8140fffffaa4803fff7b9006ea001b5525bb600ff5faafa8a8140e8fe02a0003dbfeabea7f0fc3a3f81fc0f0f6fd782f8a01405cf1c284000fbf39b9966aca89736d9b6aaedcbffffffffff92ab6d5b7fe028
  | 0, 4 => 0x7bbbb2a0501b7f6ca9200fffdee401e80006d5497a4803fd75e0be78cf3173c71e38cc3efdeeeeca81406dfdb2a4803fffeabea2a050202a800000080a3ff401ffc00ff5497ffc03fd739b992204009736c89200edc9782a8a01405cf08284000fbf
  | 0, 5 => 0x5e0be78cf3173c71e38cc3effaafa9fc3f0e8fe07f03c3dbf95655800003ffffea92004903aa6a8a8140e8f402a0003dbf399982204009716489200edcbaa400a8000e85402a0003d977b9007ea001b5525fb600ff5fffffffffff92ab6d5b7fe028
  | 0, 6 => 0xfbbfb2a0503b7feca9200fffdfe401fb8007d5497ef803fd7fb9002a0003b5524a9200ff5dfe400a80007d5492a4803fd718098608c2013061830882ccbff400a8000ff5492a4803fd739b9966aca89736d9b6aaedcbff401ffc00ff5497ffc03fd7
  | 0, 7 => 0x39b9966aca89736d9b6aaedcbffffea8140fffffaa4803fff7bbbb6eada9b7f6dbb6aaffffaa6a8a8140e8f402a0003dbf5e00078c00171421e38003e5ce66608810025c59224803b72eabea7f0fc3a3f81fc0f0f6fce64019a8002544966d803b52
  | 0, 8 => 0xc6466ddfbff68c9376dff1235682e9e23c84cf1878c320fbf6a9aa2a05000000000000b6ffffffea8140fffffaa4803fffeabea7f0fc3a3f81fc0f0f6ffff401ffc00ff5497ffc03fd7ffffffffffe4aadb56dff80a0e6e65dffbf25cdb77ffffb72
  | 0, 9 => 0x112110000009736c892004903ffffea8140faff6aa0003dbf0000055fafc0000156dff000178907e30335c5aaf8e0ccf9700000000001b5524a92007f5e87d075febfa30e3d7bfff040fffffffffffffffffffffffffffffffffffb7efff7ffffb7a
  | 0, 10 => 0x39b9966a4009736d9b600edca5595757ebfffffffffffd2401541580f03c5c07e03f0f0903ee401fe800ed5497fd803fd7ffdbe2a0503ffd74a9200ffffff401ba800ff5496ed803fd7eabea6e0d83a3f81b80a0f6fef7f77dffbffffffffffffb72
  | 0, 11 => 0xffdbe2a0503ffd74a9200ffffaa6a9fc140e8f407f0003dbf6abaa7e0f81a3f01f80e0f6ffaafa9fc3f0e8fe07f03c3dbfffffffffffffffffffffffffca2e219832025cc9664a83b72c646699535768c92649551237aafa9fc140e8fe07f0003dbf
  | 0, 12 => 0xbdfddf7fefedfbffdffffedc9782f9a23485cf1c68c220fbf002ffd5fffc02adb56dff00a0e64019a8002544966d803b52fff55fffaffffffffffffff5e5500000000ff5492a4801240ffd006e0003fd525b9200ff5dfeefca81407dfdf2a4803fff
  | 0, 13 => 0x1541580f03c5c07e03f0f0903fffa8a8140fffe92a4803fff5e0aa78cf0173c21e38c03efce6e659ab2a25cdb66daabb72ffd007f0003fd525fd200ff5fff6f9eb3ccfff5d7aeb33fff95655d5fafedfbffdffff4903ffd57ffebf92ab6d5b7fe000
  | 0, 14 => 0xfb9006ea003b5525bb600ff5ffffffffffffaff6ffb7ffdbf15415d5fafc5c07f57fff0900e6c459aa2a25cdb66daabb5280240550ac3a3f81fc0f04003aafa9fc3f0c8fa07d03c2dbf5e0be78c50173c71e38003efd782f8a014058f14280000dbf
  | 0, 15 => 0x5e0be78cf3163c51e28cc36fd7d2fea01405ff1fa84800fff7bbbb7eafa9b7f6dfb6eaffffaae21fc320e8dc07f0283db739b9966aca89736d9b6aaedcbaa6a9fc3c0e8f407f0303dbf39b99660c809736d992a0edcbff400a800092000000002000
  | 1, 0 => 0xffffffffffffffffffffffffe82d0008000a00e0020003000ffd007ff0024800156d008003ee401fe800ed5497fd803fd75e0aa780f0173c21e10c03efce6e659832025cdb664a83b72156ea00ffc05eaa403ff009a287d061cc33a30e3871ccf040
  | 1, 1 => 0xffffffffffe4aadb56dff80a3aafa8a8140edfe92a4803ffffffffaa05024aada0000080a3ff401ffc00ff5497ffc03fd75e0be78cf3173c71e38cc3efe552a957d40ff5497ffc01268b5f5587f0fedc3fe1ff3fc903fffffffffffaff6ffb7ffdbf
  | 1, 2 => 0xc66ff995fff6aeda649ff12b4e64018a0002544962c803b52002ff800ffc02ada000ff00a1782f9a23485cf1c68c220fbfffffffffffffffffffffffffd782f9e33cc58f1478a330dbf5e0be28050173c70a10003efc00bfe003ff00ab68003fc028
  | 1, 3 => 0x5e0be78cf3173c71e38cc3efffffffffffffaff6ffb7ffdbf4a0aa78050123c01e000036fd782f8a01405cf1c284000fbf7f9be2a0501f7d74a9200fffd782f9e33cc5cf1c78e330fbf95655d5faffffffffffff49001101357ebf12004d5b7fc000
  | 1, 4 => 0x156ff80fffc5eafe03fff09a1782f9e31405cf1c78e000fbfc6699195cab6a648649aa1297ff401eb000ff5497ae803fd75f4bffdfffd7fc7ff7fff3fffeefeca8140edffb2a4803fff5a0ba788f2133c61e30c83efdaaea9b836068fc06e0283dbf
  | 1, 5 => 0x39998628c20971658b288edc9782f9a21405cf1c68c000fbffff55aa0003ffffea9200ff5fff401fc000ff5497f4803fd75e0be680d0173c71a10803efd282a9e03c048f00780300dbfffd007ff003fd525fff00ff5d782f9e33cc5cf1c78e330fbf
  | 1, 6 => 0x39b99628c209736d8b288edc97cafdb2b6a7dfdf6edaa9fffa1f41873afe8c38e1c7ffc100e6ffe8814025effa24803b7a5f4bfa8f53d7fc7ea3f0f3ffe5595757ebfffffffffffd2402cf8ce65c94cb313989a5e4ca0090000000e8fe02a0001000
  | 1, 7 => 0x5e0be28c53173c70a380c3efce66619ab0825c5966da23b7239b9966aca89736d9b6aac980e659b9a8d52566de6d957b5affffffffffedfbffdffffede8e6e648810000892000002020c66ffddffff6aedb76dff12b40090757ebf000a2d5b7fc000
  | 1, 8 => 0xfe9007fc003f1521ff800fe5faafa8a8140c8fa0280002dbffffea2a0503fffa4a9200ffffeefedfebfaedffb7fdbebfff5a0ba688d2133c61a30883effff6a8a8140fff492a4803fffffd007ff003fd525fff00ff5fff401fc000ff5497f4803fd7
  | 1, 9 => 0x95655d5fafe4aadb56dff000060001820000440860c000b1239b99220ca89736c892aaedcbff6f9fffccfff5d7fff33fff002ff853ffc02ada145ff00a3aafa9fc3f0e8fe07f03c3dbf39b99620c009736d89280edcbffffea814092ab6800002028
  | 1, 10 => 0xeabea7a0f03a3f81e80c0f6fce6e659810025cdb664803b72a1f418200028c38e08200c102f7f77dffbffffffffffffb721121144a8a89736d9b6aa4903aafa9e83c0e8fe07a0303dbf00241d5fafc0028b56dff0003fffffffffffffffffffff268
  | 1, 11 => 0xdf6fffdffff7befbf7dff3effaafa9fffffe8fe07fb7ffdbf39b9966aca89736d9b6aac983aafa9fc3f0c8fa07d03c2dbfdf6fffdffffffffffffff7ffc500514328c5cf1c78e330200a1f419772de8c38e5cf77c1037dbfff7fff92ab6d5b7fc028
  | 1, 12 => 0xeabea6e0503a3f81b8000f6fd782f9e33cc58f1478a330dbfc6400195003684006490012157d2ffe3fcf5ff1ff8ff3cfff39bffe6affc97bff9b6ffede8a2e208810020cc02200039327bbbb7eafa9b7f6dfb6eafffe11bfe057ff92ab68127fc028
  | 1, 13 => 0x1b5524a92007f5c5505603c0f1701f80fc3c240ffd007ac003fd525eba00ff5dfe401eb0007d5497ae803fd7002ff800ffdb7ffea92ff7fffee401fc000ed5497f4803fd780240550ac3a3f81fc0f04003eefa8a8140edfe92a4803fff
  | 1, 14 => 0xeabea7f0fc3a3f81fc0f0f6ffff401e8000ff5497a4803fd7fff55fffaffffffffffffff5e5500157c00ff5497ffc01240fff997ff403ff76dfff00ffdd782f9f7fff5cf1c7df7fcfbffebfe2a0503f3ff0a9000fefffffffffffffaff6ffb7ffdbf
  | 1, 15 => 0xdf6ffa805037befaa10003efdfe401ba8007d5496ed803fd7b5f55d7fafedc3ff5ffffc90000bfe003ff00ab68003fc0287bbbb7a0f01b7f6de92c0ffffffd57ffebfffffffffffffd71929964aca89736d9b6aa6dc9782f9e03c05cf1c784300fbf
  | 2, 0 => 0x7fbbf7acf31f7f7debaccfffc602608010004c18204000b32ea915ff003fa155bfc00ff65d7cafdf3bee7dfdf7efbb9fff3999866ac20971659b688edca82d001c030a00e00700c30000000055fafc0000156dff000000bfe03fff00ab680b7fc028
  | 2, 1 => 0x5e0aa78c50173c21e38003efd682e9e03c04cf18784300fbf3990077fafc95125dffffed4a5595757ebfb7efff7fffd24039b8866ac80973259b6a0edc8e64019800025449664803b526a9aa7e0f01a3d01f80c0f6ff1919a654d5da32499255448d
  | 2, 2 => 0xc646688010368c92200001237aafa9b8360e8fe06e0283dbf39bfff7fffc97bffdffffede9282a9a034048f00680200dbf7b9aa7eaf01b7d25fb6c0fffef7f77dffbffffffffffffb7239b992204009736c89200c9814c8cd32a6a25cdb66daa96cd
  | 2, 3 => 0xfffffaa0503ffffea9200fffce66219ab0025c4966da03b72ffffffffffedfbffdffffedeb7dbfff7fffdefbefdf7fcfbf39b9966aca802249124aa8081782f9e33cc58f1478a330dbffebfe7acf33f3ff1eb8ccfefd782f9e33cc5cf1c78e330fbf
  | 2, 4 => 0xdf6fffdffffffffffffff7ffd782f9e33cc14e1c70e330b3a5f2bf280501f7f7ca92007ffce66619a90025c5966d803b72ea9aa7f0f03a3d01fc0c0f6ffaafa8a8140e8fe02a0003dbf6a9aa2a05000000000000b6ffaafa9fc3f0e8fe07f03c3dbf
  | 2, 5 => 0x5a0aa788f0133c21e30c03efce6e648810025cdb224803b725e0be2d35cd73c70b55333efef7f77dffbfb7efff7ffffb72fbbfb7f0fc3b7fedfd2f0ffffffe65bab2affddb6edaabff739b88660c8097325992a0edc8e6e659ab2a25cdb66daabb72
  | 2, 6 => 0xfbbea2a0503b7fa4a9200fffd782f9e01405cf1c784000fbffffea7f0fc3fffa5fd2f0fffd782f9a23485cf1c68c220fbffffea2a0503fffa4a9200fffdaaea9e83c068fc07a0303dbfa1f418730ce8c38e1c733c1021111357ebf92024d5b7fc000
  | 2, 7 => 0x7fbbf7acf30d7b7dcbaccedeaf7f7688100b7effa24803b72fffea7fffc3fffa5ffff0fffe5595757ebffaff6ffb7fd000a0b40570ac2803815c0f0c003fffa9ffd40fffe97ffc03fffeabea7a0503a3f81e8000f6ffaa6a9e83c0e8f407a0303dbf
  | 2, 8 => 0x7fbbf2a0500d7b7c89200ede8e6ffe883ff25effa24bffb7aeabea2af53fa3f80aad0ff6fe5595600000fffffaa4801240ea9007f0003b5525fd200ff5ce6e659ab2a489924c92aa4a500015d5fafc0005b56dff0001282a9e03c048f00780300dbf
  | 2, 9 => 0xffdbe7acf33ffd75ebaccfffd78000a00005c508284000f97fffffffffffffffffffffc9a3ff400ed400ff5493b6c03fd7c6466cca9ab68c93324aa12356caedf2bea6dfdb7edba9ffffffffffffff7befbf7dffbefd782f9e33cc10a1450a330028
  | 2, 10 => 0x7fbbf7eefb9f7f7dfbeeefffc1101357ebf12004d5b7fc000c64669d73df68c9274d771234e6e659ab2a25cdb66daabb7239b1166a8a89736d9b6aaed4855056000001701f80480024039b8866a400973259b600edcbeefedbab6aedffb6edaabfff
  | 2, 11 => 0x7fbbf7eefb842a5952cee80a000bfe0014000ab6800000028fbbfb7fafebb7fedff6fafffce6e659ab2a25cdb66daab260a1f418730ce8c38e1c733c100e6e659ab2a25cdb66daabb72c6400080003684002000012160110357ebf82020d5b7fc000
  | 2, 12 => 0xffffffffffe4aadb56dff80a319bfe20140dabb68800004ad4b4abf83f0d2fc0fe07c337fd782f9e33cc5cf1c78e330fbf39b112200009736c89200ed49aa6a9f83c048f007c0302dbf39b99660c809736d992a0edcbaafa9fc140e8fe07f0003dbf
  | 2, 13 => 0xffd007f0003fd525fd200ff5ce6e659a90025cdb66d803b72b5f55820002dc3fe09200c9005505603c0f7a556aab43dd97d307319a36b34cec6765a1b35782f9e31405cf1c78e000fbf5e0be78cf30c69554aacc41a0e64019a8002544966d803b52
  | 2, 14 => 0x984d8e19c661b0e3871992cc9aa401f8000685407e0003d97fbbfb7f0fc3b7fedfd2f0fffc5505603ebf1701f80fffc240ffd007ff0024800156d008003aafa9fc140e8fe07f0003dbfffd007ffafffd525fffffff5faafa9fc140e8fe07f0003dbf
  | 2, 15 => 0xc64005df0036840176d001217ffd57ffebfffffffffffffd75e0be78cf3173c71e38cc3efcd24514b28c5cf1c78e33220039b99660c809736d992a0edcbffd57ffebfffffffffffffd7ffdbe7fff33ffd75fffccfffce6c459aa2a25cdb66daabb52
  | 3, 0 => 0x5f2bf78cf31f7f7debacc7fffaafa9fc3f085aa9554bc226839b9966aca89736d9b6aaedc800000000006d5492a4801fd7c646699535768c9264955123400bff57d4000ab6d5b4000280000055fafc0000156dff0003ffffea8140fffffaa4803fff
  | 3, 1 => 0x95655d5fafe4aadb56dff365fffe65fff2affddb7ffeabff795655d5faffffffffffff49031919a67cdfda32499b57c48d39b8866ac80973259b6a0edcbffffea8140fffffaa480326839b99628c209736d8b288edc9782f9e31405cf1c78e000fbf
  | 3, 2 => 0x289006600008110198000e44baafa9a8340e8fe06a0203dbfdf6fffdffff6bedbf6dff36ffff400a82bfff5492a4bfffd7c6466995356dd9b6cdb556d6855057542b01701fd54bc0240fff992a0403ff76ca9200ffdfeefedbab6aedffb6edaabfff
  | 3, 3 => 0x55fafdb5525fffff7f5d782a9e33c05cf0878e300fbffffffffffffebfdbfedfff6ff5d1de67cdfdf33f99fd7c6cd7fbbf7eefb8d7b7ddbeeeedebff401ffc00ff5497ffc03fd7ffd006ea003fd525bb600ff5faafa9fc3f0c8fa07d03c2dbf
  | 3, 4 => 0xc646699535768c92649551235fee65fbb2a7dddb7efaabff739b993356549736ccdb55edc85505647c9f1701f91fd7c2404a0aa7dfffd23c01f6dff36fffffffffffffffffffffff268eabea6e0d83a3f81b80a0f6fd782f9e03c05cf1c784300fbf
  | 3, 5 => 0xffffffac503fffffeba00fffdfeefdbab6a7dfdf6edaabfffbdd0077f002dd125dff00ed497d2ffe3fcf5ff1ff8ff3cfff806ff811ffe0aada041ff00a0e64019a8002544966d803b52fffffaa0fffffffea92fffffce6e659ab2a25cdb66daabb72
  | 3, 6 => 0x4602618431160c10608441237ffffeabd4ffffffaafc3ffffffffffffffffffffffffffffc00000000006d5492a4801fd70000055f0000000156d000000e6c459a80025cdb66d803b5239b9966aca89736d9b6aaedc8e6c019aa2025cc966da83b52
  | 3, 7 => 0xfffffeeadabfffffbb6aafffce6e659ab2a25cdb66daabb72fffffaa0503ffffea9200fffd782f9f7fcc5cf1c7df730fbffebfe7f0fc3f3ff1fd0f0feffffffffc3f0fffffff4bc3fff95655d5faffffffffffff4903793fbe77dddef3cf9e774fbf
  | 3, 8 => 0xeabea7f5fd7a3f81fc9f5f6fef7d57dfebfb7efff7ffffb52eefeeff5fd7ebf93fc9f5f6ff19188654d0da32019254048dfffffffffffffffffffffffffffffffffffffffffffffffffa1f418730ce8c38e1c733c102f7f77dffbffffffffffff260
  | 3, 9 => 0xeabea7f0fc3a3f81fc0f0f6ffaafa9fffffe8fe07fb7ffdbfffffffffffe4aadb56dff80a0440440280a0501b00d8282405e2fff8cffc42adb428ff00a37d001f7c00ff5497ffc01fd7eabea7fffc3a3f81fedf0f6fc5505603c0f7f55faafc3dfd7
  | 3, 10 => 0x28b88660c8002201100a08083aaffffc3ffe8ff6ff03ffdbf002ea000fc002a80000f000a3ff6f9ffd40fff5d7ffc03fff38b98668ca0933619b0a8eccbffe65fff2affddb7ffeabff7febfe7fcff3f3ff1ff8fcfefce6e659ab2a25cdb66daabb72
  | 3, 11 => 0x95655d5fafe5eaff57fff09000000157ebf6d5497ffffdfd7ffd007ff03ffd525fff0fff5ffffa9ffff0fffe97fffc3fffffd007ffafffd525fffffff5c000014328c0000050a330000fbbea7fafc3b7fa5ff6f0fffce6e65dff2a25cdb77feabb72
  | 3, 12 => 0xfffffaa5517ffffea9b05fffc5500003c001700900fc0024095655d5faffffffffffff5b14500500300c1401c00e0302003990077f00095125dff00ed485505603c0f3705f82fc3d240eabea7f0fc3a3f81fc0f0f6fffffffffd40ffffffffc03fff
  | 3, 13 => 0xebfebff3fcfaff8ffc7f3f7ffffffea8140fffffaa4803fff00000000001b5524a92007f5faafa9fc3f0e8fe07f03c302839bffe6affc97bff9b6ffedebffffffffff92ab6d5b7fe0285e0be280f3173c70a10cc3effffffffffffdefbefdf7fefbf
  | 3, 14 => 0xc646699535768c92649551237fffffeb3ccffffffaeb33ffffffffff0fc3ffffffd2f0ffffaa401fc00080000550002000df6fffdffffffffffffff7ffce6e659ab2a25cdb66daabb72ffd007ff003fd525fff00ff5c000000000000000000000000
  | 3, 15 => 0xeabea7f0fc3b7fa5fd2f0fffc0000000000685402a0001d970440480501448012009050000e64459a80a2545b66d82bb52eabea7f0fc3a3f81fc0f0f6fd282a9e03c04cf08784300fbfeabea7f0fc283b81dc0f0e4e800001542b0000005503c0000
  | 4, 0 => 0xeabea3b0743a3f80ec050f6fce64019a8006d5496ed803fd73990066a000951259b600c9017d2ffe3fcf5ef1ef8f73cfbffff117ff8abff76dfffaaff5f393bbe57d5daf24f92754dbf39b9966aca89736d9b6aac9831919a610c4da32498211048d
  | 4, 1 => 0x39b9966aca9b776dbb6aaffdc000000000025449224801b52fffffaa0503ffffea9200ffffaafa8a83f0e8fe02a03c3dbfde4fef9df776acd3669dd12b687d061c030a30e38708c3040eabea7f0fc3a3f81fc0f0f6fce64019a8002544966d803b52
  | 4, 2 => 0xffd007ffa33fd525fffccff5c5595603c3f170bf80fcfc24080440811046080820411100031919a654d5da32499255448d002ff800ffc02ada000ff00a3fe401ff800fd5497ff803fd7fffffbb5757ffffeedb55fffc5505603c0f1701f80fc3c240
  | 4, 3 => 0x39bffe6ada897bff9b6aaede9fe6f9fbbcc7df5d7efb33ffffffffeeadabfffffbb6aafffe5515607c1f9703f81fc7c240ffffffffffe4aadb56dff80a287d061cc33a20e28714cf000ffd007ff003e9501fed00f65ce64019aa2a2544966daabb52
  | 4, 4 => 0xc64ee99575768c926495512b4e6e659ab2025cdb66da83b72c646699535768c926495512371911265495da324992554485ffffffffffedfbffdffffede80000045495000001125540000000055fafc0000156dff0003aafa9fc360e8fe07f0283dbf
  | 4, 5 => 0x140180300c0c00e00703010328ba9f43f0c8fa07d03c0dbfffd007fa003fd525ff600ff5d782f9e33cc5cf1c78e330fbfffd006ea003fd525bb600ff5fff457ffc0fff55ffffc3ffd74a0aa78cf3123c01e28cc36ffffffffc3f0fffffff4bc3fff
  | 4, 6 => 0x6a9aa2a05000000000000b6ffff401ffc00ff5497ffc03fd70440480501448012009050003ff6f9fffcc92a1455b7320281541580f03c5c07e03f0f090011bfe017ff12ab68027fc0281541580c0305c07e03a0c090000bfe003f000ab68003c0028
  | 4, 7 => 0x14024012000903ffffffffffdabb6ddb7fe4adc646699535648892449550023fffffbab6afffffeedaabffffffffeea503fffffbb600fffd782f9f3bee5cf1c7cf3b8fbf95655d5faffffffffffff4903abfabfc7f1eafe0ff07c7dbf
  | 4, 8 => 0x39b9922a4289736c8b60aedcbffffffffffdefbefdf7fefbf39b9966ac209736d9b688edcbffffffffffb7efff7ffffb7a3990066a00000001124008001282a9f43f048f007d03c0dbf39b9966aca89736d9b6aaedcbffffea8140fffffaa4803fff
  | 4, 9 => 0x42022080101204002000012340000000000000000000000000000055fafc0000156dff0003aafaffc3f3e8fe2ff03cfdbf0000000000120400200001217ffffea8140fffffaa4803fff5e0be78ff3d73c71e3dcf3effffffffffffdafb6fdb7fedbf
  | 4, 10 => 0xaa000500000000000000a3fffffb8360fffffee4a83fff000000530cc00000145330000000000000000000000000000ffffffa0f03fffffe92c0fffd782f9f7fff5cf1c7df7fcfbffffffab1547ffffead311fffe111120541592024812454000
  | 4, 11 => 0xfffffea8d23fffffab288ffffffffea8140defbea84002fbfeabea7fafeba3f81fe4faf6fc0000156aba000005593e8000fffffaa0503ffffea9200ffffff401ffc00ff5497ffc03fd7ffffffffffffffffffffffffce6e658a10025cdb62c803b72
  | 4, 12 => 0x6abaa7e0f8123e01f00e0b6fce6e659bf2f25cdb66febfb72ffffffffffe4aadb56dff80a3ffff8a8140ffffd2a4803fffa1f418730028c38e1c700c100e6e659ab2a25cdb66daab26095655d5faffffffffffff4903ffefca8140fffdf2a4803fff
  | 4, 13 => 0xd7677ddfbffffffffffff5b361111245495da3249925540006a9aa2a05000000000000a4e97d2ffe33cc5ff1ff8eb30ffffffffaa0503ffffea9200ffffffffeabd4ffffffaafc3ffff5e0be7dcff173c71f78fc3efcf7e779bf2f37cdfe6febfb72
  | 4, 14 => 0xffffffffffe4aadb56dff80a3ffe21fff20ffdc97ffe83ff75e4bef8df357bc73e39cd3efce6e659ab2a25cdb66daabb72ffd007ff003fd525fff00ff5c0000000000210410208010404a2aa7c0f81a3f01f80e076fce6c459aa2a25cdb66daabb52
  | 4, 15 => 0xeabea7f0fc3a3f81fc0f0f6ffff401ffe2aff5497ffeabfd7ffd66fff357fddb7fff55ff7faaea9fc3e0e8fc07f0383dbf7f9007ee000d5125dbe00ed4a5595757ebf92ab6d5b7fc000fffffff0503ffffffd200ffff1999e654f7da3a69925dc48d
  | 5, 0 => 0xffd007ff003fd525fff00ff5c000000000000000000000d97fffffaa0503ffffea9200ffffff401ffc95ff5497ffd57fd75e0be78cf3173c71e38cc3efce6efd9abee25edf66dbbbb7affd40fff047fd5a7fff11ff5fffffea8140fffffaa4803fff
  | 5, 1 => 0x1541580f03c5c07e03f0f090000bec003fa00ab20003e8028002ff800da802ada000aa00a00000157ebf0000055b7fc00039b9966aca89736d9b6aaedc9782f9e33ff5cf1c78e3fcfbfffdaa7fff03ffd25fffc0fffdeeeedbab6a25cdb66daabfff
  | 5, 2 => 0xa1f418730ce8c38e1c733c103aa6a9fc3c0c8f007d0302dbfc646699535768c926495512340000003c0f0000000b43c000ffd007ffac3fd525ffff0ff5ce6e659abbf25cdb66dbffb7280440811047284822411112145505603c001701f80fc00240
  | 5, 3 => 0xfebfe7fcff373ef1f78fcbefdaa6a8a814000000000002dbfffd007ee003fd525fbe00ff5fffd56a8000fffffaa4803fd7a1f418730ce8c38e1c733c10287d0618822a30e386188b0400000055fac00000156df000000000157ebf0000055b7fc000
  | 5, 4 => 0xa0d4083104608082041118001aa6a8a814000000000002dbfbdf55f7faffffffffffffed4844001128002544966d801240d7677ddfbff6aedb76dff1237fffffffffffffffffffff268eabea7f0fc3a3f81fc0f0f6ffaad01fc2b0e8fe07f03c3d97
  | 5, 5 => 0x3df9de6fcbcdf37f9bfafedc978bffe33ff5cfbef8e3fcfbf000be000f3002850000cc00a3aafa9e83c0c8fa0780302dbfffd15fff03ffd57ffff0fff5ffffffeb3ccffffffaeb33fffffffffff503ffffffff00fffe55bff57fff92ab6d5b7fc028
  | 5, 6 => 0xeabea7f0fc3a3f81fc0f0f6fd7d2f9e3fcc5ff1d78ff30ffffffffaa0503ebfdaa8000f6ffaafa9fc3ffe8fe07f03ffdbf002ff800ffdb7ffea92ff7ffd7c2fde3bce5df1f78fb38fffffffffffffe4aadb56dff80a0e6e619ab2825cd966daa3b72
  | 5, 7 => 0xffd66fff357fddb7fff55ff7ce6e659ab2a25cdb66daabb7239bdde6aefc97bff9b6ffedc8e6e659ab2a25cdb66daabb72eabea7f0fc3a7f85fc2f0f7ffffffea8140fffffaa4803fffffd007ff003fd525fff00ff5ce6e779ab2f25cdfe6dabfb72
  | 5, 8 => 0x39b992204009736c89200edc9fe6f9fbbcc35e5d76fb33b7affd007ffafffd525fffffff5fff401ff000ff5497fe803fd7eabea7e0f83a3f81f80e0f6ffaafa9fc3c0e8fe07f0303dbf0000000000000000000000001382b9e13c458f04782310dbf
  | 5, 9 => 0xffffffffffe4aadb56dff80a3ffffea8140fffffaa4803fffeabea7f0fc3a3f81fc0f0f6ff7dbfea0140fffffaa4801ffffbb997facabb776dff6aaffdc0000000000000000000000004a0aa780f0123c01e00c036ffaafa9e83c0e8fe07a0303dbf
  | 5, 10 => 0x1541580f03c5c07e03f0f0903ffffffffff92ab6d5b7fe028ffffffffffe4aadb56dff80a0e6e659a32825cdb66caa3b72ffffb2a0503fffeca9200ffffff400a8000ff5492a4803fd7ffd002af003fd524abf00ff5c00000000006d5492a4801fd7
  | 5, 11 => 0xffd007ff003fd525fff00ff5ce6e659ab2a25cdb66daabb721541400f0305c07403f0c0901aa6a8a814000000000002dbfbdfddf7fefe4aadb56dff80800000112a2a000004492a80007ebbe7ecfb1f3f71fb8ecfefce6e65dffbf25cdb77ffffb72
  | 5, 12 => 0x1541580f03c5807a03d0f080286d041c832a10e30718cb040002ff800ffc02ada000ff00a3ffffffc3f0fffffff4bc3fff1541580f03c4805a02d0f0000e6e659ab2a25cdb66daabb72c6466995bff68c92649ff12340090600033000a28000cc000
  | 5, 13 => 0x5e2fff8cffd73efbe38ff3efd7c2f9f3bcc7df5d7efb31fff39bfb66afe897bed9b6faede9782f9e33cc5cf1c78e330fbf0000054eab80000152cee0003fffffffd40ffffffffc03ffffffffaa05cfffffea9233fffce6e65debba25cdb77dbebb72
  | 5, 14 => 0xc646699535768c9264955367f19098654c4da30419251048d5e0be79df7573c71e79dd3efce6e658a30825cdb62ca23b7200000000afc00000000ff0000e6e65dffbf25cdb77ffffb72eabea7fffffa3f81fedfff6ffffffea814ffffffaa483ffff
  | 5, 15 => 0x39b9966aca89736d9b6aaedc9782f9e33cc5df1d78eb30fff002ff800ffc02ada000ff00a3fffffffffffffffffffffffffffea7fffc3fffa5ffff0fffd08088200400000000000048dfebfe7fcff242ad1568fc80a0e6e65dbbae25cdb76fbbbb72
  | 6, 0 => 0x2418000cc0028a000330003feffca8140fdfff2a4803fffffffffff5024aadb56d0080a3ff401aa000ff5496ac803fd75e09878cc2173461e38883edfff401ffc00ff5497ffc03fd7ffd007ff003fd525fff00ff5e5595757ebfffffffffffd240
  | 6, 1 => 0x55fa300000156dcc0000e6e659ab2a25cdb66daabb72ffd007ff0cffd525fff33ff5c540540380e1501f00f8382404a0be780f3123c51e00cc36fc000560000f0001680003c000eabea7f0fc3a3f81fc0f0f6fce6e659ab2a25cdb66daabb72
  | 6, 2 => 0xffffffffffe4aadb56dff80a3fffffffd40ffffffffc03fffc646699535768c92649550023ffffea83fffffffaa4bfffff39b9966a4009736d9b600edc85505603c0f1701f80fc3c24095655d50ac3ffffffd2f04902f7f7688100fffffaa4803b72
  | 6, 3 => 0xfffffaa0503ffffea9200ffffaaffffc3ffe8ff6ff03ffdbf39bd9e6acec973ef9b6bbedcbaafa9fc3f0e8fe07f03c3dbfc206219034320c80640501237ffffea8140fffffaa4803fff7f9be7eef3173c71f3cccbeffff401ffc00ff5497ffc03fd7
  | 6, 4 => 0xffd007ff00379421f7d00be5c000000000005009004800240ffd987ffc23ff565fff88ffdd782f8e11c45cf1c386110fbf15615c4f8bcdf37f9bfaf4903eefa9febf0edfe97fdbc3fff002ff800ffc02ada000ff00a1782f9e33cc5cf1c78e330fbf
  | 6, 5 => 0xeabea7f0fc3a3f81fc0f0f6ffffffffffffffffffffffffff39b1166a8a89736d9b6aac903ff401ffc00ff5497ffc03fd73991066a820971659b688ed48e6e659ab2a25cdb66daabb72ffffffffffedfbffdffffc9a000bfe003ff00ab68003fc028
  | 6, 6 => 0x2090002000000000000008003ff401ffc00ff5497ffc03fd75e0be78cf31f7d75ebacc7ffc00000000004c508284000f9739b9966a4009736d9b600edcb1919a654d5ff76dbb6d55fdf39b9966aca89736d9b6aaffdf1919a640d0da32499014048d
  | 6, 7 => 0xaa000500000000000000a000afc003ee00a960003b8028eabea7f0fc3a3f81fc0f0f6fe5595757ebfb7efff7fffd240c647799537f68cda6495f123400bfe003cc00ab6800330028a8bc8770ec3a3f81fc0f0e4c85505617c3f1701f85fcfc240
  | 6, 8 => 0x39b8866ac80973259b6a0edcbffffea8140fffffaa4803fff39b9966aca89736d9b6aaedcbfffffffffffffffffffffffffe9be7fcf33f3d71ff8ccfefc824000800021041020803040ffd007ff003fd525fff00ff5fff401ffc00ff5497ffc03fd7
  | 6, 9 => 0x668003540089200055002000bfe457ff00ab69127fc028eabea7f0fc3a3f81fc0f0f6ffff401ffc00ff5497ffc03fd7956ffd5ffffffffffffff49a000956002bf00ab68003fc000a1f400730c28c3841c730c103ffffffffff92ab6d5b7fe028
  | 6, 10 => 0xffd007ff003fd525fff00ff5fffffffffffffffffffffffff00000000001b5524a92007f5c550560280a1701f80d828240eabea7fcff3a3f81fe8fcf6fd782ffe33cf5cf1ef8e33cfbfffffffacf33fffffebaccffffffffea8140b7effa24803b7a
  | 6, 11 => 0xc646699510368c92649001237ff401eb000ff5497ae803fd7eabea7f0fc3a3f81fc0f0f6fce6eed9ab6a25cdb66daabb7affffffffffe5eaff57fff89a287d061cc33a30e3871ccf040eabea7f0fc3a3f81fc0f0f6fc00a640032a008920002a8020
  | 6, 12 => 0xb9bd977aeebb7fedff6faedcbff413ffc05ff54dfffc17fd7eabea7f3fcfa3f81fc5f3f6fd782f9f7fff5cf1c7df7fcfbf95655d5faffffffffffff7f5c00000000006d5492a480124039b9967bcec9736d9f7bbedcb1919a654d5da32499255448d
  | 6, 13 => 0xfff997ffcaa4a24956daa8083ffffffffccfffffffff33ffffebfe7fcff3e3fd1fe8fcf6fffffffffffffffffffffffffffffffffffff7befbf7dff88a3ffff9ffffcffffd7ffff3fff3db9d76eeb9f7f7dfbeeeedc8e6e659ab2a04c9a64d2aab32
  | 6, 14 => 0xffffffffffffffffffffffffca26208810000000000002932fffffffffffffffffffffffff7dbffe33ccffffffaeb31fffffffffacf337befbe38ccbeffeafe9fe3f8ecff87fc3e3fbfca2ea7d0fc3a3f81fc0f076ffff451ffe8cfff5d7fff33fd7
  | 6, 15 => 0x21b010620888430c18622c103fffffffffffffffffffffffffffbf7fffbbfff7dfffeefffffffffeb3cc92ab6d0a332028ffd007ff002dd125dff00ed4bff401ffc00ff5497ffc03240df6fffdffffffffffffff49a3ffffffff6affffffffeabfff
  | 7, 0 => 0xbdfdde6acabfffffbb6aaedcbfffffffffffffffffffff268fffffffffffffffffffffffffffffffffffffffffffffffffffbff7feffbf7ffdffefefffffffffffffffffffffffffffffffffeeadaa4aadb124aa80a3ffffffffffffffffffffffff
  | 7, 1 => 0x816418530ce8c38e1c7334103ffd57ffebffffffffffff240bdf9977fcabff76dfffaaedcbfffffff3fcfffffffebf3fff6a9aa2a0500000000000080a3ffffffffffffffffffffffffde2fe7dcff3f3ff1ff8fc7effffffffffffffffffffffffff
  | 7, 2 => 0xffffffffffffffffffffffffe75b77d7fbfffffffffffdb72ffffffffffffbffbffdfffefffafa9ff3f0fcfe87fe3c3fbffffddfffeffffffffffffffdfffffffffffffffffffffffffa1f418730ce0828a145338002f7401dfc00ff5497ffc03b52
  | 7, 3 => 0xfffffffffc3fffffffff0fffffffa9ffff092aa055b7c2028fffffffffffffffffffffffffff6f9fffccdef1c7df732fbffbbfb7fafea02ac9564fa80a3ffffffebfafffffffdbebfffdf655fdfaffffffffffff7f5ffffffffffffffffffffffb7a
  | 7, 4 => 0xffffffeefbbffffffbeeeffffeefedfebfae8ff27f93ebdbffff407ffac3fffa5ffff0ff5fffd57ffc00ffffffffc03fd7fffea7fffc3ebf81fedf0f6ffffffffffff96ebef5f7feb3afbbfb7fafea97beddf6faedea874001cc00a3041071c03040
  | 7, 5 => 0x4a0aa280500000000000036fffaff9ff3fcfcffc7fe3f3fbffff997ffcaadf36ddffaaedcbfffffffffffffffffffffffffffffffffffebfdbfedffc0a0e6e659ab2a20cd26692ab932ffffffffffffffffffffffffdaa400a800000000000002d97
  | 7, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffff7fbbf7eefb973e79f3ceebefffffedffffaffffb7fffebffffffffff0fc3ebfdbfc0f0f6ffffffffc3f092ab6d503c2028ffffffffffecbbdbdedffe4eb7d2f9f7fccfff5d7fff31fff
  | 7, 7 => 0xfffffeeadaadfbff9b6aaedebffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 98 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 98 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 954 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 954 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 954 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 954 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 94
  | 7 => 316
  | 8 => 174
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe5657ad4bbddd8c39d05628498459d4491ef58a46ada5b144286174d1ae2031f13a996b80c7a7864
  | 6, 0 => 0xaa56d0f2a96418d9a76aa8f5a75b5c42a683fc41a31f8dca9f8be65997b985e697b460aa932551a98e75521a8a90d61b8a771d3089518a948812c7b0838976287f845fba7f091e687e31be677cd7750c7a42825a78b35d4e77e4c457760c26e775e09cf46ffc36976df368445bcf1e3c5a0127fb598ee60f566a65bb55ea166655c2777c5485373250611f74445c918a432865db3dce6b9b3b46e0e338de386a37f5fb6e364bba2333e946ff32ec2a6b2f7127be2d7039a228fba28325d7aa5321f477661ee9cfb81ee4a5a61deb2bdb192f4c5d18f082b61641dd470c3afbd10c176371087d5c6d08684335060e38ae05cbc3eb01c849e000a964a9005b62dc
  | 6, 1 => 0xff873e38fafcfd9ff8fc93e9f28f6ed0ef4c1a07ee353c39e64564dbe525fe41e4791643e1685edddeca413fdeb6c65bde888a16ddd6be4addd5104bdba16e3cd6e8eeb3d61c1911d4e51ca3d3e8000fd0a2ccb8c7203ea9c30401abc009b375be8c5f4fbd4fa6e4bb778f83b912e660b5c200ebb56e9017
  | 7, 0 => 0x3a7ddcbe399419c3398723eb393eacb738548d8336a00811352a871634fe19b3341521d832607e9c31e7888831d1dc0f30f8a76830be633530166e862dc2dfc42da87be62d4b4a562d3c4e342ba1668d2ba14e5f29d8b8d127b71d74276c2f1925b728c224e08d7223d66c01237cdf7522e324e6224692d0200418631f83d1e61c9b82401c71e488197d745f17c643f817b4472e174963751729d0d816fa6d0e16e0cb6b16d9da4615323cde14ea121413f7d32513b0aa6913a9910b10e8bd15106d29ec0d63f2d70ac65b25095681530894833f079798d60703f3cf06059bde05adbcb60508f76c04ddda79035deb4a02dd72760285c8da01701e9d014ec4c1
  | 7, 1 => 0x73dba243734c64ea7340ec50728c1df77261ed797212f91971bb686171b922286ed9ebf36e872d706e748d076dc9ac696d9e99316d25bd346c4c33a66bfb4b7e6adc34cb69352f2a6770f19466dbb401643c4cfc640b0b2163e67dd563e0daa363d7187c6366dd0a62feb19d624cbc8960c2b5c8606293f35d8b50955d2251fb5aa9b1995a85d80d59775ad458e63e3957b394f057aac49c5560122954b9a3ca5476faa352d17e215165e34b508cb8124f81ceb84f794c924f29e0d14f18fda44e924c5f4bdef14645553f88454c242043f0a5d143c02be142158be141dca50e401e74e23fcc8e133e87bd2c3e06d4c33c5a87423b30234f3ac8ab9f3a98b8af
  | 7, 2 => 0xa0d8e4b1a0517a1aa048290c9f28c2729f22ad409ed0b86f9a9a9c9d98cd057098b8596998b731ef9813b1fd95898a97956f33f79537d78c90a7af9c9066cae3901edd428f9cdb348f7a01798f0439188ef38f198eebe2598ee7e0d48deac4408cd699228c5bedf68c3546d98b313f378aa6c8a88a6a919c89e1cbbf880948ff87fa66178645f255861c2e0f85f34bf984bb531e848e986f84408b8683b5fb2482bdd06b818078c38031dae57f34ac6f7f16c98d7f0181c57d7f39fa7d6d98b07d3a4b537d0305217c35fc257c14b8b77b6057077a7d515179f6d084796f777578819ebb78273e62779c153b762dfb3475b65fd374fa5bd474d11cd3744b2fc6
  | 7, 3 => 0xd5411c2fd53a5323d3fe8630d3e17c61d1f036bad181a991d1172375ce7fff8fce4da72fcdf4cdc0cdd59e19cdb5eb8acd78b763cd333cd1cb529d26cb505e02c8bc96b5c8395986c6ebced0c6ca3cd4c65511a7c63dc002c61e73d1c55a2346c219a844c11c134cbf9f4a40bf96f89dbe31eb63be1ecd1cbbcb0e11bbc864ccbb34bab4ba1b9cc9b7dca10fb7bcad2cb6223002b5c72fceb4ffc1d0b44b4698b3e5304db3bdce26b398956eb2ab3aa7b28eac9cb2754e97b1e492b9b01f7f16aff01394ac65e7a8ac5d5acfac0835a5ac013418aa5256f7a90c755aa84c7657a80442f3a7d3d57ba7017182a4dddfcfa49e2640a46037bda2f4d02da1bba7cc
  | 7, 4 => 0xfffc5d93feda9194fe751494fe2600bafa63eaaef9b12052f8c43025f85763bff746a627f72cb833f65cc7a3f5edb246f5aa601df54c801ef53ae9b1f4b52652f48db4f3f0ca90eaf0c1a738f0806e1df014d348efea4737efc8a02fef241b62ee573222ee232b98edc84c15ed44dcb7eb693e5beb1bcae4eab87239ea5ac554e973ebefe83a225fe772088ce668c321e6663b98e391f66be2409462e1693461e11b01c6e08e32fbe084a31fdfc005fcdf6be908df5e8ecfdedfcd84debbf3e3dc944d12dc48edbadba99926d9c403e7d9242fc8d7eff94dd7b78622d71e4fb4d70629ebd6bf8ec1d64c5e49d5d34a53
  | 8, 0 => 0x610435b35ffebdc45cd9d4965ad63cb157071c3856be7b5a55ca6f1f5259d3f64f8c4ec84d654bd94b68370a493fdda948729a87475dbbe84732c7a146710d204518904741a5e6104127055140e84f8e3ff68f7c3f2081f13d4653de3cecc7523b833cf4378e462f3739210534f24128343d60ba3152d1b92efd20052c15bd4a28775138264ef7d72337f35b20e76f151f6c42e51f1de2f31aea0a4d19d937851795e897165c0719143b447a11f56dd81148f4dd113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c80a318f1509b19a3509362f25090539cd089092cb0833f081074f616d0542e9eb04d9263802aad2c502364b0c0207384501203cb5
  | 8, 1 => 0xbd803bb0bcfc50b1bca76cc7bc493651b8d96746b87c35b6b873dd03b7687b7fb6c6f64cb3a73663b2f317fab29d1a79b270e6dfb1c7f7b8b1835a13aec60e88ad236b49aa8f5ebaaa179779a7451c10a44f8f04a390573e9ea809f79e2ebeaa9d88b8ae9d74f3089c2db84895cf9faa95a5e40293ed392e92e93b1e8fd5b8278ed83cbc8e2c693f8dbb17a38d7050208ca08ee28af523a2878bfb7783f51b85805cdfa17f4e6f717d7af2fe7bf5a68f7b9511f578bbf1df78684b4e77e7dc9d769239d874b531aa73f5bfea71df65406ffb47d66fdeeb236ecbe70b6be756ea6a64da186a43e0666905f1de687be4eb64551b2862c0d36d61ea5a3f619d587e
  | 8, 2 => 0xff4ee851fdf36a02fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f60d202bf412b20ef4062968f3481209f1585dc2f11ca230ed407379ec49cb77eb937f53e6c9add1e6b6c017e682d354dfdc66f4dfb9ecf3de2301cddd4e61d9da67937eda1a38e2d85ec19bd3803890d2cc32a8d220727dd12c9509cee4c0d7ce88a557cdfdc547cd087d4bcbf8a2e1cad798a1c9a9074bc7b2b977c74fc98cc665ab70c2f82f95c28895cfc23db30dbf932072
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x901010000000000000004002a0800008010000190200003004000084080b2054200c0190400c0150801b040100260c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1431000210
  | 6, 0 => 0x86677677766276857665876776277765
  | 6, 1 => 0x54888766666677767668687796872778
  | 6, 2 => 0x646876776677665267746678778316
  | 7, 0 => 0xba7b8a7a6bbbbab6bbb6aba6bbbbbbaa
  | 7, 1 => 0xbabb69abbbbcaabb88bbbbb87bbbb5aa
  | 7, 2 => 0xbbbbbbb7aa7bbbb6b5a77bbaa7bbbabb
  | 7, 3 => 0xa8abb7abab7abb7b87bbabbba9baa8bb
  | 7, 4 => 0xbaab6bbbb7bbbbabb8bbbbba6bb6a7ab
  | 7, 5 => 0xbbbbb6abbbb7aabbbbbbabb9bbbaabba
  | 7, 6 => 0xab7bbb9b56bbba7bba88b78bbb7abb6a
  | 7, 7 => 0xbb6aba6babbb6a56b6babbaabbaaabba
  | 7, 8 => 0xbbbababaabbbba6aababbbab8bbba7a8
  | 7, 9 => 0xbb5bba8a6bbbbbba6abb7bb5abb5
  | 8, 0 => 0xbbbaaaaabaabbbbbbbbbaaabbbabbbaa
  | 8, 1 => 0xbaaabbbababbaabbbabbabbbbbbabbbb
  | 8, 2 => 0xbbbaaabbaabaaaabbbbbaaababaababa
  | 8, 3 => 0xbaaabbaaaabbaaaaaabaabbababbbbba
  | 8, 4 => 0xbbabaababababbbbabaaabbbabaaabbb
  | 8, 5 => 0xbbbbbbbaababba
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 58 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 58 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1341 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1328 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1341 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))) (range_split (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2960 : ∀ i, 2960 ≤ i → i < 2976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2976 : ∀ i, 2976 ≤ i → i < 2992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2992 : ∀ i, 2992 ≤ i → i < 3008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3008 : ∀ i, 3008 ≤ i → i < 3024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3024 : ∀ i, 3024 ≤ i → i < 3040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3040 : ∀ i, 3040 ≤ i → i < 3056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3056 : ∀ i, 3056 ≤ i → i < 3072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3072 : ∀ i, 3072 ≤ i → i < 3088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3088 : ∀ i, 3088 ≤ i → i < 3104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3104 : ∀ i, 3104 ≤ i → i < 3120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3120 : ∀ i, 3120 ≤ i → i < 3136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3136 : ∀ i, 3136 ≤ i → i < 3152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3152 : ∀ i, 3152 ≤ i → i < 3168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3168 : ∀ i, 3168 ≤ i → i < 3184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 3168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_3184 : ∀ i, 3184 ≤ i → i < 3188 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 3184 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 3188 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)))))) (range_split (range_split (range_split (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))))) (range_split (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376)))) (range_split (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split z7_1440 (range_split z7_1456 z7_1472))) (range_split (range_split z7_1488 (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1600 (range_split z7_1616 z7_1632)) (range_split z7_1648 (range_split z7_1664 z7_1680))) (range_split (range_split z7_1696 (range_split z7_1712 z7_1728)) (range_split z7_1744 (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split z7_1792 (range_split z7_1808 z7_1824)) (range_split z7_1840 (range_split z7_1856 z7_1872))) (range_split (range_split z7_1888 (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984))))) (range_split (range_split (range_split (range_split z7_2000 (range_split z7_2016 z7_2032)) (range_split z7_2048 (range_split z7_2064 z7_2080))) (range_split (range_split z7_2096 (range_split z7_2112 z7_2128)) (range_split z7_2144 (range_split z7_2160 z7_2176)))) (range_split (range_split (range_split z7_2192 (range_split z7_2208 z7_2224)) (range_split z7_2240 (range_split z7_2256 z7_2272))) (range_split (range_split z7_2288 (range_split z7_2304 z7_2320)) (range_split (range_split z7_2336 z7_2352) (range_split z7_2368 z7_2384)))))) (range_split (range_split (range_split (range_split (range_split z7_2400 (range_split z7_2416 z7_2432)) (range_split z7_2448 (range_split z7_2464 z7_2480))) (range_split (range_split z7_2496 (range_split z7_2512 z7_2528)) (range_split z7_2544 (range_split z7_2560 z7_2576)))) (range_split (range_split (range_split z7_2592 (range_split z7_2608 z7_2624)) (range_split z7_2640 (range_split z7_2656 z7_2672))) (range_split (range_split z7_2688 (range_split z7_2704 z7_2720)) (range_split (range_split z7_2736 z7_2752) (range_split z7_2768 z7_2784))))) (range_split (range_split (range_split (range_split z7_2800 (range_split z7_2816 z7_2832)) (range_split z7_2848 (range_split z7_2864 z7_2880))) (range_split (range_split z7_2896 (range_split z7_2912 z7_2928)) (range_split z7_2944 (range_split z7_2960 z7_2976)))) (range_split (range_split (range_split z7_2992 (range_split z7_3008 z7_3024)) (range_split z7_3040 (range_split z7_3056 z7_3072))) (range_split (range_split z7_3088 (range_split z7_3104 z7_3120)) (range_split (range_split z7_3136 z7_3152) (range_split z7_3168 z7_3184))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1392 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1408 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))) (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688)))))) (range_split (range_split (range_split (range_split (range_split z8_704 z8_720) (range_split z8_736 (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split z8_832 (range_split z8_848 z8_864)))) (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))) (range_split (range_split z8_960 (range_split z8_976 z8_992)) (range_split z8_1008 (range_split z8_1024 z8_1040))))) (range_split (range_split (range_split (range_split z8_1056 z8_1072) (range_split z8_1088 (range_split z8_1104 z8_1120))) (range_split (range_split z8_1136 (range_split z8_1152 z8_1168)) (range_split z8_1184 (range_split z8_1200 z8_1216)))) (range_split (range_split (range_split z8_1232 z8_1248) (range_split z8_1264 (range_split z8_1280 z8_1296))) (range_split (range_split z8_1312 (range_split z8_1328 z8_1344)) (range_split z8_1360 (range_split z8_1376 z8_1392)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366911267056923319051042215165952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102889__k11_aux

theorem PEqualNP.Outside.V_meta_102889__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911267056923319051042215165952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911267056923319051042215165952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102889__k11_aux.upper, PEqualNP.Outside.V_meta_102889__k11_aux.lower⟩
