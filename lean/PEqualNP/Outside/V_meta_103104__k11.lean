import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103104__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0f0f0000000000000ffffffffc0c0c0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff000000aa00000000000000ffffffffff000000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff000000f0f0000000000000ffffffffff000000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff00cc00aa00000000000000ffffffffff00cc00aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff000000faf0000000000000ffffffffff000000faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ccc0f0f0000000000000ffffffffffc0ccc0f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0ccc0faf0000000000000ffffffffffc0ccc0faf0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (20, 52), (22, 54), (22, 86), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 20, 22, 22, 32, 34, 36, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 52, 54, 86, 96, 98, 52, 100, 54, 102, 52, 112, 54, 114, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [90323535934560, 55071451013172, 90255285051462]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 96), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113)]
def r1sG : List Nat := [24, 25, 25, 32, 33, 40, 41, 41, 48, 49, 49, 56, 56, 64, 65, 72, 72, 73, 73, 80, 80, 81, 81]
def r2sG : List Nat := [88, 57, 89, 96, 97, 104, 57, 105, 112, 57, 113, 57, 120, 96, 97, 88, 104, 89, 105, 88, 112, 89, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80440865675360, 80372414636120]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa775c67d
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0003000300030003000300030003000300c0c0c0c000000000c0c0c0c00000003000000030000000300000003000000808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f838798e7003ff000601f3236b7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7aafff4aa691f3276b7ff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115)]
def r1sG : List Nat := [10, 11, 24, 25, 25, 26, 27, 27, 32, 33, 34, 35, 40, 41, 41, 42, 43, 43, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 64, 65, 66, 66, 67, 67, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [74, 75, 88, 57, 89, 90, 59, 91, 96, 97, 98, 99, 104, 57, 105, 106, 59, 107, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 96, 97, 74, 98, 75, 99, 74, 88, 104, 75, 89, 105, 88, 112, 89, 113, 90, 114, 91, 115]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [91478965176928, 80381038125144, 91445008097354, 56192454516793, 47396194639929, 80381038119512, 90409519495520, 80440899357280]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa941877b
  | 5, 0 => 0xff4679d4bf3040f189abab206cd0785b4acd9587
  | 6, 0 => 0xe8ecd955d717d1f4d2ab8fe4cd1a0691ca5e17e6b25c85779f9a64967dacd9be595bf14b569c0c2d41e4e9c000801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000a0a0a0a00000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000a0a00000a0a0000f0f0f0f000000000f0f0f0f00000000f000c000f000c000f000c000f000c00a0a00000a0a00000a0a00000a0a0000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa000a000a000a000a000a000a000a0000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000fa0a0a0a000000000a0a0a0a00000000f000f000f000f000a000a000a000a00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f00000f0f00000f0f00000f0f0000
  | 0, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0000f0f00000f0f00000f0f00000f0ff0000000f0000000f0000000f0000005050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x34156051a04a028d2608150629c0a3314805
  | 6, 0, 0 => 0xa8d06501a83418aa61a0c59818662aa40619a255018683142061a5065018683160061a0c57819062a9c061a0aa681868315806
  | 7, 0, 0 => 0x68315406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdb6a0000fc0f03f0fff003cce38ce3ff0000d800d800000fffff0000000f0380ffcc0000d800d8fffff0000000
  | 0, 1 => 0xe0000360dafffff00000ffff03f0fc0f00000000db6a0000fc000360dacce320db6adaff03cfff8cffff000ffc00fc
  | 0, 2 => 0xf003cfffffe300000ffffffffffff0db6ada00fff003ff0300000f0000fc331cdf249525
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa92bfffff4855fd4f4bf0fff027cce38ce3ff480ffd20fcaa92bfffff48556d4f4ba0ffcc4005d920d8fffffab6dfb7
  | 0, 1 => 0x44e1054b60da556d400000b7aa02b0b40f00888225db6a4855fd4f4bf0ffcce325db6adaff6fcfffacffff480ffd20fc
  | 0, 2 => 0xfab7ffffffeb000005492048ffffffffffff00b7f002df0355480f4920fc331cda249525
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf3193b8d
  | 6, 0 => 0xc71ce7d461c9809d60d528e820203355
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 52), (21, 53), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (64, 96), (65, 97), (68, 100), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117)]
def r1sG : List Nat := [20, 21, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 37, 37, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 56, 56, 56, 64, 65, 68, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [52, 53, 88, 57, 89, 60, 92, 61, 93, 96, 97, 52, 100, 53, 101, 104, 57, 105, 60, 108, 61, 109, 52, 112, 53, 57, 113, 57, 60, 120, 96, 97, 100, 101, 88, 104, 89, 105, 92, 108, 93, 109, 88, 112, 89, 113, 92, 116, 93, 117]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [84856161186912, 93583868256344, 54002055656505, 93653059526708, 83752354657632, 80440935068768, 84787707797592]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x94684d0c
  | 6, 0 => 0xd61221bdce189fc0ab927ca7a22344f88b6345505ee3a7ef4f5118b4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccc0c0c0c0c0c0c0c330000003300000033000000330000008888888888888888888888888888888b3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00030303030303030303030303030303030cc00cc00cc00cc0088008800880088033333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf333333333333333222222222222222200cc00cc00cc00cc00cc00cc00cc00cf3003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4825d063825c06b4382564382a06432590643875064362506
  | 7, 0, 0 => 0x4382506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00f1e78c0000380001fccccca1ccd966800003ffffe00ff000ff0007ffc3c3003c79e300ff000cc0663ffffc0000000
  | 0, 1 => 0xfff00fff803ffffc00001ff00000ffffffffffffc733659aff00f1f01f80c03fc383f81fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffd7fbffdd55543a1501fccccca3ccd966aaaabfffffeabff550ff54a7ffc3c3117c79e355ff0a8ee0773ffffe4aad754
  | 0, 1 => 0xaaf00ab5801555400000154000006d54a2afffffefbbf7deaa00f1701f80d57fc3a3f81fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe01d00f7
  | 6, 0 => 0xf476c5d5e15f7ebec3e03a50b31c75feaed23dd273bf584e3d78b30f328aca9e13568186
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000084100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x26a59
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (10, 74), (14, 78), (20, 52), (22, 54), (22, 86), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (64, 96), (66, 70), (66, 74), (66, 98), (68, 70), (68, 100), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 10, 14, 20, 22, 22, 24, 26, 28, 28, 30, 30, 32, 34, 36, 36, 38, 38, 40, 42, 44, 44, 46, 46, 48, 48, 50, 50, 56, 56, 58, 58, 64, 66, 66, 66, 68, 68, 72, 72, 72, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 74, 78, 52, 54, 86, 88, 90, 60, 92, 62, 94, 96, 98, 52, 100, 54, 102, 104, 106, 60, 108, 62, 110, 52, 112, 54, 114, 60, 120, 62, 122, 96, 70, 74, 98, 70, 100, 74, 88, 104, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90487786063434, 83692507914328, 63901904826420, 90358029890658, 90289779007558, 50707664756788]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 47
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8d0f5c8f
  | 5, 0 => 0x565d203a35d3a746
  | 6, 0 => 0xeb478e99d26592aec9dcc0d1c6f37fa8b9965a73adb1ba19abe7c392a419e321a0e7e85290c14e078f3913ab8bcd310f8894dcf88870eb768329b9df7cb03c9e7829dace77c76deb6d8128256cc792ab6be170974b190a204900c2cb4704b4fb3e29456d37c11af0365b989030d29d682d59dd0c2cc3c1982b5bbd502863fb7d24ddc68924d1f13f233de51b21c3e65820b6c2f5154a00fa139df4ce10cc2e1b10878fbf0bd32a630794ed7005cc52db055a1b150474f4880114de3f
  | 7, 0 => 0xd37497c9ce630649caad8994c9dcc0d1c4b9451aafb03a389f0900429629d1cc8a8e20287d93125077c76deb743552236cc792ab4900c2cb45cf79b544996c48407e18383b20f4e13960d27e34e3af23183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888000000000000000155555555540154015555555554015402aaaaaaaa22222222aaaaaaa8000000055555555555555550000000000000000aaaaaaaaaa00aa00aaaaaaaa0000000155540001555400015554000155540002828282828282828282828282828282855555555444444440000000000000000
  | 0, 1 => 0xaaaaaaaa88888888aaaaaaaa8888888800000001555555540000000155555556aaaaaaaaaaaaaaaaaaaaaaa80000000550055005500550055005500550055008888888888888888888888888888888955555554000000000000000000000002aaaaaaa800000002aaaaaaa8000000055555555550055000000000000000000
  | 0, 2 => 0xaaaa0000aaaa00000000000000000000000000011111111000000001111111100002aaa80002aaa80002aaa80002aaad5005500550055000000000000000000aaaa0000aaaa0000a0a00000a0a00001555400015554000155540000000000000000000000000002aaaaaaaaaaaaaaa91111111111111111111111111111111
  | 0, 3 => 0xaaaa888888888888aaaa888888888889111111111111111155555555555555540000000088888888000000008888888d5500000555000005550000055500000aaaaaaaa00000000aaaa000000000001414141410101010141414141010101002828282828282828282828282828282d5555555555555555555000055550000
  | 0, 4 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a15555540154015401555554015401540002a802a802a802a802a802a802a802ad5555555505050505555555550505050a0a0a0a000000000a0a0a0a00000000155554141555541415555414155554142828000028280000282800002828000011111111111111110000000000000000
  | 0, 5 => 0x155555555555555555401540154015402828282828282828000000000000000055505550555055505550555055505550a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955115511551155115511551155115512aaaaaaaaaaaaaaaa82828282828282855555555550055005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x2420481d461420445
  | 6, 0, 0 => 0x25c3012c4609b3012c463c908c68464493012d5618908b64462583012d7608c04e58462412d511463c2301384624c0532c462523012c4644908c050618f242044608c04e107624230110063423012ca6
  | 6, 0, 1 => 0x24c05510762623212c4608c04b38464490812d461890812c467912423016242301120644908c04b618904b544625f08c044678908c044608c050384614908c0446242301744608c2d938461890814046
  | 6, 0, 2 => 0x242a012c463c9081114624230b64462420445076242050944624c05054464423012ce624c2d9544644624204b62423272c462660812c4624231a2c46242065107624231064469023232c46
  | 7, 0, 0 => 0x90908c04b11c908c0632c472423012c4b5c008c04b3846242b0c04b11c01890812c460112423012d898823012c4724232b04b11c908c04b54473c908c04b11c024204b114634908c04b11c90aa3012c4724232904b11c02423012c46
  | 7, 0, 1 => 0x242301404624230184b11c908c04b384700908c2d911912423012c472423012c429c90ae3012c47
  | 8, 0, 0 => 0x2423012c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c00e0000000000fc0ffffffc61c00efffff000fffff0000000000fc0fffff000ff000ff000ff8e0e3000f3cf3d1c00e00000000
  | 0, 1 => 0x1c00efffffcb7fffff00000fffffffffffff00000fc0f0fc0fc61c00ecccb2cb7000000000000000000fffff00000fc000000000
  | 0, 2 => 0xff000000000001c00e00000cb700fff00fff00700fc000000000ff00000000f38ff000ff00000000000ffffffffe3ff13334d348
  | 0, 3 => 0x1c00effcb2cb71c00effffffffe3ff100000348e0000f0000ff800000ff0000000000000f3cc351f1cfff0c30c2fffffff000ff8
  | 0, 4 => 0xe0e3000f3cf3d00fc0fffc0fc6ff03f0f03f039e0e30ffffff3d0000000f3c000ffe30fff3cffde000000000f38e3ff100000000
  | 0, 5 => 0xffffff0fc0fc6e0e3000000000e0ff0f0ffcffffce3eccfbefbf1cfcefcff2ff7fffff00f3cf3d00fc0f0fc0fc6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c25e888a28a7dbfedffffffdebeb7ffffffdbffffffaaaebae7dbfedffffffdeff480ff514ff8e4e3255f3cf3dbeb7faaaeb8a7
  | 0, 1 => 0xbeb7ffffffdbf6d6d600000ae7fffffffffffff49fc4f0fc0fc63c25ecccb2cb792929aaaeb00092929fffff518dbfedaaaebac6
  | 0, 2 => 0xff480aa000ae02c256000008a700b7f00aeb00749fc4a0ac0ac6ff480ff514ff8ff480ff514ff80000055514518c3da13334d348
  | 0, 3 => 0xbe25effdb6dbf3c25edddb6dbf4148000000240ed480f5514ff892929fffff518a4a3255f3cd3d1b1cdaa0c30c2fffffffffffff
  | 0, 4 => 0xf6f3bffffff3ddbfc4fffd4fdeb603b0f03f039f6f3bffffff3d8082055f3c518ffeb2fff3cffde440055514f38c3da122249240
  | 0, 5 => 0xffffffafebfe7e4e3200a28a25edff6f5ffcffffce7eddfbefbf7dfdefcff2ff7fffffffffffffdbfedfafebfc6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 17
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe34dfcbfd37497c997485f9574da41bc721a0e6b556cd20e4b8d866247d0e34d4541cdfd3acc99193960d27e321fc6b11fd30ae51f376cbd1c041e2e17bcb80914e06d24
  | 7, 0 => 0x5f4485972faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xed05
  | 7, 0 => 0x39
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (10, 74), (11, 75), (14, 78), (15, 79), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 96), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [6, 7, 10, 11, 14, 15, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [70, 71, 74, 75, 78, 79, 52, 53, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 57, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 96, 97, 70, 74, 98, 71, 75, 99, 70, 100, 71, 101, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [91591609435722, 56209635176500, 84864784675937, 91462187638854, 84787741476440, 92557842932020, 90409920979274, 91427359306848, 90289780438086, 91393468489816, 51811488392244, 84864782648929, 56209668846649, 84912295403608, 56209634385977, 84856192517728, 91479033658464, 73999423264842, 63901920616756, 91359108423750, 93678928814132, 84912295403594, 51811488129081, 56209636939316]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 263
  | 7 => 1031
  | 8 => 535
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5d155e9e4985239c6298c19b0ee64e294eae55e50820f9f457ec2c43220ef3b1829383808644c6d
  | 6, 0 => 0x32acfc06326d0aed3267af8531e1b69f31450d0f310289dc307941673022b4692fbf74dc2ed9db832db325ee2cebedb029840ade28c96f6a275f41cc2720f59f26b4151526a3d23c257bc071247a1f7d2381e1902377ca551f0971301dc6c33b1cd5ff501c1bea061b4e9d571b3650ad1b0ff2dd1abbf3f4194f860518eaa10d18c840721816fb3017f6bf5a17b866081702bc9c1660cbb11617b88c157b325813bbb6f6133d6e1e13377a8e11cc76e7112e48d9108acb890f8c32a00f24a4ef0e9869ed0e14ca850e0882450e0098a10c83d42f09d6b75e09823bef0843ffd708140ade07fae19b07c1776f078aad5604fca8a7047c4d1001af1461014ff85f
  | 6, 1 => 0x7a39e10c796d24387876dc4578635a2677d06ca7773cba4275f2aaad7555acf574278c58737ed14871a0851d71819bed70fa96907009635a6e9e80bb6dc89ccd6d991ebf6c7fa8cb6c2ef1216673d2cc64dd002d62ca25be625508b661e807f65ed211ca5dc237605bdaea035b553dc0594311d457fbbaa257f16cb257381a3156ebe038545055f2534f659552d047f65061c3094ff2c4c34f1d40b14cb1dd434ad2eedc4ab1b3d94a46ab31494105034694f40c449634f64418f5f2424628824233358741d3d174414fcab940db47ee3ff569c83f400a783dbac5273d3002413a6e662339e7a4a43826d6cb380a0e28376179673701c37136a993d134726fcd
  | 6, 2 => 0xb8faffc7b6703472b63497a0b60d789db5c1c70eb5473d26b527df44b49fa948b43762bcb3697dd9b2ffc1b9afd1488eaf2bfcb8adad458daa766772aa020f1aa8b1d0e0a429c343a19053319fa220399f5616419e8710619e2b81c49dcef5139a15b961980854f39800291397316cc193cd883a93a5e63491a0aabc915396899030df6a901fd8f8901714208d3b99318cdb9e198c5a2a6e8c4a72b68ae045188a84f8c88a0ff7cc89935718880959f98772cd60870ee64286a95494842a2a98841fdca8831a502e82eb012f82ace7c6813ca995812efffb80aff6b78047066b802aa9d07f54d1e87e5740ad7d8ca2467c9032ff7c7cc7dc7c140f7a7bea158a
  | 6, 3 => 0xfa451e10fa16ec7bf9739966f92f85b6f9071211f739adcaf6422f3ef5d78a13f5c062c2f4b15ba1f45bce26f429240ff34bf3bcf27cf4e2f0edfdf4f01ee659efa4a6ecee0809c6ede5d557ecc1d68deb774c0feaee300fea458708ea049e7de8f97298e7cb6f04e704dad0e61fbb4ce34db345e33e5443e269f9f7e0acd062df4548b4deb2323bddbc1001dcd3f1d2dc011c16dbf7df91dbb4633ada39c1dbd74c3ab1d666a158d658f735d362f473d0ea1670ccb68ed9cbdd53ddcb78c11aca13bf48c9a2192ac959d2ddc94ac9dac8ec9721c78df739c60d0e48c50319d0c094f760bda77036bd468b9abcc1d6ddbc288e73bbcf01e7bbb1fc73b96108cf
  | 6, 4 => 0xff563dabfef0fe07fdf293e5fc9cfd6efbaca352fab2700dfa4c1bbf
  | 7, 0 => 0x10048b0e10037fff0f951dac0f4dab8f0f1a56ff0e977a600e3a65150e150fb00df55ab60d1c85c60c63c9de0c5044100c4572430bc6899d0b8b2b4e0b37ca880b0786ce0aef37990a8a9ccb0a35e04f0a3338700a16031a0a03363809e8b8d709928d3a0929abb70909518d089a90f10891d3ec0877477e0843ffd707b3f6a507392e7e0728576d0703f3cf06e6a5af06d3820c06d0221406ad35a006a58873065ea586064eee3f061c45b505b0d54a0585680904d04f7504cf7e76049e4094044817e3036ac1880350ee2d02d6b59702bd11b1029be8b6027f762501f5d2bc01d9bbc601cb171101701e9d01520e1400bd337000b2724200a6187500086ca6
  | 7, 1 => 0x1e6a217b1e3bdd201e2ef8a01e2e27a11e1458bc1e0eed781df8bd821d73a4101cfaceec1cf746f51c8e841f1c71e4881c355ec21c2440a01bd7173a1baa94c319f6e381191b9f8b1911519b19011df918784c76185335d21815c0da180bc52117f82e6017dcf0d8179f56e0175f864b175e0d31174f9ed617496375173fb0971706bbbc16a10851169a057a16672ff0163d2d1715f2029c15e1007b15a62dff158ea45c14eff6b114e9bf22143938b013feeb2a13fdc17713cca60e13b60eb113a74aa01385109f1360813613563346134c178f132dd71f1250a6cc1218da5a11bc74d311afeca81181a7f210ffcc9c10d0e74110c2f50510820ec2105fae6e
  | 7, 2 => 0x2f6a5a242f54374e2f4f3ae72f3605002f1cdf502ea2529b2e1f0a0f2e1cd4c82dfeff862dd4e77b2dd1e7c02da28bf22d0d35552d054bb12ce0e2382cc663a72cb4dc712c5fa0942b895bc02b6ded562b00135a2ae907422abcd6762a79db8b2a6e6cd029e3487529e0b7ed297b1dad293cc1c1293bf0c229118cb728e7344628b48a2f28b46a212896a42f28453d9727e6dd35279c0d672773b8db2757fe68274327e327085b02264359e62637f02726041914255ab8c62525f79c245d917e2449b05c23daaaca2337d4dd21b89a862192358f214d3cad20cf6a4720cd21e820bbe78c20ae554020917237200418631ffdbfd21fe19e721f83d1e61ec9a6f7
  | 7, 3 => 0x406732c9404389863e0eeced3df1af803d6d90453d3953f53d2edc593ce05d593c766e513bdd2c653bac22e33b6da7023b614e5e3af7f12a3adfa4843acd3dfd3a14a5ed3a12801f39c0a704395d73d238d819b0388b98203846089137ccf38237c2a592377e35a03721c647371bbcba3718513936c2c61036bd19183674f554365c1b0336269e4a361f61a73615600935eac760352a871634ceb49e34b1ebf234726fcd33d4889233a2557d33a14aa8337549813352c3963315346132c06a06328181fc327dfa0532788886325fc724323d5847323c2d9e318250eb316806b730f1a08730ea050630c18748309e59c23096061d3032fbe930298b252fa77c28
  | 7, 4 => 0x508f844a5083e82f50216f3b4f9b58fd4f8217a04f475a144edadf1c4ebf7f264e3a08e74e13becf4e04f6154dab52544da104644d974eeb4d6c88044d4045134d00fea84c9b77ea4c83a5fa4c574a4d4beab7e04b5bdbda4b4d97c54b1f58a54afd6da54afb74aa4adadd764aa28d594a77870c49dd75b7498de1cf48471d164842a79c483e998a483633aa48171bd14800f8fb47d3edab47c2e0ae4776b23b46cafe814663f4dc46250cd246115abb45d1dfad45a8854c4575c7ca45553f8844c5664a4450c04743cd15fb434e2aa4434c028142d5da6c42b7951a428bfec1428814b94283469f426d23c94234e402421a610e41ee1c4e412de94d40a8b003
  | 7, 5 => 0x63f6989a63e896a26368653462e40f5e629ec8776275014361e77217612176f460f3eff560c2b5c85fab53705efa1cd85e7334735e240f755e0842b65dca229c5dc0a8245d6411ef5c6f06355c5f392f5c51a3b65c34b5515beaa7ec5bce6d9b5b91b1505b5574845b4a52075b2f385c5a9addfb5a7aa1765a5319465a0cd13059e265be59b96e77591952a058924e1e587d303457b3b768577b60b0570ec13856cf2e8f56b5173b566e4b1d55ca1a5655ae46e15596417f5584b287556ff94e556ef3b354adaf955490727553fe502253b74a9a53ab03fa539ee276530a146a52c314aa5230629b51faa842518a81b55172d6705171bdfd5127d968510e3f3a
  | 7, 6 => 0x73dba24373c3aba0737288607355090272e9199272723b477263c02c720bcf6a71d4fb0671bb686171a4de58713c407e712f4fe970dd3c95708c04e0706079156ee57a966ed9ebf36ea2cc196e9fc14b6e93a4626e3170506defb56b6dd475796d9f73646d5cf94d6d0a1c126cf2899a6ce793366cc13a4b6c1996f76c11d7556b828e3b6b7f01cc6b3c4b4b6b34f9f16b1610486b12ba756acca3e36a5d6d8d6a2a681b6a09992e69b666e969944ca7697306c7694baf006937a9b76931d89668f20d4768da22de67506bad67501ccf67479495673f4c2866ad9f4065f834e6659cd13d6599a71c658f825b6546d6d46526cf0a646f49c664271bc16403b657
  | 7, 7 => 0x83af9dc3834dc40282a48f0e8266625e82649a208259ad8b81ced8ce816a332c8168d1ec80dbab6280b062337fa543ec7f967fc27f570ff07ebd748f7e44617c7dcc76ea7d967b3d7d475ee27d2177ed7d172f8c7d0d2faf7d0c44407ca54b707c4de4f57bf4613e7b205a2c7b0c71ee7a68497c7a5ea1907a59f0d07a2dbd7279f31e1879ceda5379bc33b4796f777579405c1379166a9a7911f3f078dc266778c7fc7178a437e7788a254d78804a33786ac26e776d562d771bc9287713c9a17708dc6a76f61fc276f25705767f722f7675243f761f99f675be4e0675ad6749756f97c57555acf57533679174d11cd374977acb748714507480cfe873ec8ea5
  | 7, 8 => 0x96d51fb796c8486896c5f825965f42d896416d5295c3dd10957ad503937bc7e492cbdb9a929e47d1929de29c91eef7d391d10b01917a4b4e91238f3e91109a7f90864efd90391a6690243caa901b65d2900d9bf08fe0a3e08fd751e68f4736618ef38f198ed201e18ec594d28ec54b3f8e8f31768e51afca8da333cb8d3c60b98d32f1478cd964bb8c4661908be6761c8b33a4318a3541e58a05eba189f3052f8972a068892ffc6e88bb8eed88856b3a88816c49884a06e7880948ff87ef607b875bae1686e9adc2868b433b868151188645f255861c2e0f8615c61d85c8c271857885dc852758b685056fa584a701bb84a63bd9848f9194847892e4844e2534
  | 7, 9 => 0xa6778070a664adcfa641fffca64064c5a5f12649a5ae07a4a586cc79a51d4be4a4dddfcfa4a4135ba49337c9a47cfc61a47c2b62a37e9414a3248fb8a2d7f20ba2cbf171a2836283a2349ef6a209c314a1bba7cca1b19ad6a14e09a6a0ba5741a08d7b9ca03607f49fe9ec669fe3b1b99f73db939eecf1c19ed9d81c9ed2da6d9e4b06549e2701e89e1e2fe69e176ecb9d833d0d9d7261319d5946cc9d4cdf899cea299f9cc20a7c9cbdc6f39c8b4a339c87e1739c8707669b78c7539b7673659b3dfa729b0d9c679aff38ec9a552cae9a3e72399a383f6a99a96ef698dce2479886f9ef9871d748981c1dba980446f1978636a297558bde970011f096ec295d
  | 7, 10 => 0xb6a0808bb6225a98b5b165e7b55bb435b530286ab4b86120b47928f6b4098ec8b3dd09e5b3225e76b302e032b2d23b4ab22b59f7b1a32fb5b1556ce9b13fee63b098762cb02ebbaeb026f193b0040d53aff6235baff5525cafa095e0af9c5338af750a15af6debc9af58c04baf1bc730aee092f6ae34a141adf88a58adc1bc9cadbe34a5ad911e86ad8ac0eaad49e388ac9d4b7eac65e7a8ac5bd2c7ac2a84c5ac1fcc24ac16f3faac1622fbac0bd50bab064891aaf7b587aadd1ef4aaa39cc6aa9420a4aa5f31b0aa5056b2aa451f16aa1d5a1ca9f31830a9e4f828a9e134e3a999d69aa92d2baba92d13a9a8b027b2a881cff4a8069e47a7115bb4a6b7216c
  | 7, 11 => 0xc5032ca6c4c30ea2c4a27a40c43be9b6c42598aac4198dc8c3eaac78c38757b6c33fde0ec32d2581c2e4ee56c295a66cc244f79fc1dcdf04c1af5cdcc1894602c0c99b53c0c41093c0979772c047c27ec02e5159bff03c62bfdc2143bfc356fabf6cea24bf57f4fcbecc7e94beb67797bea16afebe8be309be86551cbe5ac951be02bc86bdfe8e3fbdcc3961bd767ab2bd3034d4bc8cd5b6bc7cbc86bc21c0afbbd88bbfbbc864ccbba7e2a8bb83c426bb34bab4bb08f23ebace1b3bba9cd7cbba5aac42ba2102eeb9ef4e69b98cfd61b94cd0e8b9375b9fb9113bbdb8d0c4b4b8c6f41fb8adcae5b8a17599b7c8b347b7078d65b6f3296cb6ec5d83b6d3c395
  | 7, 12 => 0xd219bf61d202a09cd1d9204fd1b51155d1a91410d16d7dc2d140a754d10f5981d0c6a752d0a536ebd07f39a9d0563805d020475ccf7c1695cf6c9496cf64d7cccf38cdaacf144095cf007eb0cefcf6b9ced644e2ced5fb9ece9f144ace98c8f3ce7c4248ce675148ce4da72fce30afc8cd886acdcd2dcdf1ccdd5265ccb1f89dccb0237dcc731093cc446739cb214f4fcaf61bb6cae51e18cad1201bca8794b4ca78034cca1b19bcc9f7080bc9eeb17ac97b1a82c945605bc91085a7c906c22ac8c84686c8c49cb4c825cba5c813aa97c7b683f0c7a59af4c74c6499c5bbbe75c5ab5ab7c5687563c56630fac55a2346c5445557c537b917c53386e3c53154c8
  | 7, 13 => 0xdf50ce6cdf358e02de8d753ade6be389de619599de50faa1de297fe9de096a95dd9a92e1dd777b33dd5f9754dd5c091fdd455094dd3d3700dcc2863adc198727dc08d4c8dbbc3bfddbbbd8b2dba22632db7b0d73db620d20db2e107ddb2d4183db2135bedae8fa02dad3b4f7da89dfb6da222d67da010b13d9ec8cf9d969bdaed9653f2fd8b3a6c1d8b3461ad8465216d82b1f97d79fc674d6e35804d6d1ebf0d66f72fcd65b3f0fd654ba97d653a14bd63069a2d600bbaed600ba5dd5fe0f03d58069dad55aab20d52c3a82d4f3ebffd46a395dd44bf036d441a246d40d082cd3e17c61d39c51fed34f0269d33c15ccd31ed56bd28a48fcd280a71fd275bea4
  | 7, 14 => 0xed853575ed4a3ecaecfba301ecb0f16ceca061deec1a5c24ec1a55b1ec0c0acfebc656c8ebbb41e9eb59dbd0eb477ce2eae07d5beac536a7eab89a10ea72985bea5ac554e9d2a346e913cc9ce8a85c02e89776d5e87e4c4ee85339ade84f7ceae7d97a98e74ea068e702f557e7014dfae69da1b5e690109fe68b9ecae6753491e668c321e618b202e603d098e5f107d1e5ddae4ee5dd8716e5d3c32de575d4bfe4e67999e485ba91e4721336e45caeaee441dd62e407cce0e3e02e5be33c7419e31ab5a9e2fbd3a6e2ee97e9e2a40986e24b12eae238abade2279065e21090ece1e899f6e17c80c5e13de105e08e32fbe062fcdbdfdd4bbcdf75648adf675661
  | 7, 15 => 0xfd9c6aa0fd115b82fcead502fcd36892fc792c06fc6db308fc67ec09fc5978d2fbc6e395fb44f4a7fb3a3182fae72b8dfae57e8cfa6d2ca9f9f3480af9b12052f96f133ef9573119f93ef24ef926833ff8f9f519f874c9fbf85763bff810ae04f7c4f1aef7ae3510f75b0221f7481018f6be407ff68a280df658a63ff5ef30d3f5e99d22f55daa45f55cc17ef4d3bca8f4ba3161f49dd205f4959a9af48dc47df3aafd0ef3a53ff6f380d692f350c8c7f2f19ae5f2c866d9f2536c16f2366f09f1ee5b8bf19ff405f11a2739f0b3f493f05a6807efeb3a30efc2b789efc10a88efa026ddef5f6388ef189e53eed4678eee573222edb1d2a7ed970bf3ed8889f2
  | 7, 16 => 0xffdea565ffb18372ff8e5fd4ff797c13ff3a73d5ff206256fe8e9fb3
  | 8, 0 => 0x26e769e826c7b7642603f20d25eb3ab625050bbd24582c84242898c822643afd211ed87820d53b2f20d44a152073dbac1fdcceb81f62a8161ee09f861d6cc1251d6b14241d29cf891cf51ab41c92f1f71bcad3701a69146e19cec221191da05119056fde179e9253177f261c168f19c1166078f415c9f8f4155b231b14e4c63813e03d4013d5d67113b0aa6912afea601297dbf812034bf411afeca81134d98b10cf47f7105fae6e100673930f5b4b4d0e5087eb0dac57240c5d09e50c3965cf0b15f2c70b0609310a7c280e0a1fa6d609362f25090539cd072f7f9a0703f3cf0681adb404e2615e040b5797039fa6b502c61e3b0207384501701e9d01203cb5
  | 8, 1 => 0x46a7880d465611ed462e36a1454ab35b451c491b451b37f944a1f912431145a44210a9cf41bedf38416b83fa41579f7d4129e34b40bb73744004bb263fa2db913f3c68383ee651823ea9d6383e8e344a3e70b6583db6d5af3d4090303d0801793b6409d33acd677c3ab9038339d18c613992875d394fb8b4392c4c5d38fa1ff638b59803379bce513758d8c135fd664934ee810e3415ef493380ffa7333debc0326090e231b11721316461b030f8a7682f407caf2ecb0af82e8161812de250752d9c2f0a2d8fa4172d5db3a82cfa0dc62c54b4db2c07c3d52c05ae5b2b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda
  | 8, 2 => 0x619d587e61437d3a612176f460de9ed75ffebdc45fe8db155f9c88fb5f09e6af5ed814615e76f40d5e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965ccd19515c5f392f5c5e68305c09abb45bd7019d5b104e755b03cc9f5aec5f875ad63cb15aa362225a659f515a3189ca5a2ad2705a126cd75a10bfd65a079d6d58afec9556dcfc7456cab36256bc14ea55b56957555817c954faa4b6546fb41b5398c6f2536d36bc5320374052f4ce4052c7434052979231528778155259d3f65214412e51e8ca4851b693ab4fd860234ef8d9b44d60ad1d4b8cf7014b7de2204a80849f48c49ed048812873485d335648262bfc479eb2bf479b573f4747e7a84729fcca
  | 8, 3 => 0x7b71e4607b6994847b4f81ea7a915ed17a4f05177a4a86af79e8677d7947844078dc266778bbf1df78684b4e781bbe8877d546257761408c771805597656ba3b75ae762f73d65445739aba4d736600f4733d97b772ddcc4d72b08f1671d18b37712eded371246430710a5196709007b3700d6a296ffb47d66f7703606ece9a516e9f6f316ddf9bf86ddf391b6d7021b16ccba2d86ca5b7746c7230226c53776b6ba5f3e66ba28d866b70b38d6b6945db6aef6af06ae51d006aad1ab569df908669a020e96990f25068cac9576810f87c66c3c21666a00faf6633c4bb65a3f96a6589e6d0635573576256236e623d59bb61f6fab761da8d7c61c4ca0961aab76f
  | 8, 4 => 0x9856c76d9749932f973ed5bb971d1063971b78fa96bfd52d96207c3895a94f0e9579d74f95244d0693ef512a936e5d7d924c0e4492251e76913ca0a890f3b9b09016997d8fd5b8278fb8059a8f0d1f5a8ebfc4d98eb428be8e51afca8d2ca4e58cf9d90f8cf5db518ca426748ca08ee28bf9ac1f8b46ae338b313f378a80765f8a59084f8a31c0758a2e6d01887fc317873abcfc873a781287229b29869920c38679d8ee863e8dca855fe17684c7ef068494356b84554d61843c13038379858d8335bccb8326c83f82912c5381fd568a81825f1680761e00805cdfa17f4e6f717edfe1557e5546467e439ce07e29b6107dbe67387cc55b347bf5a68f7be22436
  | 8, 5 => 0xbbfe3380baf6b536ba7e2584b9b6b765b8a6039ab816bc4ab7f3667ab7709ca2b7687b7fb6e81122b6b9fdb8b3a73663b38388a0b36f1e86b3294770b2eae545b2c7bb5ab270e6dfb1c7f7b8b1b9b89cb1835a13afdf0f0daf3dcd76adeac070adb40031ac857047ac4113c9aba938e9aba72f48ab8d39dcaaab0016aa8f5ebaa9167427a90a9eb1a8fc6209a7a34756a7451c10a69ea38aa6132c8fa4dddfcfa44f8f04a3bc95ada3a5a005a2dc573ea2856c09a22ad984a1893cd7a1227608a0996627a0580e3aa01ea3699fdffdca9ee876949e7fde839d74f3089d5b548d9d4346a79c702a6a9c5450049b2729919a1ae87b99f3538199563c299953801d
  | 8, 6 => 0xd744e4e4d64c5e49d6416443d4f48d21d4555e61d4289873d3dcceafd3c2bc15d33a43c5d303e22ad2e7ae7fd220727dd18f0176d170931fd157a9bfd134612bd1300d07d08ef8b3cf7e006acee4c0d7ce21b05ace077de0cdfdc547cc498e70cb9ed109cb10881bcaa8a944ca78034cca6f605dca30b375ca247a61c9dc7472c9a9074bc963e4c0c949d226c93813c2c8056c20c74fc98cc749d4ecc712a95cc6160ec4c5c05a0ac4c3a943c44606acc404d970c3a8c66bc397ce49c3031b4ec25b793ec24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c0b1d38bc01f313fbe9151c1bcfc50b1bcfa3e40bceb6dddbcb47917bca76cc7bc99bf6dbc61b383
  | 8, 7 => 0xf4abbd70f498f3c6f39a63bcf2d80fa1f2a17b2cf28e22a6f2301733f1551f9cf0af7675ef463ff4ee573222ee43f5cfee18f3a5ed529dd5ed11c5d7ec628b55eb9a0147eb96dffceb6e52dfea5ac554e9b0e5b2e92179cde8d3dd55e81538b7e7c3012de7a23e5ee6c9add1e6b6c017e65117a9e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e28d7487e231d891e1e9a166e19a597ce1424fc0dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536de1a2cf5dd2676c2dd076f96dc73032bdba8f6f6db9cc1d4da67937eda3bba91d980a4dad92f797bd8bf007fd86244efd76b586dd7575791
  | 8, 8 => 0xff958801ff11ddb5fea82cddfe1aa226fdf39789fd6648a9fcfd74c7fc566e63fc53be82fc32fd15fc1715cdfbd7cab9fbb7c077faea3f8cfa7fc083fa3b72c5f891dd94f88aecd1f8213c27f7c4f1aef7705476f5d284e5f4e5aef1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eabfe9dd5aa83b7faa4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a141b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffccccccffccccccffccccccffccccccfafa0000fafa0000fafa0000fafa0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0fff0ffc0ffc0faf0faf0eac0eac0ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00fff0fff0ccc0ccc0faf0faf0c8c0c8c0ffffffffccccccccffffffffccccccccfff00000fff00000faf00000faf00000ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ff000000ffff0000ff000000fff0fff0fff0fff0faf0faf0faf0faf0
  | 0, 2 => 0xffffffffff00ff00aa00aa00aa00aa00ffff0000ffff0000fafa0000fafa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000fffffffffff00000fff00000fff00000fff00000fa00fa00fa00fa00fa00fa00fa00fa00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffff0000ff000000ffff0000aa000000
  | 0, 3 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ffc0ccc0ffc0ccc0ffc0ccc0ffc0ccc0faf0fff0faf0fff0faf0fff0faf0fff00000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 4 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ffffffffff00ff00ffffffffffcccccc0000000000000000ffffffffccccccccaaaaaaaa00000000ffffffff00000000fafafafa00000000fafafafafafafafafafafafafafafafaff00ff00ff00ff00fa00fa00fa00fa00
  | 0, 5 => 0xff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000fac8fac8fac8fac8fac8fac8fac8fac8ffff000000000000ffff000000000000ffffffffffff0000aaaaaaaaaaaa000033333333333333333333333333333333cccccccccccccccc8888888888888888ffffffff00000000ffffaaaa00000000
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00ffffffffff00000000ffff000000000000ff00cc00ff00cc00ff00cc00ff00cc00aa00aa00ff00ff00aa00aa00ff00ff0000ff00ff00ff00ff55ff55ff55ff55ffffffffffccccccccffffffff00000000ffffffff00000000aaaaaaaa00000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000aaaa0000aaaa0000ffffccccffffcccc0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000f000f000f000f050f050f050f050fffccffccffccffccffccffccffccffccff000000ff000000ff000000ff000000
  | 0, 8 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccffffffff8888888800000000333333335555555577777777faf0faf0fff0fff0faf0faf0fff0fff0cccccccccccccccc0000000000000000fff0fff0ccc0ccc0f0f0f0f0c0c0c0c0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffccccccccaaaaaaaa88888888
  | 0, 9 => 0xfa00fa00ff00ff00fa00fa00ff00ff000000ffff0000ffff0505ffff0505ffffff00ff00ff00ff00aa00aa00ff00ff00ffffffffcccccccceeeeeeeeccccccccffff0000ffff00000000ffff0000ffffffffffffccccccccfafafafac8c8c8c8ffffffffcccccccc0000000000000000fafafafa00000000fafafafa00000000
  | 0, 10 => 0xccccccccccccccccddddddddddddddddffffffffff00ff00ffffffff00000000fafafafafa00fa00fafafafafa00fa00ffff0000ffff0000ffff0000aaaa0000fffa0000fffa0000fafa0000fafa0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00cc00cc00aa00aa00ff00ff00aa00aa00aa00aa00
  | 0, 11 => 0xffffffffffccffcc0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaafffffffffffffffffafafafa0000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffffffffffff0000000000000000cccccccc00000000ccccccccffffffffccccccccfefefefeccccccccffccccccffcccccc0000000000000000
  | 0, 12 => 0xcccccccccccccccccc00cc00cc00cc00ffccffccccccccccaa88aa8888888888ffffffffffffffffffff0000ffff0000ffff0000ffff000000000000000000000000ffffffff00000000ffffffff0000ffffffffffffffffffffffff00000000fafa0000ffff0000fafa0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00
  | 0, 13 => 0xffffffffffff0000ffff0000ffff000088888888cccccccc88888888ccccccccffffffffff00ff000000000000000000cccccccccccccccccccc0000cccc0000ffffffffccccccccff00ff00cc00cc00ff00ff00ff00ff000000000000000000000f000f000f000f000f000f000f000fffffffffffffccccffff0000ffff0000
  | 0, 14 => 0x33333333333333332222222222222222ffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffccccccccffff0000cccc0000ffccccccffccccccaa888888aa888888ccccccccccccccccffffffffffffffffffffffff00000000fafa000000000000ffff00000000ffffffff00000000ffff
  | 0, 15 => 0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00aa00ff00aa00ff00cccccccccccccccccccc8888cccc8888f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000333333330000000033333333ffffccccccccccccffffccccccccccccffffffffccccccccccccccccccccccccffff0000ffff0000fafa000000000000
  | 1, 0 => 0xffffffff0000000000000000ffffffffff00ff00ff00cc00ff00ff00ff00cc00ffffccccffccccccffff0000ff00000055ff55ff00ff00ff55ff55ff00ff00ffffffccccccccccccaaaa888888888888ffffffffffff00000000000000000000ffffffffffff0000ffffffffffff000000000000ffffffff05050505ffffffff
  | 1, 1 => 0xffffffffff00ff00ff00ff00ff00ff00fff0fff0ccc0ccc0fff0fff0ccc0ccc0cccccccccccccccccccccccc88888888cccccccccccccccccc88cc88cc88cc88ff0000ffff0000ffff0000ffff0000ffffccffccffccffcceecceecceecceeccffff0000cccc0000ffff0000cccc0000ffffffffffffcccc0000000000000000
  | 1, 2 => 0xfefefefeccccccccfafafafa00000000ffccffccccccccccff00ff0000000000ffff0000ffff0000ffff0000cccc00000000ffff0000ffffffff0000ffff0000fffffffffffffffffafa0000fafa000033333333333333330000000000000000aaaaaaaaccccccccaaaaaaaaccccccccffffffffff00ff00ffffffffaa00aa00
  | 1, 3 => 0xffffffffffccccccffffffffffccccccffffffffffffffffff00ff00ff00ff00ffffffffccccccccfffffffffffffffffafafffffafafffffafafffffafaffffffffcccc00000000ffffcccc0000000005050505050505050505050505050505aaaaffff00000000aaaaffff00000000cccccccccccccccc5555555555555555
  | 1, 4 => 0xffffffffffffffffaaaaaaaaaaaaaaaafffffafafffffafafffffafafffffafafafafafac8c8c8c8fafafafac8c8c8c8aaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbfffffffffafafafafffffffffafafafa
  | 1, 5 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaafffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffffafafafafafafafafafafafaffffffff00000000ffffffff0000ffffffccffccccccccccffccffccccccccccff00ff00ff00ff00ff55ff55ff55ff55
  | 1, 6 => 0xfffffffffffffffffafafafafafafafaf0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffffffffffffffaaffaaffaaffaafafafafafafafafafafafafa00000000ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffcccccccc
  | 1, 7 => 0xff00ff00ff00ff00ee00ee00ee00ee00f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaa0aaa0aaa0aaa000000000cccccccc0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaa
  | 1, 8 => 0xffff0000ffcc0000ffff0000ffcc0000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffccccffccccccffffccccffcccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 1, 9 => 0xffffffff00000000ffffff0000000000ffffffffffffffffffffffffaaaaaaaa0000ffff00ffffff0000ffff00fffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc05050505ffffffff05050505ffffffffffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 10 => 0xffff0000ffff0000fff00000fff00000000000003333333300000000000000000000ffff0000ff000000ffff0000ff00aaffaaffaaffaaffaaffaaffaaffaafffffffffffff0fff0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff0000ffff0000ff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaafafaaaaafafaaaaa
  | 1, 11 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaafffafffafffafffafafafafafafafafaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ff00ff00ff00ff00ff000000ff0000000f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fffffffff0f0f0f0fafafafaf0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff00000000ffffffff0000ffffffffffffff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 13 => 0xfafafafafafafafafafa0000fafa000000000000ffffffff00000000ffff00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000055550000555555555555555555550000000000000000fafafafafafafafaffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffff00333333003333330033333300333333
  | 1, 14 => 0xfffffcfcccccccccfffffcfcccccccccffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f0fffff0f0fafaf0f0fafaf0f0000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00
  | 1, 15 => 0xffff0000aaaa0000aaaa0000aaaa000000000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa00000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000
  | 2, 0 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffc0000fffc0000fffc0000fffc000000000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccfafafafafffffffffafafafaffffffffffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaa
  | 2, 1 => 0xffffccccffffccccffffccccffffcccc000f000f000f000f0f0f0f0f0f0f0f0ffafafafafafafafafa00fa00fa00fa0000000000000000000505050505050505ffffffffffffccccffffffffffffccccccffccffccccccccccffccffccccccccff000000ff000000ffff0000ffff0000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 2 => 0xff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccffcc0000ffcc0000ffcc0000ffcc0000ffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffff
  | 2, 3 => 0xffffffffcccccccccccccccc00000000ccccccccffffffffffffffffaaaaaaaafffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ff000000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 2, 4 => 0x5050000050500000505000005050000ffffffffccccccccffccffccccccccccfffffafafffffafafafafafafafafafaffffffffff00ff00fff0fff0ff00ff00aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 5 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5333333333333333333003300330033000000fff00000fff00000fff00000fff0003300333333333300330033333333330000333333333333000033333333333333333333333333333333000033330000
  | 2, 6 => 0xffffffffccccccccfcfcfcfcccccccccffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaaffffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f0000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffccccccccccffffffffffffffff0505050505050505
  | 2, 7 => 0xffff0000ffff0000ffff0000ffffffff05050505000000000505050500000000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffff00000000ff00ff0000000000ff00ffffff00ff00ff00ffffff00ff00f0f00000f0f0f0f0f0f00000f0f0f0f0ffffccccffffccccaaaa8888aaaa8888
  | 2, 8 => 0x33333333ffffffffffffffffffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaafffffffffff0fff0000000000000000000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaaffff0000ffff0000ffff0000ffffffffffff
  | 2, 9 => 0xffffccccccccccccffff000000000000f0f0f0f0fff0fff0f0f0f0f0fff0fff00000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000ffffffffffffffffffffffffccccccccaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaff0000aaff0000aaff0000aaff0000
  | 2, 10 => 0x3333333300000000ffffffffccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000f
  | 2, 11 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccfffcfffcccccccccfffcfffccccccccccccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 12 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 13 => 0xfffffffffffffffffa00fa00fa00fa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffff00ffffff00ffffaa00ffffaa00fafafa00fafafa00fafafa00fafafa0000ff00ff00ff00ff00aa00aa00aa00aa00000000000000005555000055550000aa00ff00aa00ff00aa00ff00aa00ff00ffffffffffffffffcccccccccccccccc
  | 2, 14 => 0xffccffccffccffccaa88aa88aa88aa880000ffff0000fffffffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c800ff00ff00ff00ff00ff000000ff0000c0c0ccccc0c0ccccc0c0ccccc0c0ccccfefefefeccccccccfefefefeccccccccaabbaabbaabbaabbaabbaabbaabbaabbffffff00ffffff00aaaaaa00aaaaaa00
  | 2, 15 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffccffccffffffffffccffccfffa0000fffa0000fffa0000fffa0000
  | 3, 0 => 0xffffffffffff0000fffffffffffffff0fff0fff0fff00000000000000000fffff0f0fffff0f0fffff0f0fffff0f000000000000000000000ffff0000ffff000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a000ff00cc00ff00cc00ff00cc00ff00cc
  | 3, 1 => 0xffff0000ffff0000ffff00000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00000000f0f0f0f0c0c0c0c0f0f0f0f000000000fffafffafffafffafffafffafffafffaccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c000000000333333333333333333333333fafa000000000000fafa000000000000
  | 3, 2 => 0xfff0fff000000000fff0fff000000000c0c0c0c0ccccccccc0c0c0c0cccccccc0505ffff0505ffff0505ffff0505ffffffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfffff000000000000aaaa00000000000033303330333033303330333033303330
  | 3, 3 => 0xffff000000000000fffffafafafafafafafa0000000000000000ffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 3, 4 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffccffcc00000000ffccffcc00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 3, 5 => 0xffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000ff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccffffffffccccccccffffffff
  | 3, 6 => 0xff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffffccccffffccccccccccccccccccccf0f0f0f0f0f0f0f0fffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfcf0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 7 => 0xffffffffffffffffff000000ff000000ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 3, 8 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff00000000000000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff0000000000000000003333333333333333
  | 3, 9 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fefefefefefefefefefefefefefefefefffff0f000000000fffff0f000000000
  | 3, 10 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000000000000000000000000000
  | 3, 11 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80f0602c00a0401838140050204c2411002810200800801408030783800a0d0200c0400502030160a002810120800801408070301400a040180802005
  | 6, 0, 0 => 0x101e160a87c00c000200c1e08148018002801854020a0030004e0401804142660009408030400400c000200c1e150c891800040183c2a23003000060f110540200600010260f1084400c000200c40150f80180004018782a190030001a040183c10006000101e1d0087000c000d83c2a1a0c861800040185402170030001e160a80428006
  | 6, 0, 1 => 0xc2a0a1505000c000201c700500801800031b85402190030000615050a428006000d86a150086400c000200c023413001800030383c44010030000803008cc4c0060009c08150082838c001900c1e151880180004018c0020a003000062f17004321860003406150505000c000200c0e2d008018002c07854022b00300008030782054006
  | 6, 0, 2 => 0x10060f2106400c000206c2a0105001800040481c4201003000080f0605402006000101e152007000c00021041e05008018000403848021c0030000803079004c006000101e3f008f800c000205402340e001800360785402191eb0000815008cc380060001006151e02800c000200c7601050018000401804143a00300008031c82002006
  | 6, 0, 3 => 0x1006070900086c001380c2a0105051800040183c9415003000081b07854324960000c1e482380400c000200c1e0805801800040181c24110030008c0307854620060001006151a00086c000200c2a330010d800040183c2a45003000500f0a8047c0060000c1e440085000c0013810060f04005800270200c2a0a21b000060f1105478006
  | 6, 0, 4 => 0xc1e152005000c000203ca6520080180004019442a1924b000061500940280060001026150082800c000193c2a010a0018000303848021400300008032380414006000101e150093800c000185402330a001800030a8049a1400300008030a93014006000101e080600400c000203c2a010c92d80004018b8020a003000080f0b05402006
  | 6, 0, 5 => 0xc1e220a8a400c000185414142d00180004078582a3c0030000801050983800600034060f1105400c000183cb2220a80180004018bc2a1924b00008031005478006020b01e150c800b0e000200c2a5705001800560183c2a1924b000060f1111c020060001006150d02800c000200c0e55008018005407854023100300008070785802006
  | 6, 0, 6 => 0x101e080087000c00079842a010a001800040a828380021b000080305098004360001006600a864bec000200c2a0a00125800270200c1e152f3000060f2e85402186000100608050a800c000200c100a148018000311054025c0030001a04018c0140060016c060f0a80432c000183c4415150018000311054020a0030001a040182014006
  | 6, 0, 7 => 0x10d00f1806400c000200c2a6705001800270200c1001053000080307854cc00600010ca1500828c8c000a804141c0a0018000d0200c4015003000080307854800060001018150082800c00020402a0105001800270183c441500b000060105098280060001006351806400c00078540219318018006201854020a0c300008030a82c14006
  | 6, 0, 8 => 0x102c150082800c000203c2c15148018000d01854681400300006360a8041400600010060f0400086c001b03c2a193210d8000401820160a00300006151a1b828006000c8060f0a864dac001b03c2a6c0c99180004019ac2a193530000803100545400600034080f0b05400c000200c40151480180004018480269003000360f0a86430436
  | 6, 0, 9 => 0x3c44160a80400c00020181e050a801800720200c2a0a003000060f3885402006001c01e150086400c000200c1e302000180003078200214003000061505050004360000c2a341505000c000d83c2a011880180003110802a0100300008160a804b80060001006150516800c00020201801050018000437854020a003000080f0b05454006
  | 6, 0, 10 => 0x10f4030a82800c001380c2a011a0518003607854023e003000080f30854020060001006153c82800c000203cf01500801800040185414770030004e04078582a0160000c1e2e008c400c000203ca615008018ec2c07854320021b8004e04018802a0160001006750082800c00021d01e150c991800040183c2a7300300064030791c32006
  | 6, 0, 11 => 0x3408030384800c00078882a010e001800360303c2a190030001a040185468006000102c200a80400c00138100615050a98000d0200c2a33003000080709848020060009c08030a82852c000200c2a3437001800040a804fc1c003000640401854140060001006153e82800c001383408030a82980004019f0020a00300008030a828f6006
  | 6, 0, 12 => 0xc1e220a80086c000200c1e011d00180004079f0023e003001022c0a804140060001006152017000c000183c2a0140001800030a8d0285a00300008030a90014006000100607090a800c000200c2a34150018000404004141c00300008030a8cc540060001006153602800c000200c2a11050018000401854523300300008030a804327f6
  | 6, 0, 13 => 0xc1e15008650ec0013810060f0a9018000401a186019003000088507854320060001040150087000c0001820020a0a001800040181c0c210030004e040181c240160009c08030a80468c00138100615008cd80004018543e0a003000061500a10280060001006080500086c0023010061505001800040183c2a83003000580f0a86504436
  | 6, 0, 14 => 0x1006200a80086c00480100608008018003201a3c2a190030001a04018284c00600010068e0788400c000191002340a001800040183c601944300008030aa34140060005402340e05000c000200c2a8c05001800044585402190030000803042280200600011120f0a86510c000180468260a00180003078882a1f00300008540a80414006
  | 6, 0, 15 => 0x112a0f0a86492c0002054142a0e0018007213810061505300008030a8d0b4006000102a0a1487000c000183cea011880180004078582a0021b00008940785402196000101e930a804c8c00020242a01050018000401828542600300008030a8280092600010060a1489800c00068102a0a0e001800041a8142a01003000060f0aa4428006
  | 6, 1, 0 => 0x200c1e154c001800040183d2e1500300008031f804140060000c2a340a00086c001280d2c150c80180003100540214003010060f0a864da497
  | 7, 0, 0 => 0x10060f0c8980092700280060f24054020070027c0803078543200700010069e008644c6a7002740803078543200700034080f0c898380070001006070788454007000100615008d0280070001006150d064b8007000101e9c0a8043800700010068f0a80432007000353603078543200700188360f0a804321870000c1e2111054020070009c080307854029a700010060f0a80532007
  | 7, 0, 1 => 0x10060f558540200700010060f240545400700010060f0a9e432007002a8060f0a804320070001006a9078842a00700010060f0aa314e0070001006a80a8054e007000114c0f028540200700010060710804b8007000c8060f0a8640018700010060f52854020070009c08030785402a4700010060f0a8054600700010120f008644c00700010060f00a884c00700010060f0aa84f6007
  | 7, 0, 2 => 0x1006480a804b800700010060f0a80564007000101e1500a8838007000101e19150983800700010060f0a80562007002c008030785432007000101e150c870009270000c1e1500abc28007001c84e040183c3226700010060f0a8055c00700010060f0aa354e00700010060f0a8055a007000113c1500864386a700010060f0aab00043700000060f11054020060009c0803078b802197
  | 7, 0, 3 => 0x10060f0a805700070001006b710054020070000c2a192e050b4007001c84e0407854321c70000008030400414006000101eb600864380070009c08030791c0219700010021913170380070001006b50a8041400700010060f5a05402007000340803078142a007000101e1552070004370001006071c8840200700034080307a9c4c00700010060f108540049700010060f0aacc32007
  | 7, 0, 4 => 0x10060f5f064009270000c1e1500ab02800700010060f538a84c007000100601538284c00700010060f0a8057a00700010060f0aa9c0092700010060f538a44c0070000c1e150c85000bc700010069e0a8054e6a700010060f0a864f600700034080f0aa9c380070009c0813078540219700010060f5d80432ba700188060f170043218700010060f00ae44c00700010f4030785432007
  | 7, 0, 5 => 0x10060f61864f6007000101eb70b0540200700034080318064b800700010060f0a86504437000101e1500ae438007000118409078543200700010060f008658200700034080307854325f7000101e1500b0038007000101e210a870004370009c080317854021970020408030a804140070001006155f8054e00700010060f0285454007000101e3f008643800700010120f0a8054e007
  | 7, 0, 6 => 0x3408c70785432007000101e15538a838007000102a015382838007000118c38008644c007001c84e040183c2aa7700010ca0f0a80432827000118a0f0a80432647000101e15538a43800700010060f62054020070001006050a804b80070009c0803078543419700188060f10854021870003c2a01520702800700010060f0b0540200700188060f238043218700010060153898b8007
  | 7, 0, 7 => 0x34c40307854321870001006cc0a8041400700010120f0a8640043700010060f0aa880043700010060f0a805960070001006150c9700049700188062f0a804321870001184030785432007000102a01539703800700010060f1f8054e00700011940f0a8043200700324c403078540219700010069e0a864d44370009c08030383c42017000100635008644c00700010061500b20b8007
  | 7, 0, 8 => 0x1006d10a8054e0070009c080f008644c1c700094640307854320070001006191317000437000106a15008643800700034060f0c8982800700010060f68054020070009c0803079202a01700010060f498540200700188060f0a8683218700010ca0f10854026470033c060f0a804320070003c421500870280070033808030a80414007002046c0f0a80432007000101e15008659a007
  | 7, 0, 9 => 0xc1e150c8500092700010060f18064f60070009c08030a804140070003408034305432007000118c380a8054e0070003408650785432647000102a192e07000437000101e1500865aa0070000d3c1500864286a7000341e150c87028007000100621100540200700034080307855a800700188060f0a864541870009c060f0a864285a700010060f698043200700011a41500864b8007
  | 7, 0, 10 => 0x10061553828004370009c1a040183c6019700010060f00865b20070000c6c0f108540200700034080307b603200700011ae0f0a804320070001006350a8054e00700010060f0a86400d6700010060f008284c00700188061500864b818700010060f0aae40043700010061500ae468007000241e1500864280070000c1e1500a8828007000101e3000864380070000c1e191509828007
  | 7, 0, 11 => 0x10de0f108540200700010de0f23804320070001006da1f8043200700010ca0f0a864546470009c08035483c2a1970003c2a19150702800700010060f040054e00700010060f5d84432007001c84e030785432147000000803100540200600010060f0ab50540070009c0803078142a017000a0060f0a8054e0070009c0803078054e267000101e210b054020070000c02191317028007
  | 7, 0, 12 => 0x5402192e070280070000c1e3f00864280070003406360785432007000118c380a8640043700010060f6f0540200700010060f180054e0070009c08dd0183c2a197000101e381f80432007000340803078482a007000101e151e0643800700010061500865b86a70001006155397000437000101e3b008643800700034060f0aa9c28007000101e15008283800700010060f0a865b6007
  | 7, 0, 13 => 0x10060f0a805ca00700010060f0a805c800700010060f2e8540200700010060f0a805c600700094080309054020070000c1e1500865c4007000340803078543288700010061533864b800700000080f0b054020060009c080307854324970009406e1008644c0070000c1e210a8500043700010060f0a805c000700010060f0a805be00700010ca1500864b86470009c080f0a8054e1c7
  | 7, 0, 14 => 0x10060f0a8f14e0070000c6c0f0a8645400700010060f1d8054e00700095c2150086438007001c80803078842a00700010060f090545400700010060f0a865d00070000c1e15538a8280070000c2a0153828280070009c0803078644c43700010ca350a8043200700034080307b9c3200700010060f730540200700010360f008644c0070000c1e15538a42800700034086f0785432007
  | 7, 0, 15 => 0xc1e1500865dc0070000c6a15008642800700010de0f0a864540070000c6c1500864b800700318701500864280070009c080f0a8643843700010060f00865da007000101eb70a8043800700010060f0a805d80070009c080307bac2a0170000c2a01539702800700010ca0f0a804323d700010060f750543200700010060f0aba4320070001006070305432007000000615008d028006
  | 7, 1, 0 => 0x10060f00a904c007000001a04018541400600010060f0a8280043700010060f0a805e600700010060f79054020070018808030a804140070001006150c970b40070009c060f008644c1470009406e10a8054e00700010068f108540200700010068f238043200700010060f00865e20070000de015008642800700010de1500864b800700010060f778540200700034080310854b8007
  | 7, 1, 1 => 0x1006210a8a8b800700011f00f0a8043200700010060f5591c0200700010060f10854f200700010060f239e4320070001006a80a805440070000c1e3000864280070009c08030785402d4700011ee0307854320070009c0803078554e4370000c2a192e05000437000340803078547c007003d80636078543200700010360f0a8054e007000101e1500a6838007003d41e1500865e8007
  | 7, 1, 2 => 0x9406e10a8640043700010060f0a8f852007000101e2e00864380070001006380a844320070000008030a82854006001c808030a864b800700010060f0a805fc00700010060f0a805fa00700010060f0a805f8007000101e1500865f60070000008030a8285200600010068e07854320070009c080307854ce197003e81e1500865f200700034080347854320070009c1e150086438147
  | 7, 1, 3 => 0x20b01e380a8640043800010060f5b8540043700010360f0a864004370000c1e151e064280070000c1f030a804280070000c1e3b00864280070000c1e15008282800700010060f109480200700034080307a942a007001880803078543249700012040f0a8043200700010060f0a8f854007000100615008f814007000100615008660200700010060f800540200700010060f0a805fe007
  | 7, 1, 4 => 0x10060f0a8061000700010060f238060e007000120c0f0a8043200700010062f008644c0070009c06360785402197000100606078842a00700010060f4e05402007000101e47008643800700010060f10854f60070009c0803078482a017000120a0f0a80432007000100615008f8b800700010f403078842a0070009c060f0a8054e14700010068f0a8645400700010060f0ac1032007
  | 7, 1, 5 => 0x10060f0a80618007000105e15008643800700010060f0aa6800437000c80803078842a0070009c080307854325a70009c086f07854021970042c0889078543200700010060f0a9314e00700010060f0a80542007000112a0f0a804320070009c1a040183c42157000340803079483200700010060f170054e00700010060f0ac283200700010060f0a864da43700012120f0a80432007
  | 7, 1, 6 => 0x3408030a8041400700010060f2906454007000101e150d0643800700010120f0a80432007000101e050a8040064700010060f238054e0070009c060f0a86428437000340803078560e0070000c1eb70a80428007000121e0f028540200700010062c0a804140070006c1e1500864280070001006153c864b800700010060f0a8045600700010060f008661c00700010060f8685402007
  | 7, 1, 7 => 0x10f4030a864b8007000340803078562200700010060f0ac1c5400700010062f0a8054e00700010060f0a93062007000101e1500866200070009c080310854025c7001c84e040183c2a197000100e0f108043800700188de0f0a8043218700010060f040540200700010260f0a8054e0070042c0803078c03200700010060f0aa90004370009c0803078842a2a700010061500ac4b8007
  | 7, 1, 8 => 0x9c1a0401854325c700010060f5b8543e007000121f1407854320070009c080307854023e700010061500c1cb800700010260f0a8443200700010060f2386400437001946c0f0a80432647000101e480a8043800700010060f0a8694e007000004e0401854020a60001006150c970f600700010060f0a864011370000c1e1913050b40070000c1e1500a682800700010060f0a80624007
  | 7, 1, 9 => 0x10060f0ac445400700012360f0a804320070009c080307c68021970000c1e2e0086428007000c808030a864b800700010060f0ac64320070009c08034785402197000123015008662e0070003c2a190e050b40070000c1e158b0642800700010060f0a95d4e0070000c1e158a8642800700010260f0a86400437000100607108480200700010060f61804320070000c1e1500a9028007
  | 7, 1, 10 => 0x34080307854620070000d8a0f0a804321870001006da1085402007004880803078543200700010060f0a806420070001006a9078644c0070000008030a8046800600010060f900043200700010069e0a8041400700010062f0a864004370000008030a804660060000c1e15008663e1870000c1e150c8523c0070000c1e1500c7428007002744e040183c2a19700034080307c7032007
  | 7, 1, 11 => 0x188068f0a8043218700010060f92854020070009d60040183c2a1970000c1e1553850b400700010060f0c89800497000101e050a80438007000100607078842200700204580f1085402007000101e0153898380070000c1e4700864280070001007240a8043200700010060f0a8064600700034080f180643800700000080303848020060009c08030a864545c70009c080307854f2197
  | 7, 1, 12 => 0x9c080307948021970000c1e220a8054e00700010060f0a8665000700010060f0a8c454007000100615008c414007000121e030a8041400700010060f4b054320070003408036d0543200700010060f0a8c452007000000803078548000600010060f0a8064e007001bc6c0f0a80432007000100607078840043700010072607854320070004c1e15008642800700011520f0a86438007
  | 7, 1, 13 => 0x10060f0a866580070003408030ab50b80070009c087a0183c2a19700188060f0a9e43218700010060f2405400437002041a2c0785432007000101e15008665600700034060f0a8642800700010060f0a86654007000101e150c870004970200c0e0f0a8640049800010060f0a866520070000c5e15008642800700010061536064b8007000100615008280064700010061508864b8007
  | 7, 1, 14 => 0x10060800a9c1400700010060f96854020070001006da0a864540070006c1e1500864001870001006a9078554e0070009c0803078540307700034060f0aae42800700010d00f0a80432007000101e1913070004370009c08030303c2a1970000c1e150d064280070009c080307854327b70000c1e155c9b828007000100615008c4b8007000340803078c14e00700010580f0a8047c007
  | 7, 1, 15 => 0x9412e10a8043200700338060f0a8046200700010060f8185402007000d81e150086400647004bc092e078540219700010060f0a8649264700010060f0aa9c004970043c6c0f0a804320070001006156a0a8b80070009c64040183c2a19700204580f0a864540070000c0e0f10804280070200c701500864006d800010069e0a804326d700188060f008644c18700034080307855c8007
  | 7, 2, 0 => 0x3c0219130702800700010061500b7cb800700010060f00b504c00700010060f0086664007001bc580f0a8043200700188060f0a8060e18700010060f0285400437000126203078543200700010060f53898004370009c0803078540311700010060f0a806600070001012070a804320070000c1e155c8a82800700204581500864b8007001881e1500864381870000c1e480a80428007
  | 7, 2, 1 => 0x9c080307854d81970009c08030785422197000101e1500b503800700010de8f0a80432007000101e1553870004370000c1f390086428007004d008030a8041400700010061500b94b800700010060f0a8067000700010060f9b85432007000126c0f0a804320070000c2a015c9702800700010060f168540200700010060f0a8066a007004d0060f998043200700010ca0f008644c647
  | 7, 2, 2 => 0xc1e01538982800700010061500828280070009c0803078540231700010073d0a8054e007000101e38028540200700034060f180642800700010060f0a80678007000101e15338643800700094073b0a80432007000105806078543200700010060f0a804800070003408030785558007000127415008643800700010360f0a8043200700188060f0a8054e1870001006150082838007
  | 7, 2, 3 => 0x10ca0f0a8054e64700010de0f008644c00700010060f0a8068400700010060f0aab0540070003c2a015387028007001c8080307c6832007000101e1500d0438007000101e1500866800070000c6c0f008644c00700034080f0aa90380070000d520f0a864280070001006351d80432007000127e0f0a8043200700010de0f0a9e4320070000c1e050a8042800700010060f0a8067c007
  | 7, 2, 4 => 0x34080f10854380070009c08030a805a85c70000c1e1913050004370009d022c078540219700010061500ab0b8007000101e15520a83800700010060f0a8043344700010060f0a80686007000d81e15008643800700010060f0a99d4e00700188060f0a8643043700010060f300c03200719010060f0a864004980000c1e150c85000497000101e120a804380070009c08036d05402197
  | 7, 2, 5 => 0x9c060f0a8057214700010de0f0a8060e0070000c1e1500d2428007000102a01521703800700010060f0a8069000700010120f108540200712810060f0a86400498000101e150c870b400700010060f10854009270051c0803078543200700010060f0ab900049700010060f0a8640146700010060707adc020070001006200a8054e00700010069e10854026a7000101e1500d1438007
  | 7, 2, 6 => 0x10ca030a804140070003408034f054326a7001c84e040183c421570000c1e1500d30280070052c060f0a804320070000c6c0f0a8054e00700010ca0f0a864c84370003c2a190e050004370052808030785432497001c80803078644c00700010060f0ab500043700010060f0a8063a00700010ca0f0a9b032647000340803078554200706810060f0a864006d80003408950785432007
  | 7, 2, 7 => 0x10060f0aa9cb400700010060f008f84c00700188060f0a804620070000c1e480a80400187001c8080f0a8643800700010de0f0a8054e0070000c1f4e0086428007000100607078053400700010060f2380432007000000803008284c00600010068f0a9e4320070003408090785432007000340803078554400700010060f0a8069a007000101e160a8054e007000101e210a8a838007
  | 7, 2, 8 => 0x101e1500d483800700000081500828380060000c6c0f0a9b0320070001006070a8041400700010069e0a864546a7000101f5100864380070000c1e15538500043700010068f008644c00700012a00f0a8043200700010061585064b800700010cada0a80432647000100615450041400700010074f07854320070003408030c898b80070001006bb0a804140070001042150097038007
  | 7, 2, 9 => 0x340803078fc3200700010060f5b8547800700010060f0aae4dc0070009c0803ab03c2a19700010701500866aa0070000c1e1500866a9537001941e1500864286470000c6c0f0a86400437000101e15008f83800700010120f0a8645400700010060f0aa8854007000100615008294400700010060f0a8a5440070000c1e1500b502800700010060f0a95d4400700010060f0905400437
  | 7, 2, 10 => 0x24008030a80414007000340803078557200700010de0f0a864004370009c08030785402ac700010121500864b800700010061500a88b800700010061915098b8007000111e15008643800700010060f3c8644c0070001006150c970009270001006080a80414007001c80803078554e00700010060f0a866ae007000101e1500a64380070000c1e1533864280070003408150c97038007
  | 7, 2, 11 => 0x10060f0ad6032007000d81e380a804320070000c1e120a80428007000102a191517038007000101e153c86438007001c84e0401854325c700010063510854020070000c6cda0a804320070009c080f0a805481c70000c1e225d854020070003408030aa9c1400700010060f3a8054e0070001006150082800187000118c38108540200700034080307b0c3200700010068f0a8060e007
  | 7, 2, 12 => 0x1006210a9700043700010060f0c898f600700034060f1085428007000100615538285200700010075b0a8043200700010063f00864b8007000101e150c872b400700010f403078644c00700010068f0a8054e0070003408c61c05432007000100759078543200700010060f0aae454007020b00e380a80432008020b01e1500864003d80003408030aa9cb800700010060f0a9e60e007
  | 7, 2, 13 => 0x8030a8280043600010060f10804d20070009c1a040183c32267000100615538a4b800700010060f0aa9cee00700010060f2a854020070009c080f10854021c700010060f00c1c4c007000101e52008643800700578060f0a8043200700010061500ae4b80070003408031a85432007001bc1e150086428007000100606078644c007005740803ae054021970001006155382854007
  | 7, 2, 14 => 0x10075f0a80432007000100c0f0a864380070000c1e15008d028007000118c380a864540070000c1e155c850b4007000c80803078644c007000101e150c870f600700010060f0a8f800437000000803078200200600011ec0307854320070009c090907854021970000c580f0a80462007000100674078543200700010f40f0a86438007000100615538a8b800700010060f0a9e54e007
  | 7, 2, 15 => 0x10060f290054e0070003408680785432007001c8060f0a8642800700010060f00c444c0070000c1e1500d90280070001007630a8043200700010060f0ad88320070009c1a0407854321c700010068f0a8640043700012c2030a80414007000118c030a80414007000100615b00041400700010ca0f0a80558647000101e1500c1c3800700010ca0f0a8047c0070000c1e210a8a828007
  | 7, 3, 0 => 0x10360f170043200700010060f0a806d400700011ba03078543200700010060f0a8059000700010f403078554e007000101e1500da438007000100615b4004140070009c08090785402197000c8080f0a864380070000c421500970280070009c080307864542670000ece0f0a80432007000100607079200200700010060f0a806cc0070009c0803078543292700010060f0a806ca007
  | 7, 3, 1 => 0xb01e1500864008270003406150c970280070009406e110854020070009c080f0a864541c700010060fb60540200700010061500a9ed60070000c1e15008f828007000340803078ec3200700010060f0a864004970003408030785414007000101e1500c4438007000100606078554e00700010060f3e0054e0070009c0803008644c5c7000000615008282800600010060f0aa9cf6007
  | 7, 3, 2 => 0x10060f008c44c0070009408030a804140070009c081500864b81c70009c0803078fc0219700010060f0a806e0007000c80803078554e007000340803078666400700010060f0a8640058700010063000864b800700010060fb7854020070000d1e15008642800700010060f0a9f54e00700010060f0a804325f700010060fb70043200700012da030a804140070009c1a040183c2aa77
  | 7, 3, 3 => 0x1006070781402007000101e153606438007000118e0f0a8043200700010060f0a82854007000101e1508864380070009c08030785402b9700010060f0a80692007000101e15b98643800700011a40f0a8043200700010060f0a8285200700010060fb90842a00700010060f0a806e20070009c0803078842a43700010060f290640043700010060f110540200700010360f1085402007
  | 7, 3, 4 => 0x10060f0ac1c0043700010060f0a864926a700010060f0a80698007000101e15008c438007000121e8907854320070009c0803078554e2a70009c08030a8054e0a70000c2a1915170280070000c1e153c86428007005d808650785402197000941a0370854320070009c0803078554e29700010060fba8540200700010060f0ada03249700010060f758540200700010061500866e8007
  | 7, 3, 5 => 0x5e40803300543200700010360f0a868320070001006205d8540200700012f00f10854020070009c08030a8054e5c700010069e0a99c326a7000340803078548000700034080307adc2a00700034081b078543200700010060f0a806ee0070001006151e064b800700010ca060785432007001d8580f0a8043200700010063b00864b80070001006da008644c00700010362f0a80432007
  | 7, 3, 6 => 0x10060f6f1480200700010061500a9c6600700011b41500864380070001006071c084020070001006390a80414007000121e03078c0320070009c060f108540214700010060f0a9b14e00700010060f0a806f60070009406e10a8645400700010060f0a8454e0070000c1e5200864280070001006016a098b800700010077a07884020070009c08c61c0540219700204580f008644c007
  | 7, 3, 7 => 0x101e165d85402007005fc580f0a804320070000c1e150c850f600700010060f5b854540070001006b70a8041400700010060f0a806fc007004d06403078543200700010360f0a8645400700010060f0ac440043700204f42c07854320070000c1e015c8982800700010060f5b8545200700010060fbe80432007001e8060f0a864280070009c08031a8540219700010060f0a866f8007
  | 7, 3, 8 => 0x3c2a015c8702800700010060fb91202a0073b010060f0a864004380009c08030a864b84370001006b70a804b80070009c1a030785432147000100615008670000700012c20f0a8047c00700010361500864b800700010060f180640049700010ca0f1f804326470000c1e1500c1c2800700010073a0a80432007000102a016a170380070000c0c0f0a864280070003408030785534007
  | 7, 3, 9 => 0x2041e15008670e00700010060f5d8043386700010062f170043200700010060f1091c02007000130a030a804140070003408032885432007000101e150086708647000101e1500867060070001006da0a8054e0070000dc21500867040070003408030785548007000c8060f0a864280070009c0803078c00219700010060f0aa9c8000700010060f0a8070200700010d00f0a86400497
  | 7, 3, 10 => 0xc6c0f0a804320070009c060f0a86454147000c8080307e30320070000c1e1500c442800700010060f0a8c40043700010078b090540200700010060f296283200700204580f0a8054e00700010060f0a8671200700010060f0a80682007000100641078840200700010060f0a8a93400706810060f0a8640186800010060fc4054020070200c1e150c860d4438000340803078b832007
  | 7, 3, 11 => 0x1006da0a9b03200700010060f0a8068a0070003408030791c3200700010060f0a8043288700010062f10854020070000c6c0f1f804320070009c0803078547819700010060f0aa90540070009c0803078ec02197001180803078554e0070009c080307854020a7000101e15008671e00700010061500a68b800700010060f0ae3800927000100615008671a0070000c1eb71105402007
  | 7, 3, 12 => 0x10062e00864b800700010060f0ae483200700010061500d20b80070000c1e1536064280070000c1e15088642800700010061500a90b800700010261500864006a700034081307854320070001058350a804320070001006da0a8640043700010060f00ab04c00700034ac03078543200700010de0f0a804320070009c061500864b814700010060f0a8072200700010060f0a86720007
  | 7, 3, 13 => 0x9407970a8043200700010060f0a87d4e0070000c1e15cb06428007000101e1500ab0380070009408130a8043200700010060f0a8072a00700010060f23864540070009c4a03708540219700034080317854320070000c1e15008c4280070001006156a1700043700010060f0aae4b4007000101e01520983800700204580f0a8640043700010060f0ae50320070001007930a80432007
  | 7, 3, 14 => 0x204080f028540200700010060f0a8073800700010060f35854320070001336380a8043200700010f40307e683200700010064700864b80070000f321500867300070009c080307adc2a017001c8080307854320070009c081b078540219700010260f0a8645400700010060f0a806c80070000c1e155c85000437000100e1307884020070000c2a015c8d02800700010062f0a86832007
  | 7, 3, 15 => 0x101e15008674da570000c1e210a850b40070003407a4078543200700010060f0a807460070068b4203078540219700010060f0a8074000700010060f0a806a4007000b01e15008673e00700010060fa88043200700010062f0a8645400700010261500864b800700010060710804006a70003408030383c420070000db415008642800700010060f5b854039e700034060f0ae7432007
  | 7, 4, 0 => 0x940803038840200700010a80f0a8054e007000340803079202a00700010060fd380432007000101e158206438007001c84e040183e341970000c2a016a17028007
  | 8, 0, 0 => 0x3408031603c2a19004000080f0a804321c7c802000040183c2a01d5864010000183c2a010c9702800800010060f0a80433aa004000080307cec2a010c802000000200c2a191517000e0000010060f0a9e432007000340803078842a0100400009850183c2a015380200004018b01e210a804010001280c1e15008642800800010060f0a80433a900400008030785750010c802000000200d1e150086400e000200c1e1500866a8008
  | 8, 0, 1 => 0x9cc4040183c2a010cc00102031603c2a010c802000000200c1e1500c1c00e000200c580f0a864540080000008030303c2a1900380009ad0183c2a010c802000000200c1e150c9ec00e0039010060f0a8043200800010060f0a804338400400000043d00c1e150c801c00031c83c2a010c8500100002614060f0a86400438000004e040183c421500b80000040183ca4010c801c000401eb01e15008640100002194060f1f80432008
  | 8, 0, 2 => 0x3408034f03c2a190040000803078540219348020000013810060f0a86454e000200c0e0f5d804320080000008030785403110038030a030785402190a0020000407ec02a010c870010000200c1e15008674c0080003408030a804325c00400008030785402190020a0000019010060f0a86400e000200c581500864b800800010069e078842a010040000803078540219006be000001383408030785432e000200c1e15008675c008
  | 8, 0, 3 => 0x34080307854320032400000040183c2a0118801c002702684060f0a80433000068121e03078543200800010069e07854322a00400102040183c0219130020007213810060f0a8640100012810069e0a80432008001d8080307854021900400364040183c2a010c8020000013810061500864b8e000200c1e153c8043200800010060f108540200324003620d0200c1e150c802000048780c1e210a804010000200d3c1500864006a8
  | 8, 0, 4 => 0x10060f5d8547819004000000401b682a010c801c00040183c2a0152070010000200d6a0f0a8054e0080009c08031603c2a010cc00008030303c2a010c8020000d0200c1e150c800930009789c0803078540219800010060f0a804327b0040000803c583c4215008020017f0200c1e150086401000408101e15008643800800010f40307854021900400009180785402190e0020000401a782a010c970010000200c1e15d980432008
  | 8, 0, 5 => 0x9c08030780432260040000803078540219da802000040183c2a010ced0010000200c1e210a8043800800000060f0a8057214003800080f6605402190e002000270200e5c0f0a8043300040810060f0a8054e00800010061500864b80032400000040185402d42e001c00048780c2a010c9700100000204580f0a804320070009408090785402190040004e0d0200c1e1500866000040183c2a1915000c9000d1010060f0a80432008
  | 8, 0, 6 => 0x1006090785402190040019c040183c2a0153802000270200d3c0f0a804330000200c1e150086401b780009c080f0a804321c00400102040183c2a190010e000040183d981500a9c0100006810060f0a86438008000136c030785402190040000803038e02a010c802000040183c2a010c8007b0009a0340803078543200800010060f5baec2a01004000060f0a80432147a0020000401de81e1500864010000200c1e210a80428008
  | 8, 0, 7 => 0x8030785402ac003800080307b8442150080200004019041e1500864010009a010061500864b800800010060f238540219004002940d0200c1e150c802000040183c2a1915070010000200d8a0f0a80432008005e4080307854021900400008030785774010c802001340200c1e150c8a8010000200c1fb90a8043200800010060f0a804331f00400370040183c2a010c8020000d0200c1e150c8500100040810ca0f0a80432008
  | 8, 0, 8 => 0x101e15df004321c004000080307ef42a010c802001bc0200c1e150086401000dd810060f0a8043200800034080307b842a1900400008650183c421500802000040185402192e05001000000101e1500a903800700204060f0a804321400400008030a804325c0e0020015d0200c1e15008640100013810060f0a8043264800010060f0a86454140040004e040183c2a0153802000040183c2a010ce7c01000138121e030785402198
  | 8, 0, 9 => 0x34080307aec2a1900400008034483c2a010c802000040183c2a010c800db0000201c260f0a8043200800010060fdf8540219004000080307b842a19150020000006810060f0c89800e000200c1e381085402008000118c031c05402190040000004078842a010e001c00620200c1e010c898010000183d981500864280080003408650183c2a1900400008034f03c2a670c802000250200dc215008640100013810060f0a86400438
  | 8, 0, 10 => 0x80907854021900380000040183c2a0151001c00000200c1e191509800e0000010060f0a864009270009e68040183c2a010cc000082c07854021900192000040183c421500800310000200c1e470086400188000340803078e02a19004000000401a782a010c9a9c00043280c1e150c8a80100000034080f0a864380070001006070a80432003540001a040181c1e150c80200004878b01e150086401000310101e150086438008
  | 8, 0, 11 => 0x10060f0accc02190040004e040183c2a010c852000003909c08030785432e0085810060f0a8043200800324080307854021900400000040180432262e001c00250200c701500864010001281006070a804320080001007c1078540219004000080307aec2a1915002000270200c1e15008643900002194061500864b80080009c060f0a80432140040000803078540219e0002000040183c2a010cbe4010000200c2a010c97354008
  | 8, 0, 12 => 0x101e15008643917004000080307854322a00062000040183c2a010cf080100000010060f0a80572007000000803078842a0021b8000803078540219aa802000030785402190a002a7000000102a010c970380070001006070a804325c004000000d0200c1e1553801c000401aec2a010c970010000200c1e380a864540080003408030785432000c4000c4040183c2a0153802000000203c2a191507000e000200c0e0f0a86454008
  | 8, 0, 13 => 0x9c080307b842a010cc0001a040183c021913002000560200c1e1500864010000200c2a010c9700018800010060f0a80433c400400008030785402a71f002000040183c2a010cbd00100031010060f0a86400438000118c03078842a01004000080307ec02a010c802000040181c721500864010000200c580f008644c008000000803078554e2a00380000040185402a705001c0004e180c1e15008640100000010060f0aa9c52007
  | 8, 0, 14 => 0x4e040183c02191338004e043280c1e15008660000d0203c2a010c870010000001006350a8043200700034080307854327b0040000803078842a01001aa0000d02318060f0a864010000000c1e210a8042800700010061b078540219004000082c0785402190e002008031601c1e150086401200000118c380a8043200700010060f10856d0010040000803cb83c2a010c802000043d00c580f0a8640100000010061500a9cb8007
  | 8, 0, 15 => 0x10071807854021900400000270203c2a010c871c00270200c0e0f0a804330003909c0803078540219800010062c0785402a700400008c60183c2a19150020000d0200c1e150c800d50000001006150c97000437000001a03078543214003800080307854039d0c802000040183c2a010ce1c0100013810060f5d85402198000940803078842a01004000c4030785402190a0020000d0200c1e15b4064010000200c1e150086401c58
  | 8, 1, 0 => 0x9c08030785402190c400008030785432142d0020000401856d0010c9700100000010060f0a8041400700010060f0a8645400354000000307854322a0a001c00044d80c1e15008640100001e641e150086428008000941a040183c2a190040000803078842a012e002000040183f8c15008640100002318061500864b800800010069e0780432260040001a040183c2a01538020000401e901e15008640100013810060f1c05402198
  | 8, 1, 1 => 0x9408030a804325c00400364270200c1e15008660017906810060f0a8640100013810060fae0540219800010060f008644c0032400008034783c2a010c802000040183d6e210a804010000271c060f0a8043200800094080307854322a004000090f0183c0219130020000d0200c1e150c970010000200c580f0a86400438000004e040183c2a0153b80000030a804325c0a001c0004018e41e210a80401000022781e150086438008
  | 8, 1, 2 => 0x10060f0a8043382004000062c0785402190a002000040183c421500a68010000009c0803078543243700010580f1c054021900400000040183d6e1500801c00000206c1e150086400e000200c1fc9108540200800010060f0a864545c004000080f0a804321c001920000401a781e1500a9c0100002720060f0a80432008000121e0f0a804321c0040001a04018e41e150c802000001280dc2150086400e000200c260f0a80432008
  | 8, 1, 3 => 0x9c080307856d0010cc00000040183c2a014d001c01a213810060f0a804330000200d3c0f0a8640043800730080307854021900400008031c85402192e002000040183c2a0153800c9000068130a03078543200800010060f0a8054e31004000090f0183c2a01538020002702318060f0a804330000200c1e15e58043200800034060f0a804321400400008030a804325c006de00004e500c1e1500864010003280c6c0f0a80432008
  | 8, 1, 4 => 0x10060f0a864006421c00008030780432260a0020002712810060f0a804330009a0101e1500864380080003408034483c2a1900400008030785402190061a000620200c1e1500864310000200c1e010c89838008000130a0307854322a004000080f0a804321c00696000000200c1e1500a9000e0013810060f0a804326a8000004e030785402190a38000803e683c2a010c802000040183c2a010c802a70003100c1e150086400188
  | 8, 1, 5 => 0x3e8080f0a804321c00400268040183c2a01538020010b06810060f0a8640100000010260f0a804320070000c1fcf0a80432140040004e040183c2a010c972000040785402190e0500100000010060f238043200700010de0f0a80432000c40000803078577c010c802000048780c720f0a8640100002738060f0a8043200800010ca0f0a8043200324000069e0785402190a00200004879941e15008640100002614061500864b8008
  | 8, 1, 6 => 0x8030383c42010038000803cc83c2a010c802000031603c2a010c80031000ae89c08030785402198000100636078540219004000080307884901500802000040183c2a0153850010000200c1e520a8043200800010060f7080432260040004e04018e41e1500866000040183c2a0153870010000200c1e1500865b80080000c1e150086428003240000004018bc2a010c801c010f0183c2a010c850010000200c1e150086401d08
  | 8, 1, 7 => 0x60f0a864285a0038000803078e0021913002000000203c02191307000e000200c1e150c8500043800010ca0f0a804321c00400140040183c42150080200004e880c1e15008640100000010060f240540200700010068f0a80432000c40004e04c280c1e1500866000040183c2a190e000870007a80c1e150086428008004d0080307854320021c000080f7085402190e00200004cd80c1e15008640100002194060f008644c008
  | 8, 1, 8 => 0x10ca030785402193240000803078043226000620012f0200c1e15008640100002194060f0a8054e0080000c1e1500864381400400008030785402ac0019200004078e02a010c870010000201c1e150086438008004d0060f0a8043214004000080307854f21900062000810200c1e210a804010000203d7615008643800800010060f108142a0100400009a10183c2a010c802000040183dc21500a9c010000200c2a010c97384008
  | 8, 1, 9 => 0x10060f0a8060e000c400000040785402a70e001c00040181c1e1500a9c010000200c1e150086400ba8000101e150086438000c400009d30183c2a010c80200004078540219d3070010000200c1ee10a8640043800010060f5d85402a7004000000401aa41e150c801c01d20200c1e15008640100000010060f0285402007002041a040183c2a1900400000040183c02a713001c00030785402190a66001000000340803078c032007
  | 8, 1, 10 => 0x10060f0a8054e000c4000080307aec2a190010e000810200c2a010c970010000183c2ba80086428008000000803078644c0021b8001a040183d98150c80200003078540219aa0500100002194060f0a8640043800204080307854322a00400008030785402a7510020000401f501e15008640100000010060f0a8640049700010ca0307854d81900400008a60183c4215008020000401cb81e1500864010000200c1e380a8054e008
  | 8, 1, 11 => 0x6c4080307854021900400000620183c2a010c861c00043283c7015008640100031010360f0a8043200800010060f1c054320021c000086501b682a010c802000000203c2a190e00086e000200c0e0f0a8640043800010060f108540200cf400008c60183c021913002001760200c1e1500864010000183dc21500864280080001006070785422190040000803ea83c2a010c802000270200c1e210a80401000021bc060f0a80432008
  | 8, 1, 12 => 0x1e1500864381400380006070785402190a002000000200c1e1500b5000e000203c2b680086438008000000803078554e0021b8001a040183c60010c802000040183c2a1900060870000183d7615008642800800010060fe785402190040000803078043226001aa0000401b302a010c970010000000c1e010c89828007000118c0f0a804321c0040004e0d0200c1e150c802000040183ed0010c898010003280c1e150086428008
  | 8, 1, 13 => 0x9d02040183c2a010cc000c4040183c5c010c802000250203c2a010c870010000200c1e1500864004980009c08030a804325c0040001a040183cc0150c80200004b080c1e1500a9c0100002318060f0a8054e00800010060f0ad8002a7004000080307884241500802000270200c1e150c8a8010000203c2a010c870006a8000000865078540219323800060f1c05402190a002000250200c1e010c898010000200d520f0a80432008
  | 8, 1, 14 => 0x100639078043226004000c4040183c421500802000040785402192e070010000000c6c0f0a8043200700010071407854021900400008030785402a7001aa000000200c1e120a80400e000000c1e1500a9c280070200c1e15008640018354800080307f602a010c802000047a80c1e1500864010000183c2a010c8500018800010060f0ada002a700400009d70183c2a010c802000040183c021913170010000200c1e150086401d68
  | 8, 1, 15 => 0x803078842a2a00380008030785402a72e002000040183c2a19001a887000ec810060f0a8043200800034c4040183c2a1900400000030785432140010dc00620200c5e150086401000020e41e15008643800800010060f0a8054e0a0040004e040183d98150086600000021bc1e150086400e000200c1e150086401a580009408030785402a7004000090f018d42a010c8020000006810060f1085400e0002318060f0a86400438
  | 8, 2, 0 => 0x121e03078ec021900400268040183d76010c802000000001006150082800c000200c1e1500ae4280080000c1e15b4004321400400009850785402190e002000fa0200c1e1500864010000200c720f0a8054e00800188080307854322a0040004a040183c2a190010e000000200c42150097000e0040810580f0a8043200800000e4040183c2a190038018c030785402190a00200004ed00c1e15008640100031010060f0a86832008
  | 8, 2, 1 => 0xd0200c2a192e001c00040183c2a192e000870000183c2a010c850006a80018808030a804325c00400000040183c2a011f001c00040183d6e1500a9c01000a5010060f0a80432008
  | 9, 0, 0 => 0x200c1e1500864b800812810060f0a804320080200c1e1500864006a80000c1e1500864280070200c1e15b40043200802318060f0a8043200800010060f0a8640043700010060f0a8054e0070200c1e1500864001880200c1e380a80432008000101e1500864380070200c0e0f0a804320080200c1ebb0a8043200800010060f008644c00702194060f0a804320080200c1ee10a80432008
  | 9, 0, 1 => 0x200c1e1500864006480243c060f0a804320080200d3c0f0a804320080009c0803078540219706810060f0a804320080200c580f0a8043200800010061500864b800700010060f0a86454007000340803078543200731010060f0a8043200800010060f108540200713810060f0a804320080200c1ecc0a8043200840810060f0a8043200802614060f0a804320080200c720f0a80432008
  | 9, 0, 2 => 0x200c1e1500864280080200c1e1500864380089a010060f0a80432008
  | 10, 0, 0 => 0x10060f0a80432007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00ffff00fc00fffffc3ffffff03f00000fcffe0f0e3c33ffff3fff8c000000039c0000003ff6fc00000000000ffffffffffc000000ffff000000ffff0000003ffffc00000fff0000000ffdbfc3f36f3b03f00000fce3e0f0e3c33c38f3fffffffffff00000000000000000
  | 0, 1 => 0xfff000fc00fffc003fff03c00000000000000ffdbfc3c30f3b03f00000fcfffffffffffc38f3ffc0000000000000000003ff6fc000000000000000f0c3c03c30f3b0000fff0000000ccd80033360280000000000ffff0000003fff000fc00ffff000000ffdbfc3ff6ffb
  | 0, 2 => 0xfff0000000ccd8003336028ffff000000039c0000003ff6fc0fc00fc0f000000ff03fc3fc0ff3ffffffffff00000000003fffffffc00000000fc000000003ffffc00000ff80000000ffd8003ff60380000000000e000f0e3c03c38f3f0000000000ffff0000003336000
  | 0, 3 => 0x3f00000fc0380f0c3c23c30f3b0000000000fc00f0e3c03ffff3ffc00ffff000000fffffc3ff6fff0000ffffff0000ffffffc00003fffff000000ffff000000000000003f00000fce3e0f0e3c30000000e38ce38ce2039cccdb32b336caa000000000000000000000000000
  | 0, 4 => 0xfffffffffffffffff03ff03f0ffffff00fc03c03f00c0000fff000ffffffffffffff03c03f00000fc0000000000000000003f00000fc039cccdb3280000000000000000039cffdbfe8000000ff8cff8fe2039cffdbfebff6ffb0000fff0000000ffd8003ff6038
  | 0, 5 => 0xfff000fc00fffc000000000fc00fc0f000000ff03fc00000000380ff80e00380ffdbc23ff6f3b0000000000ffff0000000000000ffff000000039cccdb32b336c80fc0fffff031c1f0f1c3cc3c70c003f00000fc0380c0c3023030c2a0000000000ffffccdb328000000
  | 0, 6 => 0xffff000ffffc00fffc000000fc30000000000ffff00000000000000000000000fc00f0e0003fff03c0000fff0000000ccd8003fff03cffff000fffffff3327ffccc9fd703f00000fcffffffffffc0000000000000000039cccdb32800000000000000000000ff03fc3c00f33
  | 0, 7 => 0xfc00fc0f0000000000003fc0fc0ffff000000039c0000003336c80ffff0000fc0000000000000000003f00000fc0000f003c03c00f33fc000000000000f003c03fc0ff303ff0000ffffff002403c00900403f0fff0fcffe0ffffc33ffff3f0000000000fc000000003fff000
  | 0, 8 => 0xfc00fc0f000000ff03fc3fc0ff303f00000fcfffffffffff030c2afc0fffff03fc633324cd4fcf3d5fc00ffff000000ffdbfc3ffffff03f00000fc0000000000000000000000000000000ff03fc3c00f33fc00fc0f00fc00ff03fc3fffff303f00000fc039cccdb32b030c2a
  | 0, 9 => 0xfff0000000ffd8003fff03c0000fffffffc63ffffffc00903f0000fff0000000ccd8003fff03c03f00000fce3fcfcfbf3bc38f3fffff0000000000ffffffc00003f03f00000fc039cffdbfebc30f3b03f00000fc000000000000000000000000000039cffdbfe8000000
  | 0, 10 => 0x3f00000fcffe3f3e7cf7cf9f7f0000fff000ffffffffffc0000000000ff8000039cffdbfebff6038ffff000000ffff0000003336c80ff8c000000039c0000003ff6fc0fc00ffff000000ff03fc3fc0ff30000fff000fc00fffc003c3803c0000fff0000000ccd8003336028
  | 0, 11 => 0x3f0fff0fc0000000000000000003f00000fc039cccdb32b336caaffffffffff039cffdbfe8000000ffff000fff03ff0003ffc000fc3ffffffffffffffffffffc00000003f00000fc00000000003c38f3f03f00000fce3fcfffbffbc38f3f03f00000fc00000000000000000
  | 0, 12 => 0x3f00000fce000f0e0003c3803c03f00000fc0380ccdb023030c2affffffffffffff0000003ffffc0ffff00000000000000000000000ffff0000000000fffffffffffc0ffffffffffffffffffffc000000ffff000000039c0000003ffffc00000000000fc00fffc003c3803c
  | 0, 13 => 0xffff000000ffff0000003ffffc003f00000fc0380c0c3023c38f3f0000fff0000000000000000000003f00000fce3e00000003c38f0003f00000fcfc00fffc003c3803c0000fff0000000000000000000003ff0000ff03ff000003c000000ffff0000fcffff0000003ffffc0
  | 0, 14 => 0xfc0fffff03001c0c183083060800000000000ffffffffffffff000fc00fc0f000000ff03fc3300ca203f00000fcffff0000003c38f0003f00000fc0380c0c3023336c2a03f00000fcfffffffffffffffff0000000000039c00000000000000000ffffffffff000000000003f
  | 0, 15 => 0xfff00003ff0003ffc000fc30000fff0000000fffc00333603c03f00000fce3e0c0c3023c38f2afc00fc0f000000cc03303fc0fe2fc0fffff03000000000003c70c003f00000fcfffff0e3c33c38f3f03f00000fce3e0f0e3c33c38f3fffff000000039c0000000000000
  | 1, 0 => 0x3ffffff0000000000fc00fffc003fff03c03f00000fcffff0000003fff000ffff000fffffff3327ffc000fc303f00000fc039cc0c3023030c2affff00000000000000000000000ffff000000fffffffffffffffc0fffffffffffc630024017ffffff
  | 1, 1 => 0xfff000fc00fffc003fff03c0000000000fc00fffffc3c38f3f03f00000fce3e0f0e3c33030c2a03f00000fce380f0e3023c38c3e0000000ffffc000003ffffff00303f0fff0fce3e0fcfbc33f3ef3f03f0000000ffff0000003c38f00ffff0000fc00000000000000000
  | 1, 2 => 0x3f00000fc039cffdbfe800000003f00000fcfc00fffc000000000ffff000000ffff0000003c38f000000ffffffffff0000003ffffc0ffffffffff039c0000003ff6fc0fc0fffff030000000000000000003f00000fc039cccdb32bc38f3f0000fff000fffffffffff336028
  | 1, 3 => 0x3f00000fcfffffffffffffff3ffffffffffffc00fffc003fff03c03f00000fcfffffffffffffffffff8cffffff039cfffffffff6fff0000000000fffff0e3c30000000007300701dfc6300240140090040000000000039cffffffc00000003f00000fcfc633324cd4cc9355
  | 1, 4 => 0xffffffffff039cccdb32b336caaffffff8fe2ffffffdbfebfffffb03800000e0039cffdbfebc30f3be38cffffff039cfffffff336cbfffffff8fe2039cccdb32b336caa0000000000fc633324cd4cc9355ff8fffffe3039cccdb32b3f7ceaff8cff8fe2fffffffffffff6ffb
  | 1, 5 => 0xe38cfffce2039cccdb32bfffcbeff8cffffe2039cccdb32b336caae3ffe3fcff039cccdb32b33fcaeffffe38ce2039cccdb32b336caaff8cff8fe2039cffdbfebff6ffb0000000000ffffffffffc00003f03f00000fcffe0ffffc33c38f3f0000fff000fc63fffccd7fff37d
  | 1, 6 => 0xffffffffff039cffdbfebff6ffbfc00ffff000000fffffc3fc0fffffffffffffff9cffff32bfffcbeff8cff8fe2039cffdbfe800000003f00000fce3e0f0e3c33ffffff0000000000039cccdb328000000000000000003ffccdbffc00000003f00000fcfffffffffffc38f3f
  | 1, 7 => 0xfff000e000fcf8003f3e03cfc0fffff030000ff03fc3fc0ff3fc00ffff000000ccdb303336caa03f00000fc00000000000000000ffffffffff0000ff03fc3fc0ff3fc00fc0f0000000000000000000ffffffffff039cccdb32bfffffffffffffce2039cccdb32b336caa
  | 1, 8 => 0x3f0000000ffff0000003ffff00fffffff000fffffffc003fffffcffffffffffffff0000000000000ff8c000000039cffdbfebff6fc0fc0fffff030000ff03fc3fc7ff303f00000fcfffff0e3c33ffff3f03ff03f0ffffff00fc03c000000e38cfffce2039cffff32b336cbe
  | 1, 9 => 0xfffffffc000000000fffffffffffffffffffff336caaffffffffff0000ffffffc000ffffff0fc0ffce3e0ffe3ff3ff8ffffffffffffffc630024017ffffffffff000fffffff0000003ffffc3fffffffffffffffffffffffffffffffe38fff039cccdb32b336caa
  | 1, 10 => 0xffff000000fc000000003ffffc0fc0fffff03000000000000000000000fff0000000ffffffc00003cffffe38fff03ffccdbfff336febfc00ffff000000ff03fc3fc0ff3ffff000fffffff0000003ffffc00000fff000fc00ccd8003fff028ffffe38ce2039cccdb32bff6fea
  | 1, 11 => 0xffffe38ce203ffccdb32b336feaff8cffffe2039cffdbfebff6ffb03f00000fcfffff0e3c33ffffff000000000003ff0003ffc000fc3fc0fffff0300000f003c03c00c00000fff000fc000000003fff00003ff03f0ffffff000000003f0000000fc00000000ff03fc3fc0f33
  | 1, 12 => 0xfc00fc0f000000ff03fc3c00f33fc00fc0f00039cffdbfebfc0ff3e38ce38ce203ffccdbfff336caae3fce38cfe039cccdb32b336caaffffffffff039cfffffffffffffffffffffff0000fffffffffffff0000000000fc00fffc000000000ff8cff8fe2039cccdb32b336caa
  | 1, 13 => 0xff8cff8fe2039c0000003ff6fc0ffffffffff00000000003ffffc003ff0000fcffff00e003003f00c00001c731dfc633324cd4cc93550000000000039cffdbfebff6ffb03f00000fcfc000000003fff00003f00000fce3e0fffffffc38f3ffc0fffff03001f0f1c3cc0000c0
  | 1, 14 => 0x3f00000fcffffffe3ff3c38f3f03f00000fcfffff0e3c33c38f3fffffffffffffff0000003ffffffffff00000000000000003ffffc0e38ce38ce203ffccdbfff336febfffffc0f00039cff03fc3ff6ff303ff03f0ffffff00fc03c03f00c0000fff000fc000000003fff03c
  | 1, 15 => 0xe38c000000039c0000003336c801c731c731dfc633324cd4cc9355e3fcfffcfe039cccdb32b336caafffffffffffc633324cd7ffffff0000ffffff0000ffffffc00003f0000ffffffffffffffffc00003f00000000000000ffffffc000000fc00000000ffff0000003ffffc0
  | 2, 0 => 0xe38ce38ce2039cccdb32b336caafff0000000ffe00000003ffffc0ffff000000ffff0000003ffffc003f00000fce3e0fffffffc38f3fffffffffff039cffdbfebffffffffff000000ffff0000003fc0fc0ffff000fff03ff0003ffc000fc3e38ce38ce2039cffdbfeb336caa
  | 2, 1 => 0xffff0000fcfffff0e3c33ffffff03ff0000ffffff00fc03c03f00cff8cff8fe20000ffd8003ff60380000000000fc630024014009004ffff0000fcfffffffffffffffff03f00000fce3fff0e3fffc38f3f0000000000ffff0000003ffffc0e38ce3fcff039cccff33f336cae
  | 2, 2 => 0xfff0000000fffc00000003c03f00000fce000f0e0003c38f3f03f00000fce3e00000003c38f3f03f0000000ffe00000003ffff0003f00000fc00000000000000000e38cfffce2039cccdb32b336caae38cfffce2039cccdb32b336caa0000ffffff0000ffffffc00003f
  | 2, 3 => 0x3ffffff03f00000fc00000000003c38f3fffffffffff039cccdb32bfffffffc000000000000ff03fc3fc0ff3ffff000000ffff0000003fff00000000000000000ff03fc3fc0ff303f00000fce3fff0e3fffc38fff0000fffffffc00ffffffffff03f
  | 2, 4 => 0x73000000fc63000000000900003f00000fcffe0ffffc33c38f3fffffff8fe2039cffdbfebff6ffb0000fff000fc00fffffc3fff03ce38ce38fff039cccdbfff336cabfc0fffff03ffffffffffc000000e38ce38ce2039cfffffff336cbffc00fc0f000000ff03fc3fc0ff3
  | 2, 5 => 0xffff000000fffffffffffffffff0000000000ffff0000003ffffc0fc00fc0f00fc63ff27fd7fc9ff7fc0fffff031c000f1c0003c70000000ffff000000fffffc000003ffc0fffff03001f00003cc3c70c0fc0fffff0300000f1c3cc3c70c0fc0fffff031c1f00000003c70c0
  | 2, 6 => 0x3f00000fce3e0ffe3ff3c38f3f0000000000ffff0000000000000e3ffe38cff03ffccdb33f336caafc00fc0f00ffffffffffffc0ff300000000000000ff03fc000000003f00000fcffff00fc03c03800c03f00000fcffffffffc33c38f3ffffffffffffc630024014009004
  | 2, 7 => 0xffff000000ffff0000003ffffff0000000000fc6300240140000000000fff000fc00fffc0033360280000fff000039cccdb32b3360280000000000fc00fffc0000000000000fff000fc00ffffffffff03cfc00fc0f0000000000003fc0ff3ffff0000fc039cc0c3023336caa
  | 2, 8 => 0xfc0fffff03fffffffffffffffff03f00000fc00000000000000000e38cffffff039cccdb32b336caafc00ffff00000000000000000000000000000fc633324cd4000000fc00fc0f00039cccdb32b300ca2ffffffffff039cfffffff336cbf0000ffffff0000fffffffffffff
  | 2, 9 => 0x3f00000fcffff0000000000000fc00ffff000000ff03fc3ffffff0000fffffffc63ffffffccc937fffff000000039c0000003ffffc00000000000ffffff03fc0000000fffffffffffffffffffffc38f3fffffe38ce2039cccdb32bffffeaffff00000003ff0000003336fc0
  | 2, 10 => 0xfc0fffff0300000000003ffffff03f00000fcffe0ffffc33ffff3f0000000fff00000003ffc000003ffffffffff00000000003ffffffffffffffff00000000000000000e38ce38ce2039cfffffff336caafc00fc0f000000ffffffffc0ff3ffff0000ffffff000003fffffc0
  | 2, 11 => 0xfff000fc00fffc003ffffff0000000000fffff0e3c300000000000fff000fffffffffffffffff0000000000fc00fffc003fff03c0000fff000fc00ffffffffff03f03f00000fc0000f0e3c3000003f03f00000fcffe0ffffff3c38f3f03f00000fcfffff0ffc3fc3ff3f
  | 2, 12 => 0xfc00fffffc0000000e38cffffff039cccdb32b336cbfe38ce38ce2039cccdb32b336caaffffffffff039cccdb32b336caa0000ffff03fc00fffc3cffff03c03f00000fc0000ff03fc3c00f33ffffffffffffffccdb32bffffeaffffffffffe3fcfcfbf3bf3efbf
  | 2, 13 => 0xffffffffff0000ffd8003ff6038fc00fc0f000000ff03fc3fffffffffffff000ffffccd8003ffffe8ff8cff8000039cffd8003ff6ff8ffff000fff039c0003328000c820000000000fc630000000cc93400000fff0000000fffc00333603cffffffffffe3e0f0e3c33c38f3f
  | 2, 14 => 0x3f0fff0fc0380ccdb023336c2a0000fffffffffffffffffffffffff8c0000e0039cf0c3c23ff6ffbffff000fff03ff0000000000fc000000000fc0000f0e3c33c00f3f03f00000fce3fcfffbffbc38f3fff8fe38fe3039fccdb3ef336ceafffffff000039cccd8003336ca8
  | 2, 15 => 0xffff000000ffffffffffc000000e38ce38ce2039cccdb32bfffffffc00fc0f000000ffffffffc0ffffc0fffff031c1f0f1c3cc000000ffffe38ce2039cccdb32b336caafc00fc0f00fc00fffffc3fc0ff303f0fff0fcfffffffffffffff3fff8c000000ff9c0000003ffffc0
  | 3, 0 => 0xffffffffff0000ffffffffffffffc00ffff0000000000000000000fffffc0f00ffffff03fc3fffff300000000000000ffffffc00003f03ffffffff03ffffffffc00003fffff000fff00000000000000fc3fffffc0f00039ccc03303336ca2ffff0000fc03ff0003c30000fc3
  | 3, 1 => 0xffffff0000ffffffc000000ff8fffffe3039cccdb32b336caaffff000fff03ff0003ffc00000000000000000000ff03fc0000000ff8cffffe2ff9cfffffebffffff00000000000000f003c03c00f33fc0fffff031c1f0f1c3cc3c70c00000000000039c0000000000000
  | 3, 2 => 0xfc00fffffc000000003f00000fc0000f003c03c38f3f0073fffffffc63ffffffc00903f03f00000fce3e0f0e3c33c38f3f0000fff000fc00fffc003fff03c03ff0000ffe3fff0e3c3fc38f3f0000000000039c0000000000000fc00ffff001c000f1c3c03c70c0
  | 3, 3 => 0xffffff0000000000000003fff8cff8fe2000000000000000000000000000e3e0f0e3c30000000ffffe38fff039cccdb32b336feb0000fff000fffffffc003fff03c00000000000000f003c03c00f33fffffffffffc00fffc003ffffff0000fff00000000000003fff03c
  | 3, 4 => 0xfc00ffff030000ff1ffcffc0ff3ffffffffff0000ffffffc00003f0000ffffff000000000000000000000000000ffe0ffffc30000000ffffe38cfe039cccdb32b336caa0000000000fffffffffffffffff0000000000ffffffffffc000000e38cffffe3039ccfdf3ef336caa
  | 3, 5 => 0x3f0fff0fc0000000000000000003ff03f0ff0000000000003f00cfffffff0fcffffffffc33fffffffff0fffffcffe0ffffff3ffffffffff000000e3e00000003c38f00000000000003ff0003ffc0000000000ffff0300000f1c3cc000000ffffffffffe3e0f0e3c33ffffff
  | 3, 6 => 0xffff000fff00000000000000000ffff000000fffffffc003ffffc0000003f0ff000000fc03c00000c0000000000ffff00fc03c03f00cffff0000fce3e0f0e3c33c38f3ffc00fc0f00ffffffffffffffffffff0fc0ffcfffffffffffff8ffffc00ffffff0000ffffffffc0fff
  | 3, 7 => 0xfffffffffffc000000003fff00003f0ffffffe3e0fffffffc38f3ffffffffffffc00fffc000000000ffffffffffffffffffffffc0ff3ffffffffffffffffffffffff03cffff00000000000000003fc0fc0ffff000000fc000000003fff000fc00ffff00fffffffffffffffff
  | 3, 8 => 0xfffffffffffffff0e3c33ffffffffffffffffe3e0ffe3ff3ff8ffffffffff00000000000000000000fc0f000f03001f00003cc0000c0fffffc0ffcffffffe3ff3ffffffffff00000003ff0000000000fc0fffffff000fc00fffc003fff03c00000000001c1f0f1c3cc3c70c0
  | 3, 9 => 0xffffffffff0000ff03fc3ffffffffffffff00fffffffffc3ffffffffffffffffffe0ffffc33ffff3ffffffff000ffffffffffffffffc03f0fff0fce3e0f0e3c33c38f3ffffffff000ffff0000003ffffc0fffcff8ffee3fcfffbffbffefff0000000000ffffff03fc0000000
  | 3, 10 => 0xfc00fc0f00ffffff03fc3fc0ff3fffffc0f0000000000000000000fc00000000ffff0000003fc0fc0fffffffffffc00fffffc3ffffff0000000000fffffffc000000000fffffffffffffffffffffffffc0ffffffffffffffff03fc3fffff3000000000000000000000000000
  | 3, 11 => 0xfffffffffffffffffc003fffffcfffffc0f00ffffffffffffffff3fffffc0f000000ff03fc3fc0ff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdb5ffff6cfdadfffffc3ffffff6ff56db5fcffe8f5ebc33ffff3fff9c4900006fbd5549543ff6fc0924a924a93ffffffffffd5525c0ffff492000ffff5549543ffffc0fdb5ffff6cfdadfffffc3ffffff27f02495fce3e0f0e3c33c38f3fffffffffff9252aab6abeaada3f
  | 0, 1 => 0x4925fff048fd08fffc003fff03cb5b0b6df6cfdadfffffc3d7afffb7fab6dffffffffffffffd7affffdb5492000fdad5549543ffffc025b024956ce1a0f0e3c03c38f3f4925fff048b508eefc003bbf03cdb6f492000ffff5549543fff5c0fdb5ffff6cfdadfffffc3ffffff
  | 0, 2 => 0xdb6ffffadbb75aeefeabfbbf03cffff492000ffff5549543ffffc0fc90fc0f2448a5ff03fc3fc0ff36db56db56c00000000002aada3ffdb5492000fdad5549543ffffc04904ff80406d08ffd8003ff603825b024956ce1a0f0e3c03c38f3fdb6f492000ffff5549543fff5c0
  | 0, 3 => 0x27f02495fce3e0f0e3c33c38f3f6db56db56cfda8f5ebc03ffff3ffd94ffdf6c6dadfffffc3ff6fff0000b6dfff0000aab6abc00003fffff492000ffff5549543ffffc027f02495fce3e0f0e3c33c38f3fe38ce38ce2279cccdb32b336caa924a924a939252aab6abc000000
  | 0, 4 => 0x6dad55495415525c0036f03f0dbb75a00fc03c03f00cdb6ffffadbffffffffffffff5fcffffffffff9252aab6abeaada3fb7fab6dfffb7deeeffbbf93aebf924a924a93ffffffffffd5525c0ff9cff8fe66fbdffdbfebff6ffb4925fff048fd08fffc003fff03c
  | 0, 5 => 0x4925fff048fd08fffc003fff03cfc90fc0f2448a5ff03fc3fc0ff36f94ff85e46fa8ffdbc23ff6f3b924a000000ffff55495415525c0ffffdb6a93b7deeeffbbfbbfe80d80fdb6a031c1f0f1c3cc3c70c027f02495fca3c0e0e3833838e3f924a924a93ffffffffffd5525c0
  | 0, 6 => 0x2490924524fd08fffc001552a03924a924a93ffffffffffd5525c049256db048fd08f5e8003fff03c4925efb0482508ccd8003bbf03cb6da000fb74af71103ffc440fc3b7fab6dffffffffffffffd7afff924a924a93b7deeeffbbd112480b490b40f2448a5ff03fc3d40ff3
  | 0, 7 => 0xfc90fc0f2448a5ff03fc3fc0ff3ffff492000b7de4449103bbfe80ffff6db5fc9252a0a2832aada3f27f02495fcc2e0f0a3c33c28f3ffc906c052448a5f503d43fc0ff3024a0000930252000003c0000006ff5fff5fcffe8ffffc33ffff3f4925492000fd085548003fff000
  | 0, 8 => 0xfedafe4fb7daf7ffb7ffffc0ff3b7fab6dffffffffffffffd7afff4805492000482111004406c5140fdb5ffbf6c6dadffdbfc3ffffff27f02495fc8240a0a2832828a3fb5b0b6df6cd8a5ffb7fc3d68ffffdb5fd2f24fdadff4bfc3fffff3b7fab6dfffb7deeeffbbf93aebf
  | 0, 9 => 0x4925ffb0486d08ffd8003fff03c0000b6dfff0000aab6abc00003f4925fff048b508eefc003bbf03cb7fab6dffff7fefefffbfd3afbfffff49200092520000002aada00b7fab6dffffffffffffffd7afffb7fab6dfff9252aab6abe828a3f9208920a826fbdffdbfe95525c0
  | 0, 10 => 0x27f02495fcebe1f1e3c73c78f7fdb6ffffadbffffffffffffff5fcdb0cff8ac26fbdffdbfebff65f8ffff492000ffff5549543ffffc0ffbd492000ffbd5549543ffffc0fdb5ffff6cd8a5ffb7fc3fedfff4925fff048fd08fffc003fff03c4925efb0482508ccd8003bbf03c
  | 0, 11 => 0xffffffffff9252aab6abeaada3f27f02495fca7cce4eb93393aebffffffffffffffffffffffffffffb6da000fb702f70003ffc000fc36db56db56c6dad5549543ffffff25b024956c00000000002828a3fb7fab6dffffffffffffffd7afff6ff56db5fc9240a0a2832aada3f
  | 0, 12 => 0x27f02495fce340f0e2833c38a3f27f0b6d5fcb7c8eeff83393ae3ffffffffffffffffffffffffffffffff49200092520000002aada006db5db6a930000aab6abeaada00fffffffffffffffffffffffffffffbd4920006fbd5549543ffffc00120b6d048fd08fffc003d7a03c
  | 0, 13 => 0xffffdb6a93fffffffffffffffc027b02495ec2380c0c3023838e3fdb6ffffadb9252aab6abeaad03c27f02495fce3e0f0e3c33c38f3fb7fab6dfffff5afffeabfd7aa3f4925fff0489000aab4002aad03c024a0000930252000003c000000fffffffffffffffffffffffffff
  | 0, 14 => 0xd80fdb6a03141e0e1c38c387080db6fdb6a93ffffffffffffff5c0fc90fc0f2448a5ff03fc3fc0ff3b7fab6dffffffffffffffd7afff6ff56db5fcb7c8e4eb833bbfe3f27f02495fcefedf5ebd73d7afff924a924a93ffffffffffd5525c0924a24956cffff55495415525ff
  | 0, 15 => 0x4925fff04890a5aab5542aad5fc4925fff048b508eefc003bbf03c27f02495fce3e0f0e3c33c38f3ffc90fc0f2448a5ff03fc3fc0ff3480549200000000000000285000b7fa2495fcfffff5ebd73d7afffb7fab6dffff3f2faf7ebfc38f3fffff492000ffff5549543ffffc0
  | 1, 0 => 0x924a924a939252aab6abc0000004925fff048fd08fffc003fff03cffff6db5fcfffff5ebd73ffffffb6da104fb7daf73327ffc440fc3b7fa2495fcb7dee4eb93393aebfffffdb6a939252aab6abeaada00ffffdb6a93fffffffffffffffc06db56db56c00000000002aada3f
  | 1, 1 => 0xdb6ffffadbff5afffeabffff03cb5b0b6df6cfdadfffffc3d7afff27f02495fce3e0f0e3c33c38f3f27f02495fce3c0f0e3833c38e3f4925492fb7fd08554aabffff0036ff5fff5fcf7e8feffc33fbff3fb7fa000000ffff5549543d7afc0ffffffffff9252aab6abeaada3f
  | 1, 2 => 0xb7f8b69ffeeffdfffbffbd7afff27f0b6d5fcff48fffe833d7aa3fffff492000ffff5549543ffffc00000b6dfff6dadffffffd5525fffffffffffffffffffffffffffffd80fdb6a0310120a1428c285000a7b8a69dee279cccdb32b93aebfdb6ffffadbffffffffffffff5fc
  | 1, 3 => 0xfffffffffffffffffffffffffffffffffffffff5afffeabffffa3fb7fab6dffffffffffffffd7afffff9cffdfff6fbdfffffffff6fff924a000090fffff5ebd715525c00063007019904200240140090048208924a93279ceeffbbd11248027f02495fcca61b1a2c72c68b7f
  | 1, 4 => 0xffffffffffb7deeeffbbfbbfebfffffffafe6ffffffdbfebfffffbb798b68fe66fbdffdbfebd72ffbe38cf7dfff279ceeffbbf336cbfffffffafe6b7deeedbbabbbfebb000000000048211100440440140eb8debace2279cccdb32b3b7caaffdeffcff7fffffffffffff6ffb
  | 1, 5 => 0xebadefbcea279cccdb32bbbfcbeffbdffffeeb79ceeffbabbbfebfe3ade3bcea279cccdb32b33fcaeffffebace2b7deccdb32bbbfeaaffdeffcff7fffffffffffff6ffb924a924a93ffffffffffd5525c027f0b6d5fcffe8ffffc33d7af3f4925fff048fd29fffc443fff17c
  | 1, 6 => 0xffffffffffffffffffffffffffffc90fedf6c48a5ffb7fc3fc0fffffffffffffffdeffffbbffffebfff9cff8fe66fbdffdbfebff6ffb27f02495fce3e0f0e3c33c38f3f924a820882b7deccdb329112480924a820a9327ffccdbffd1125c027f02495fcefedf5ebd73d7afff
  | 1, 7 => 0x4925fff048f508fefc003fbf03cfc9fff6f2758b7ff17fcffc5ff3fdb5ffff6cb58ceeffb83bbfebf25b024956c00000000002828a3fffffffffffdaf7ffb7ffffedffffedafe4fb79252aab6abea80a33efbdefbdee279cccdb32bbbfebffffffffceab7deeeff32bbbfebe
  | 1, 8 => 0xffff492000ffff5549543ffffc0fffffff048fffffffd543fffffcfffffffffffffffffffffffffffff9cdb0a826fbdffdbfebff6fc0fc95fd2f2448a5ff03fc3fc5ff3ffff6db5fcfffff5ebd73ffffff036f03f0dbb75a00fc03c03f00ce38cf7dcea279ceeff32b336cbe
  | 1, 9 => 0x924a924a93ffffffffffd5525c0fffffffffffffffffffffffffff2490b6dfff0000aab6abc000a3ffff0fc9ffcebe5ffe3ff3ff8fff6df76df57d90420024016aada3fffff492524ffff5549543ffffc36db56db56c6dad5549543fffffff7dee38ff727deccdbbbf336eab
  | 1, 10 => 0xffff492000ffff5549543ffffc04805492000000000000002850000000b6dadb0000aab6abc00003cf7dee38ff727ffccdbfff336febffffffffffdaf7ffb7ffffedfffffff492fb7ffff554bfffffffc34925fff048fd08fffc003fff03cffffebace2ffffdddb76bffffea
  | 1, 11 => 0xf7dee38ce227ffccdb76b336feaffbdffffeeffbdfffffebffffff27f02495fcefedf5ebd73d7afff000000000000a500015400005c0d80fdb6a0318170f143cc3c50c04925fff048fd08fffc003fff03c036f03f0dbb75a00fc03c03f00cfc90fc0f2448a5ff03fc3fc0ff3
  | 1, 12 => 0xfc90fc0f2448a5ff03fc3fc0ff3fedafe4fb7ffffffffffffd2ff3f3cee38ef327ffccdbfff336deaf7fef7dfffb7deeeffbbfb3eebfefbdffffff279ceeffbbfbbfebf6db56db56c00000000002aada3f0000924000fd08fffc001552000ffdeffcff7b7deeeffbbfbb6ebb
  | 1, 13 => 0xff9cff8fe66fbdffdbfebff6ffb6db56db56c00000000002aada3f036f01b0d8b75a00e803003f00c000014531d48213324cd444015500000000006dad55495415525c06ff56db5fcff48f5ea833fffa3f27f02495fce3e0f0e3c33c38f3f900a924a0300170a143cc0000c0
  | 1, 14 => 0xb7fab49ffcffffffebff3d7afffb7fab6dffffffffffffffd7afffffff6db56cffff5549543ffffff6db549200000000000002aada00e38ce38ce227bdccdb76b336deafffffd2f24ffffff4bfc3fffff3012501b0482508004800003f00c49256db048fd085548003fff03c
  | 1, 15 => 0xf3ce410000b7de4449103336c800c310c310c48211100440cc9355effdfffdfeb7dceeffb3bbbfebf6db56db56c48211100442eedb7f000024956c0000000000000003f924ab6dfffffffffffffd5525ff0000924a930000aab6abc000000ffff492000ffff5549543ffffc0
  | 2, 0 => 0xf3cef3cef3b7deeeffbbf336caafff5492000ffed5549543ffffc06db54920006dad5549543ffffc027f0b6dfffe3e0faf7ebfc38f3fffbdffbfee6fbdffdbfebffffffffff492000ffff5549543ffffc0249000052400a50001540000fc3f3cef3cef3fffffffffff776dea
  | 2, 1 => 0xffff6db5fcfffff5ebd73ffffff024a000093275a004803c012000ff9cff8fe66f18ffdaaabff6a3b000000000000000000000000000fffffffffffffffffffffffffffb7fa249fffe3f7f0e3fffc38fff4925492000fdad5549543fff5c0e38ce3dcfb279cccff33f336cae
  | 2, 2 => 0xb6d0480000aab400000003c25b024956ce100f0e0003c38a3f27f024956ce3e05041403c38f3f6ff5492000ffe85549403ffff00b7fa2495fc9252a0a2832828a3ffbeffffefbb7deeeffbbfbbfcbeebadfffceab79ceeff32bbbfcbe924ab6dfff9252aab6abc00003f
  | 2, 3 => 0x27f02495fc8240a0a2832828a3fffffffffffb7deeeffbbfbbfebffc90fc0f2448a5ff03fc3fc0ff3ffff492000ffff5549543ffffc0249024052448a5f503d43d40ff327f02495fce3e5f0e3d73c38fff4925fffffffd08fffeabffff03f
  | 2, 4 => 0x6300200090420000000009000b7fab6dffffffaffffebfd7af3fffffffafe6ffffffdbfebfffffbdb6ffffadbffffffffffffff5fce38ce38ff7279cccdbbbf336cabda4fdb6a93ffffffffffd7d75c0e38ce38ce2279cccdb32b336caafedafc0f24daf7ff03fc3fc0ff3
  | 2, 5 => 0xffff492000ffff5549543ffffc000000000006dad55495415525c0fc90fc0f2448a5ff03fc3fc0ff3d80fdb6a031c1a0f1c28c3c70000000b6df6c0000aab6a8000003fd80f492a03001700003cc2850c04805db6a0300000a1428c285000d80fdb6a031c1f0f1c3cc3c70c0
  | 2, 6 => 0xb7fab6dffffbf7fff7fffd78fffdb6f492000ffff5549543fff5c0e3cee38cf327deccdb33f336caafedafe4fb7ffffffffffffd2ff3924a924a93daf7ffb7ffd5405c0036a02d0dbb75a00fc03c03a00cb7fab6d5fcffffffffd73d7afffffffffffff9252aab6abeaada3f
  | 2, 7 => 0xffff492000ffff5549543ffffc00042004011904200240140000004925fff048fd08fffc003fff03cdb6ffffadbb7deeeffbbfbbf4bc924a924a93ff5afffeabd5520004925fffadbfd08fffeabffff03cfc906c052448a55501543fc0ff3ffff6db5fcb7dee4eb933bbfebf
  | 2, 8 => 0x48054920006dad55495417d75c027f0b6d5fc9240aab6832828a3fe38cf7dfff279ceeffbbf336cbfffffffffff9252aab6abeaada3f000000000048211100440440140fedafe4fb7b7deeeffbbfb92eb3ffffffffffb7deeeffbbfbbfebf0000b6dfff0000aab6abc00003f
  | 2, 9 => 0xb7fa2495fcfffff5ebd73d7affffdb5fdbf6c48a5ff03fc3fedfff0000b6dfff4821bbb6efc44017fefbd492000279c4449103bbfe80924a924a93ffffffffffd5525c0fffffffffffffffffffffffffffefbdebace2279cccdb32bbbfeaaf7de41000027ff4449543336fc0
  | 2, 10 => 0x48054920000000000000028500027f02495fcefe8f5ebc33d7af3f0000000fb700000002abc000003ffffffffff9252aab6abeaada3f6db56db56c00000000002aada3fe38cf3cef3279ceeffbbf336caafc90fe4fb748a5ffb7ffffc0ff3ffff492093ffff554957fffffc0
  | 2, 11 => 0x4925fff048fd08fffc003fff03c924a924a93ffffffffffd5525c04925fff048fdadfffd543fff5fc00000000006d0855480015520004925fff048fd08fffc003fff03c27f02495fc8240a0a2832828a3fb7f0b6dffcffedffffff3d7afff27f02495fce7e8f0ebc33c3af3f
  | 2, 12 => 0x924a924a93ffffffffffd5525c0e38ce79dee279cccdb32b336cbff3cee38ce2b7deccdb32b336caaefbdefbdee279cccdb32bbbfebf4925fffa4bfd08fffc28ffff03cb7fab6dfffdaf7ffb7fffd68fffffffffffffffffffffffffffffffffffffffff7fefefffbffbffbf
  | 2, 13 => 0xffffffffffff5afffeabffffa3ffc90fc0f2448a5ff03fc3fc0ff3fffffff048fffffffd543fffffcff9cff80406fbdffd9543ff6ff8b6da000fb702d60003bbc000e830000000000482111004404401404104f7d0482508eefc00333603cfffffffffff3f2faf7ebfebdf3f
  | 2, 14 => 0x6ff5fff5fcb7c8eeff833bbfe3f0000b6dfff6dadffffffd5525ffff9c6d85e46fbdf5cbd63ff6ffbb6da000fb702f70003ffc000fc324902495fc40a0f0a3c33c00f3fb7f8b69ffeeffdfffbffbd7affff38ee38ee3279fccdb3ef336ceafffffff048b7deeefd103bbfebc
  | 2, 15 => 0xffffdb6a93fffffffffffffffc0e38ce38ce2279cccdb32b336caafc90fc0f2448a5ff03fc3fc0ff3d80fdb6a031c1f0f1c3cc3c70c0fffffbeef3b7deeeffbbfbbfeaafc90fe4f24fdadfffffc3fd2ff3fffffffffffffffffffffffffffffbd492000ffbd5549543ffffc0
  | 3, 0 => 0x6db5ffffff0000aab6abeaada3ffdb5ffff6c9000aab6a82aada3ffffffd2f24ffffff4bfc3fffff3000000000000000000000000000024ab6dfff0252aab6abc00003f249000052400000000000000a03fffffd2f24b7deee4bb83bbfeb3b6da0005b402f70003d70000fc3
  | 3, 1 => 0xb6dfff0000aab6abc00003ffb8ffbeee3379ecedf3af3b7caab6da000fb702f70003ffc000fc3b490b40f2448a5ff03fc3d40ff3ffbdffffeeffbdfffffebffffff25b024956cc0a0f0a3c03c28f3f48054920000c0d05081403c70c092080000006fbd55495415525c0
  | 3, 2 => 0x9000924a00fdadfffffc15525c025b024956c40a0f003c03c28f3f0063b6ffff9042aab6abc00903fb7fa2495fcf3f2f0e3c33c38f3fdb6ffff048ff5afffc003fff03c27fa2495ffe3f2f0e3c3fc38f3f924a000000b7de4449101112480d805db6a001c0d0f1c3c03c70c0
  | 3, 3 => 0x24956c0000000000000003fff9cff8fe60210aa92aaaaa4a3b924a924a93f3f2faf7ebd410500e79ce38de6279cccdb32b336eabdb6ffff048fffffffd543fff5fcb49024052448a5f503d43d40ff36db5fff56cfd08fffc003fffa3f49256db04800000000002aad03c
  | 3, 4 => 0xfc90fe4f2748a5ff17fcffc0ff3ffffffffff9252aab6abeaada3f0000b6dfff0000aab6abc00003f0240924090ffe8ffffc31552500ffffefbdfeb7deecfbb3bbbfebf924a924a93ffffffffffd5525c000000000006dad55495415525c0e38cf3cee3279ccedf3af336caa
  | 3, 5 => 0x6ff5fff5fc9240aab6832aada3f012501b0480000000000002d00cfffffff5fcffffffffd73fffffffff5fffffcffedffffff3ffffffffff492000f3f25041403ebdf00924a000a9302f70003ffc0005c00000924a0300000a1428c0000006ff56db5fce3e0f0e3c33ebdf3f
  | 3, 6 => 0xb6da000fb702520002abc000a03ffffdb6000fffffffd543ffffc0000002d0db000000b403c00000c000000000025080048000012000ffff6db5fcf3f2f0e3c33ebdf3ffc90fc0f246dadff4bfc3fd2ff3fffafedffffffffffffffffaffffc90fedfff48a5ffb7ffffc0fff
  | 3, 7 => 0xffffffffffff5afffeabffffa3f27f0b6dfffe3e0faf7ebfc38f3fffffffffffff5afffeabffffa3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff492000daf75501543fedfc0ffff492000ff5a5548003fffa00fffffffffffffffffffffffffff
  | 3, 8 => 0xffffffffffffffffffffffffffffffffffffffbf7fff7fffffdffffffffff0489252aab4002aada3c900a000a03001700003cc0000c0fffffdbffcffffffebff3ffffffb6da00000002f70001540000fc0fffffff048ff5afffc003fffa3c00000000000c0d05081401420c0
  | 3, 9 => 0xfdb5fdbf6c48a5ff03fc3fedfffffffffff6cfffffffffc3fffffffffffffffffffaffffebfffff3ffffffffadbffffffffffffffffc6ff5fff5fcf3e0faf7c33ebdf3ffffffff048fffffffd543fffffcfffcff9ffeeffdfffbffbffefff924a900a00ffffff4bfc15525c0
  | 3, 10 => 0xfedafc0f24ffffff4bfc3fd2ff3fffffd2f249252aa02a82aada33feda480000ffff5549543fd2fc0fffffffffffffffffffffffffff924a924000fffffffd5415525c0ffffffffffffffffffffffffffffffffffffffffffffffffffffff924a00000092520000000000000
  | 3, 11 => 0xfffffffffffffffffffffffffffffffff6fb7ffffffffffffffff3fffffd2f24daf7ff03fc3fedff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 475 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 475 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 475 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 475 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 98
  | 7 => 879
  | 8 => 627
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4f9be70bf15bfd1
  | 6, 0 => 0xa68354fda5fe7996a4a4135b9806e97d95aa9ec093be97b987d42f4c84e633c083c302c481bd1fa07ff175fc7ec8e7807b1f974e7afc0071754df3427445402e73fdbf5c726281e66defb56b6d0a1c126b494e39658f825b63a37c2e5e127c7c558eafaa537f9fa74f9c5acf4beab7e04a29bfc0497dace8491f834c460eaa594450c04742d40d4a40bc41653ba8a0303b00e1383acd3dfd38cd2699354d4bbe2dd4e77b275d566223415dc7215a934d20e86e151f5d135a1e10a77d1c6af343147d0d7613bb6ed81303d45012dbdb5f12cf73c30f1a56ff0cd500610c04c1040abd6e76078c5a57077d83d406856be1061bcedb04d38d1e0470c84c02f078cd
  | 6, 1 => 0xfc5d2d93fc32fd15f8f88370f68d9e4ff3f4aba0e84754fce28da70de0cc94d4dd6914b1dce38613dbd89dc3daf4056fd7a063fcd645fdc1ccc80bf3cb9d88a0ca53c727c91085a7c8e8dc92c6480bd2c6150236c15091fac14ee4f9c0093fe6bf6cea24be02bc86bdc1d7cdbd67d3cabcf38e7ab32e3473b0b5161daae9fe6aaa5f31b0a7e54f91
  | 7, 0 => 0x12189431120d0f3e11baf47f111ba5e1110d86000ffd77280ff63e310ff491300f34d85c0e657e930dac57240d314a0d0cd2b54b0cbe7aec0c51f0e90c495abd0c33e2950bffd62a0be626c50bb538790b9cd77b0b5267ab0af91c830ae507220ac65b250a91bd830a5779500a448bfe09ff173d09451ef708ff05a50854b3340845c53907fc343f07a8ba9d076ca8b5073101d60693111506702c4b0536ccb804f27c6e04e5ae1d04c274a204bc783904311bd204164350039d8bc8034829b80313303702f1115b02af43b60285c8da027d3c0501e4d96901dfc60501c8edaf01c0a2e7019d61e40126197400e3454100ddacaa00babb9b00a4a32e0033d29f
  | 7, 1 => 0x22e324e622776461222e29c8221d024921f97daf20e5525020b904b8208cfc252086e9f0205b4efb202c095d2014f6c61f4709081f0aba111e7de7211db1811b1d18c2e81cbc460c1caf01861cadccc41c5720691c1b4f211bf5e1041bbca6341b80cfc91b6db82a1b61e0a31b5f839e1b37b0251ad7126d1a42a17d19f6988819796659196f8b13195744361931313f18fa93691874ded0178e88c9177f261c175808f016ebb48e166030cc165ad6cc163044fe160187df15e7beba1557faf4153fddbe1513d52b14edb80914a2713213db80c413b00445137d159a136dfdc7130fd46b12f79db51297dbf81268610c124f981e12468c3812373fbc12344f22
  | 7, 2 => 0x3347b6d532c021e832607e9c3245056c3233e70f31fa49f931d426d331cb1f3231b1172130f34d8830e893b330e2f8b830cc821c30be6335306c48763033d2f030166e86300dcf042fbed9f72f996bda2f81dc8a2f547a8d2f3b37e52eecde952e7a9d432e2d98992df55b692d8fa4172d3c4e342cbc75032c89e7172c46766c2bf82b272ba205482b92157d2b87e9732ad0f03528fb3b4428a985ec2891e9e2287f38ec28727a4427f85c10278b7ca5277030e4276fbca327658a05274343c826cf67d326c7b764268b58172688cd3c265d7657261946f325de2d2b25b09a14259602d1255e7f55252081eb23f4142323622185235c0837231151c222ee6797
  | 7, 3 => 0x4640145345d30e8d45911eed453b51c844e27ca7449cab7f44902830446036eb4434ab2043f0fb0443dcc8b4431c03ea42d148494281e2624269b9eb425cbab841d1236f412b806d4128b85840f254fc40b0f8cf405f465d3fea01423fd7371e3fbaa9753f8887513f61959f3f4384b93f0ca2f23ea0d5ee3e87bd2c3e80882b3e5784fc3d53b7463cc63f523c6ac7813b8dcaae3b6fa6533a6dfa2b3a6769953a13611739886664393e2975393070e139170136390d6cb53866e2e9373c43c537253f0436e9b4de36a54b323686c1fc367e9fd23652973f35d2ac5935c8ed593535c06535179ab534fe19b334f5a8ff34ee810e3435bb9833fed9d1336bcf10
  | 7, 4 => 0x5bbb63e35bbae5095ae63bb05a9eb6445a82492a5a3f1ea55a25d20559bd675e581dde9757e3f66c57542c3157105f8757070c4f56f8a74456d22b9056b3e7e056a319c956706fb2562a450e5600458e55e5f96d54c5ed8654c4408554afdd6d547a41505476faa3543b8d5a5402490953f4d42852e70f8f528bda6c5256988050f6596350145d9c4fc893494f6d14b64f3155844f0acf314f0922304ee0a3f94eb01f0b4dd2f6ac4d9eef3e4d9065bf4d5727714d27f2064cdeec904cafc42b4c7b214e4bf7bf074b01ae4b4af7ca634ae1b0824add0e754adafb6f4ad8304c4ab3b23d4a80849f4a1e2fb0496c782f48fb6fdc487a726247227eea46c0e4b8
  | 7, 5 => 0x6fe36aab6f61bd9c6ed607c66e843f0f6e5d18646e295eb96e0f47026e05440d6df22b9e6d60f2346d0f56f16cb71cf26b78404b6b00bbd16ac05b6869fb154c6963f18b6903158268ca45766889e07368825ff86869785c6810f87c67ba188f679e922067886c83675ce0b8675cdf6966c92d046682dd5d662ec62465cee4de655a9fbd64e9940364e4a61b644ac55363e0daa363da6966639ff5ea62ccf2c461c90b8661434150610e0eaf6105ed1760c74965603d677f602730d05fee74ea5fe1b2e85f58cc9f5f57bf115e7a48b85e2af37d5e1f4b115e0501665d448e255d2a089a5d2738d75c8022265c75eba05c5e381e5c240b335bd7019d5bc1c96e
  | 7, 6 => 0x828bbd5d81fd568a81d34bb581ab1ba08159c9f0812d36fe809a22397fa386e27f19fcc57f16c98d7eeebb767e36f1407e1af66f7e0913087d6c15fc7d4e079d7cfa965e7bf5e21c7bcad19b7b4e4f277b4e07a07b3c6fc47b2246947b0f8c157a6cb7da79751757793121c779069f87788830f1786ebb5577d81305769cb79f768628ac7679e2cb76547652764a4c7b763e52c07635c756761b00327603029975b41004759330d27567283f753cd87c746f70fc7415c86473e0f2557377417d7375947c736600f47318b35072fb49e772f0c8e1729ab36a72395a887208d991719f9432717cb6c070fde92470e818fb70b89b5770abd6ca708d871c7047e444
  | 7, 7 => 0x958aec589582dc1d94e4b07494b95f9b94b4569094029eb191da455091a06b6c9181ceca91607a00915194519144f39b9126458f9117501e9113a2ba9110daea90faa97290c20f4b8ff34ee78faa386b8f212ce38f0e14ce8f0d1f5a8eec82708ee289038ecc3aa18ec5d16a8eb428be8e2df5068e112fb38deb1aab8de891008d4c72af8d31ab898c3f7de58adf24788ac96ee18ab5742a8aa2b39f8a6c67b389a8159289a68d6f898d9a64898c180c8985c13e896d434e896c9c9e894eb3d188eb1ddf879cb8be87741d358698f6258597b3f0857a9b8084dd550f8494ef12846045eb842f35f48418d0d183b60a8a83af0ef98395fa12837e504a83273451
  | 7, 8 => 0xadc0bf04ac124d99abfe9dd5abac8316ab8d39dcaad7c162aa7b3ef3a8b2df49a84c7657a7a34756a6d67604a6b39975a596f8baa56db6dba544fc09a4f402a5a4e9eed6a4d3afe8a46ae2b5a40f914fa3e997eaa3120dc9a2d4b0bba23cb56ba1d88848a0fc0317a0a291f7a00a0aa49fdbda659f774de49f5dbb509f25729f9ef5815a9ee8402f9e522e459dede79d9dbfc3e49d950c5d9d693aad9d39b84f9d2c109c9d1cd3b69d1992669cb6c4159c61175d9c5450049c115c8e9a76712c9a3a2cdd99ffa31e99eba47299d39a8b998ff080998e81dc996a544a9966806a993a63059907b8ee983e43a297acbdb1979656a29791c1349787e530975b89c1
  | 7, 9 => 0xc1384c06c1275bc5c11c134cc059c81fc041c7fec03691f8bf9eb5febf46046bbdd6c696bda6d551bd9c8963bd816734bd57b953bd2c47f6bd0f724abcb82618bc62989dbc2fee86bbfe3380bbf8801ebb907953bae5d9d9bacb7a69babe8c3aba83bf59ba4e8a93ba4cdd92ba307dcfb99d2edcb98de3f4b93a8390b8d73c9cb89c9b0fb89a4bd5b81bab46b7a1f54db78e6097b777c4cfb7599c14b6c19e31b697a195b6783b91b60cddb8b5f18713b5e76f9bb5a4d64fb5a40fa5b57f6ee2b57b861fb56e394bb55e57c8b5582c3eb5179399b4c8a104b39f40f0b398956eb35d48eab3467aafb2df2d80b2c8fd75b1d6f7a8b0a5a9efb096b845b01c31fd
  | 7, 10 => 0xd0e8f49cd0e5cc5ed02833bad008803ecfba7bf0cfb91ec9cf8fac33cf7262f4cf1008b0ce763cc4ce143b7dcde0cba1cdd1fc9ccdb430fbcd679067cd3d5fe9cd27f3c5cd184e09cceb452accb2b244cc8f832ccc493475cc478247cc3dd6abcbc0b069cb8b298acb82671bcb503a95cb1388dcca1cc6bdc9b7449fc91f10f5c8bb1e6fc861f688c820d431c81f2730c70134b2c6db6c58c6380503c61e73d1c5fce653c5c6048cc5c05a0ac5bf53d9c5baed76c580e533c56497b8c52bf8d3c5117161c48290e4c473b8cdc4484cb1c439c78cc37cf984c31dbbbfc24e5a2fc21db6f2c1ef4465c1e6d52bc19019f2c18604b2c1816788c17a63ddc1609695
  | 7, 11 => 0xe20967a4e13c4d92e0f8803fe0d4dae4e0cf0ae9e02ea024e0277a65e01c9ac7dfcc4edcdfc005fcdfafde5adf6a9961df0df2f6de6f68a2de635fcdde1a2cf5dda7b50cdd4ce9d6dd1950dedd191330dd076f96dcc68adddc9f5b07dc4e494fdc1e7956dbfed891dbef145fdbc2816ddb8b9fa6db57c61adb33a2eadb126aabda7d8061da706628da17b84ad9c529f5d9aee5d4d9a07129d98405e5d9351350d8c02ba6d7c9d0fdd7afbafdd772a463d7547389d74b9fccd739dc77d72631afd6ecf6dfd6cee20ad633f60ad6076318d59440b6d57f5945d4f9c91cd4d97a80d42cda16d4279a42d3c8e790d3beedddd3984e2ad1b12bfdd126340dd10f2d3a
  | 7, 12 => 0xf2d47587f264f621f25e5fc3f24d3dedf1c5bab3f0f93e04f0efa983f0eb88a8efc08131ef660c43ef55f99cef20aaeeeefdf988eeb77c1deeaa9cb3ee9f484bee5db8d9ee587d50ee23b6ebee0f2c2aedaa811fed828e9eed755617ed2790bbed10be9eed0991efec48cf8febbf6fd7eba62559eb8a2c20eb5b6847eab87239e9a35f3de95de944e9000c28e8f0a037e8bdf12de8b96856e8b66f58e888e5d8e835be74e7e1bd1ee7c77049e776c717e6c04563e5eb0704e519b546e4fa7372e4f43369e4d3fea7e4b2b810e4ae3a4ae4802607e44924d3e43dce63e3e840e8e3d9d697e3b596d1e315edcae2e25028e2ae4dbbe2443485e2269ec9e20e9720
  | 7, 13 => 0xffd147e4ff6babe3ff49b02fff002d24fed634b2fed01455fdf39789fde618fefd8d0b63fd3b8b21fc32fd15fc098cb2fb914d86fb8547f4fb762a92fb48ed8efb449628facdb0a8faa06856fa82cad5fa7ade33fa73d564fa2ef616f9fde3c6f9494da8f9450ecff92eead1f906bdb1f8b10098f88b93dff86e9ce7f84907b6f83e27e8f7aedcd5f766e720f7361cbcf6be1b59f6a7960af6a6a6fdf65173b6f5e3b212f494a606f473714bf3ba0ee0f3b2c976f3aef5f5f383f695
  | 8, 0 => 0x15ecdf7b1526407d1472a59a143b447a13f1825713e066d31398ef5013741cbf13172ba7127e084311f56dd811aa665d1133706110fb98ac100ddd370fd78a7a0f3fa5900f0eb80d0e1ba54d0e0815b50dc84fe20d1f0d050ca67d530c96cc030c8c6ab90c773f860c578abe0c0d30c80bfe0a830adca4e30ab35a530a944c7d0a7b81a90a6e173a0958a757092d7b59089092cb084ce4640833f081082f42f207db97c8074f518406eb5efe069910f8068a02260650719206313f6305dedabf053879fc05133d1404f8aa7204f0cf2c04d926380449746d03c5ab72030b9f2e029f3d0302364b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x304d10ac2ee480802e5ad0f42dc2dfc42d964cd22d85324f2c75d4d22c6412602b7606152b6edaf12b6276682b57d14a2adb030f2a709c152a4383fa29c146902993b03c298a64c92946da27292cd5a028c93b4a27b71d74277001772629e4ba25c7729b256fb55b254a64ef252c39f924ebbc022406283b23d66c0123c8f7f123ba19b0237cdf7523511c7e2337f35b22e2f89f22a83ace224ab55921462e5920e98c79209f6777204a082920413c611f6c42e51f598dcd1f233dd11e1f0c7f1dedaf2f1c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1ab0bdc01a3c9bce194af0fa18d249fc182316f117d0b1b817beeb921795e897165c0719
  | 8, 2 => 0x487a726248729a874824f9f147b97a1f47aa86504732c7a14719203d4674aa7a460f7327455186bb44cc331244bce07c43ce3f7143007ac44273a13c41a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f565a033f22939f3ef803273e95daab3e26646d3dc259163d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43bec44403b772aa23ac240543a9b4ae03a5d6d8d39b5888337db8c59378e462f37839df3375cae6736703f8936650291360b263135a63ddb35758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f33dd330932c6f13132624d2e321af598315b8c3831579351
  | 8, 3 => 0x638c7ff96341849a632cf89862ec7d2c62e4a82462e15165616e6cfb611f4c9560e283725f0070025ec4e5225dfdfb1f5df503545df356535df314645d9313835d2be6265d17cb925c99a7b05c2d31435b9300ff5b642e405abc8ed05ab1743c5aa50f2358d9d4175843cc14583fe4dd57f54dac5709eed657071c3856f6dacc5682191155802c5955432b305531749d551bf51d547a381d53f2a6e153af9a6d530624a652d9dbb35288adbf520cb6185169f3c25146eedb50d3f8894fd261444fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b8bd0864ad6c4c94982a83a
  | 8, 4 => 0x775fe21d7703944876f5200b76ccd572769239d8768084537610422375a338447583527675799391755088bc744b2fc67433b9e77432ac4a73f2d57473c806ee72de8bd97265fc27724be98d723112c2722f1a60709f29e06ff842d26fe334a96fc23a426f18262b6efb5b9c6e6019a66def1a866dc9ac696d9071996d097f346ce1db266caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe86a971b296a2305c3698745fb696c7d4d687be4eb686b79bd67c3833567226952670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e55465a07173659bd6d4658d4dec657e3cb1650d018564ea79b1640b0b2163e72fb763e0daa3638ebfe4
  | 8, 5 => 0x8f7b7f1a8f532f108e9eb3de8dbb17a38d9263128d8d8c8c8d7050208d6196138d217f1f8c564a1f8bd5dd3d8af104c38aebb8cd8addefd28abc432d891d8b73890870db8870e3ea87d44ae6879cb8be878f7c00878bfb77873e4523860986fd85f394f385618e7785096e75847d64f5845f52cd84515c628418d0d1834f786382bdd06b8269d1828245fc6c8162dfe380f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e66cd0b7e1a41d17d7af2fe7cd1c3137cc8d37b7c5b23ec7b34b1e67b0410d47ae5581c7a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a479925e63796de2c7789c2ad6
  | 8, 6 => 0xaec60e88ae42d19aae320383ade478c5ad8f2f48ac905a35ac6a2aeaac0707d9ac03c689ab9132c3ab8343f3aaa5def9a9dcb0daa87d0737a854886da8249728a7b45779a787170ba7325707a699b8eba6980beaa51d260fa46d1040a381d7eaa1f93924a1b7ccb9a08a9f8f9f9d36f59f7083209f665d639f1e214a9e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9c2db8489af4a6149a6fb1559a6434249a2e810c9a24df7599eba47299e605dd99d191d898a02c33980b9786971b0b0c971576b3969dce7695f6170295a5e4029575775e9462b9ff9430861d93ed392e92e0a5cc92b76c1d9258643392239134916cbbed9117501e90bdf752904481bd
  | 8, 7 => 0xcd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caada87dc88e04d1c7d6cdfec7b2b977c78ef939c6fce2b0c6961c3bc665ab70c5abd254c520b378c4fea445c401c7bcc3c94e1ec3b2d527c35c2706c31a71ffc1c961a3c1a17268c13ca045c11ea7c2c007f3c7bf932072beaa9bedbea0b357be46a967be3cff8dbd919daabd29a123bc493651bbec2fc5bbe65413bb73ec4ebac7e909ba6412eaba5dd02cb9a9397fb94a71c2b917cd8fb91526ddb89cf869b77b7096b7304f88b6d8d75bb6b87180b5f3d32ab5ae34cbb4005fd8b359fd8cb30751c1b2c3d893b2716118b21132e4b1b07a29b12b8a76b0def860b0ba412eafe6373aaf18598a
  | 8, 8 => 0xec49cb77ec02065ceb94363ceb387d72eb2abf7be9b49d18e98d012ee955a311e92f5526e90c618ae7b46f4be7919837e646e807e642a797e605e7c2e5b9d19ce4f1973be48b24f7e4491768e39c45fae2b31bb3e2699555e1daa23be1b418c1e11b01c6e052c65fe02ff8c6dfdc66f4dd4e61d9dcdb46dbdcae7700dc400327db9620ccdb22e5a3da40aaa2da3e4308d9d02d79d9ce1a0cd96314cbd8a178c2d8a058a1d866e599d7a55292d5a17579d56e1b5dd56a2110d544fd3ed4faffb6d4950c5cd4029aa7d3770f2dd3261dd9d2ef3c3dd2cc32a8d0a58c92d0a04b2ccfeaf2a6cfe6bf07cfa4eee7cf2bfc21cf1e1ca8ce88a557cd75390ecd221a8c
  | 8, 9 => 0xffdc5800ffa59132ff4ee851ff42f187feb4916afe02d276fdcbb131fdae81a5fc519ce6fc481500fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa15893bf9305a69f7e6f7f4f76ac41ff6ba45b7f6b1a46cf6775773f65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4ae1d67f4a87c20f3481209f2d2750bf2becd6af2806609f2355aabf16dda4df110d2ecf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff09d6ea6f07ed1b1ef83ac5cef56e089ef20aaeeee40ed3beda38237ed4cb68ced407379ec4d3744
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4a02840000000d525080000001b042900000000389420000000031284000046509050c000000108641008000036141201000004c2824020000095250800000002c4a1000011940494300000008c282402000000225080000ea2024a1800000021012200000008092840000000840508000000130091000000060085200000004201c40000000000000100000000000000000036015201000008c02a40200000c821080400000b24a10000000260152030000000000004000009805480632ea2120a200465d440494400
  | 1 => 0x8081440000000d5350800000000409100000006510120000000c222a400000010904880000000b28a100000000690920000000000142020000000414404000002c0710000000605082000000082814400000000000000c000000000000800000080a200000000ca28400000000a050800000000003080800004041220000000c22024000000094048800000002c4210000000454942000000064188406000008502880000ea2120a180000000489420000000420044000000109210800000010a4a1000000040484200
  | 2 => 0x8080c400000000004840c0000202409000000040515200000000b2124000000118354800000022a8a10000000631012000000084a10400000000010440c0000000070818000046414200000000702440000001080388000000000400808000003814200000000002c206000001640480000000002a080800000000000500000c099040000000060488000000034809000000002812200000008400c4000000188454800000000c0a100000006050c2000000086a18400000010d0488000000000050800000060416200
  | 3 => 0x6481c40000000d9450800000018205100000002540620000000c4a18400000000021440000000008a080000003240620000000c482c400000001205080000002100a1000000000015101000000b0244000000081028800000022a05100000002140e200000000002c20200001013048000000000030818000045402200000000c0244000000000038404000020207100000000580a200000000002a20600000060388000000000090808000005905200000000b0044000000180454800000002c0a1000000063115200
  | 4 => 0x6a8284000000180354800000012a09100000004300a20000000648244000000000038400000031a80900000004300220000000001882060000000250400000012a0a1000000032414200000000000c2000000101430800000010a091000000026514200000000b18240000000d5038800000030a809000000000141101000000b102400000001645480000001aa0310000000000c8103000000002420000000850508000000318849000000042012200000000b00c4000000188058800000012a0710000000324c8200
  | 5 => 0x8a81c400000000002840c0000000420808000000016100000004080c40000001150188000000190011000000041414200000000b18a400000018c058800000021264100000004241420000000001802020000101320800000031280900000004640e200000000b218400000000a038800000000080080800004140e200000000101c40000000c5028800000000c051000000035412200000008481c4000000188354800000018a01100000000080620000000ca004400000010901880000000006408080000404c5200
  | 6 => 0x8090a400000010c050800000000042080000003140e20000000ca014400000010800880000003106090000000621012000000080a10400000001643480000002180710000000655012000000060824400000010c01880000001020910000000454122000000000208206000010d028800000030a0b10000000610d5200000008a82840000000001544000000212051000000043402200000000b1904000000109008800000020286900000003040e2000000080a1240000000c1018800000020a09100000002040e200
  | 7 => 0x8681c4000000016254800000002c649000000036055200000008680c40000000c805080000002324a100000003540a200000006a804400000009903880000000000a080000000588520000000809aa40000000c5048800000012a05100000003240a20000000002882020000101058800000012a01100000003200e20000000648044000000109254800000002c841000000065109200000006400c40000000c505080000002024a90000000364122000000080992400000010c048800000010a011000000042485200
  | 8 => 0x3144000000000408800000000105100000000002a20000000003244000000000608800000000002100000000012a2000000000104400000000084880000000011510000000000aa2060000000354400000000084080000000010d1000000000190200000000040440000000008608000000434142000000082804400000000035040000003004a900000004605520000000c802c4000000191058800000031a0b1000000040505200000000b1aa40000001843048000000190091000000026412200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200
  | 6, 0 => 0x782406030703418030182c14020482006040181006070201406060201408030100c0402
  | 6, 1 => 0x1814361a0180c32030186006080b85810030180c1a030185428030980c0612088080e10
  | 6, 2 => 0x500c08031481050181380c06171300c4a2411888082110010061f020783a070980c3802
  | 6, 3 => 0x82a
  | 7, 0 => 0x2874783b048e85a39048e06e09018d86435018d06632188086230018bc5c2d048b0062b
  | 7, 1 => 0x2a14ca4512813c2a4e26930064b0182494492411c8c030491488321910c8441200fc7c3d
  | 7, 2 => 0x1824063118990c6323118494553017c065e2e970b6462d024b2582b824060901958aa09
  | 7, 3 => 0x19154980339824e471019c0126f01938645e371b47c6c3594cd469201a0ce4904998ca03
  | 7, 4 => 0xe99c867e1e1dcaa7d191f0f65a260c4127a049e4f077378d06276261d4e831048acd46d
  | 7, 5 => 0x499c645542904ce0c2080cbc311914d084c1920cec4d0ea08640922a050003190e4da7f
  | 7, 6 => 0x478247e034719c5803049280609272341a8846024b20345a291235440246440439410c46
  | 7, 7 => 0x4b8c52c3201024d0301780cd6070180c08664a824bc55319d1283e49a48b25348a406403
  | 7, 8 => 0x2f28496a04f86cbe493f18068444f0113a55189f9389b15814bc4d2d26806614c8c9304c
  | 7, 9 => 0x28101549054aa0c6a72000c06a652a146c4c5228c124532870d2543980c06a2049d89c3c
  | 7, 10 => 0x2130d404049a464094800c945757ab8983f56824d4092c97cd0ac44024063255824644f
  | 7, 11 => 0x2300cac035a90ce80518ad012b34b17d4c85592c4ac093a07d0eb0188c05e3e299580609
  | 7, 12 => 0xb2a57aa15e1f88035272ed740301a985c2416220d44d25a90b4490482572b8222dd6c83
  | 7, 13 => 0x1625986a15f1a00640260c89031569958463193046cc05f0257e3d3b0dc12be268e8a803
  | 7, 14 => 0x64b210657400c58e0904984ac4c193181290300247e036280c802b0497864930199462c4
  | 7, 15 => 0x28d8067439810085f67824865104a1c9ece32b349609660c09e091793d96ca0180c62a6
  | 7, 16 => 0x5582480be0180c124e190b552321b2697c4b04b4534d04292506095228c88090b1300669
  | 7, 17 => 0x4026892d70180c646819285ac316a825a8091918d7c852216d5c1d698dc8032690e4a835
  | 7, 18 => 0x438d488be01920126f358b8581d1b00c64dd6e298ac4c3317c063d6db6906612795db2d8
  | 7, 19 => 0x1a0fc64345482412e0398f4562d189dc12855228cbc312b0c8041634885be4f04825bc43
  | 7, 20 => 0x2295c2ce501391c65e5709806545e00862561e10c64e2048c51003558ddc267240248037
  | 7, 21 => 0x40164daef773b4e8ec189417c6d758249e7304ba9d22b0221c986104ba0c00959a59cee6
  | 7, 22 => 0x180c7c6f040b8a62c168257c04319cc066f2700cda8301bcc1236790f094d978bc06c66
  | 7, 23 => 0x34825f0561e978064f049940431338c4124127809eef67a99c6e5f04a30aa357a00cd009
  | 7, 24 => 0x55bf8807e23131420904a9d52fd7e3ecce032d0748a486cb650aa427a8df4317c8594439
  | 7, 25 => 0x19bc805e442f0126d25184986b1883cc0030480e024c01ab89e7601c00b4097f95c1232
  | 7, 26 => 0x63366105e83a84e63f048d8da6b83268648082978cc608240c065509024bc090180d8702
  | 7, 27 => 0x19c130c2a8da170a04a0e1296481a96809
  | 8, 0 => 0x4d2f1944d190c864f518825269a20c4e1c3104c486511190ca210f870c9345e04a4e1a37
  | 8, 1 => 0x378c8f2658c43a284f49c5c64411900c630e19268ac318b43d35153d2f21c322f4510e32
  | 8, 2 => 0x190ca1a32498c630093a2f9ea7a4390406f518af2151818c64130e7a80d34bc209a86431
  | 8, 3 => 0x18c7062325e0c9ea968d00c9a878921e369a8d8246287260c97841870c90f1a04a4c6403
  | 8, 4 => 0x19470ac315e15a311d2b0c412411921c1265279be2e0904af10e315e44a1c318a26a2a03
  | 8, 5 => 0x1921e3c32890c8da32650c63409190c62232190c5343218906140918c663a097a8c46441
  | 8, 6 => 0x86c4134315e105ea9a1880cdb1c18a68643187af9347a8c80c6203872f8d5166524e1a93
  | 8, 7 => 0x188da311527bd4ce9a04a1e20034b43898098ba221a328724cd4030180caa87871e63031
  | 8, 8 => 0x1a4d351b888c624363d0c4820918c6806418524c12038c80c63118c00c9ef5191d01209
  | 8, 9 => 0x1c70bc36194406f17049b4ac32498c62a3187a68f42d048c90e3118b292c4d438c4130e
  | 8, 10 => 0x190c46e322aa6a2d1d2b0250e875e0c85a09192f134322aa4c623218904f29a8ac70ca4f
  | 8, 11 => 0x1b46c62327ac60980988824de878d2f23d1e188c57c098a0c864f58700c6209338246467
  | 8, 12 => 0x189049e65190dc070f190c5345e3d21cdf1516b28063220bd52632192fa249620a1e30bc
  | 8, 13 => 0x48ca311e7aa4e3b1820c5406312a93d79182a8c57896874521d1d369e61c32438c46431
  | 8, 14 => 0x868dc62034980c06318c2585b1001a1c06318d8c5270e5e00ccf0e8d1046c31339bc8209
  | 8, 15 => 0x8c02463183cc75785e5e0c8623104979784119268630e8cc59789a018ca1c3204c552641
  | 8, 16 => 0x1afa1c933a02614091bc65ea322f479ea09262f06496378c8d43187c5dea418700d7809
  | 8, 17 => 0x43a68cf0e2b00c067a87106286d49c58e8415e0c49a4c4395630031921c0603191a8db10
  | 8, 18 => 0x2099c0631350c934091b10465181921c651704c79783119461784d4d19464a118954651c
  | 8, 19 => 0x445ea32019d214325f1d05a655e438643201a1c1203
  | 9, 0 => 0x32190241232048241209188c81209048241231048241209188c81232188c41209
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 263 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 263 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1031 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1031 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 535 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 535 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862059133538591228337061888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103104__k11_aux

theorem PEqualNP.Outside.V_meta_103104__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862059133538591228337061888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862059133538591228337061888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103104__k11_aux.upper, PEqualNP.Outside.V_meta_103104__k11_aux.lower⟩
