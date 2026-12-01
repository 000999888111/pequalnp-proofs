import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100969__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccccccaa000000ff00000000000000ffccccccaa000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0a0a0faf00000ff00000000000000fff0a0a0faf00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccf0f00000ff00000000000000fffcccccf0f00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcececfaf00000ff00000000000000fffcececfaf00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (66, 98), (67, 99), (73, 89), (74, 106), (75, 91), (75, 107), (81, 89), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 98), (97, 99), (104, 106), (104, 120), (105, 107), (105, 121), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 66, 67, 73, 74, 75, 75, 81, 82, 83, 83, 88, 88, 90, 90, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [56, 57, 89, 58, 59, 91, 98, 99, 56, 57, 58, 106, 59, 107, 56, 57, 58, 114, 59, 115, 98, 99, 89, 106, 91, 107, 89, 114, 91, 115, 89, 120, 91, 122, 98, 99, 106, 120, 107, 121, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [47396228260408, 82648514508898, 82580064057433]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf224e3d8
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0fc03f0f3c3c03f3fffc000fffc0003c000003f0033bbf3cf8cc8376cb2b6ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fd4fd73faf3d7c5ff3fffeaabfffdbaa3d545d73f55f3bbf3cf8cc9776cb2b6ffffffa28e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (24, 56), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (37, 101), (40, 56), (41, 57), (44, 60), (45, 61), (45, 109), (48, 56), (49, 57), (52, 60), (52, 116), (53, 61), (53, 117), (68, 84), (69, 85), (69, 101), (73, 89), (76, 92), (77, 93), (77, 109), (80, 84), (81, 85), (81, 89), (88, 89), (88, 92), (88, 120), (97, 101), (100, 101), (100, 116), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 24, 25, 25, 28, 28, 29, 29, 37, 40, 41, 44, 45, 45, 48, 49, 52, 52, 53, 53, 68, 69, 69, 73, 76, 77, 77, 80, 81, 81, 88, 88, 88, 97, 100, 100, 104, 105, 105, 108, 108, 112, 112, 113, 113]
def r2sG : List Nat := [84, 85, 56, 57, 89, 60, 92, 61, 93, 101, 56, 57, 60, 61, 109, 56, 57, 60, 116, 61, 117, 84, 85, 101, 89, 92, 93, 109, 84, 85, 89, 89, 92, 120, 101, 101, 116, 120, 109, 121, 109, 124, 116, 120, 117, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [49603875787832, 124370262702169]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ff803c03f01f81ff0f8e3c01f7f03180efe73e3c311b765ae6bfffffe00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8227ffab3eb3f77fbdffaf8f3c2ff7f175d3efe73e3c733b765ae6bffffff44353
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (74, 106), (76, 92), (78, 94), (78, 110), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 74, 76, 78, 78, 80, 82, 82, 88, 88, 90, 90, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 106, 92, 94, 110, 84, 86, 114, 92, 120, 94, 122, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707698963512, 85891534174292, 85959984298082]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff00e03f807f00ff1e3c7800fcfc19807778e2f300336ee6dbcaffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4cffff5cf53fb37f6cff9e3c782bfcfc5995f778e2f32af36ee6dbcaffffffd493a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (74, 106), (75, 91), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (81, 89), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 116), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 38, 39, 40, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 69, 70, 70, 71, 71, 73, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 96, 97, 97, 100, 100, 100, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [84, 85, 86, 87, 56, 57, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 101, 102, 103, 56, 57, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 101, 86, 102, 87, 103, 89, 106, 91, 107, 92, 93, 109, 94, 110, 95, 111, 84, 85, 89, 86, 114, 87, 91, 115, 89, 92, 120, 91, 94, 122, 98, 99, 101, 101, 102, 116, 106, 120, 107, 109, 121, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [119199743169637, 56192455500344, 49603875787832, 124378886191193, 87063807801954, 124577294670164, 99297167489113, 115789538801765, 78302344263764, 124370294563417, 119088074012773, 50707716331832, 115789422285925, 58400068821560, 85891551017300, 119088074023525, 47396296678456, 119135571097684, 99314347358297, 31251513172792, 78302074714210, 99193668067896, 27940094630968]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 185
  | 7 => 1757
  | 8 => 1198
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe11788c9d5ace091b03d7d0b8fabefe967959644
  | 6, 0 => 0x4a219f0046d9b8fa46721ed4400419953cc953333b96a0e839cd8d363701c3713651b67733aa2da5336311da3290801d32836c813132229e30d6b87e2f1bff492c6866752c0753bf28963566274689bc25fbfb30259541ba24d2b392232f8d6f21fe232b1f8dc9211e6f0eae1d633a601ce117df1cc9f3471c9472461c347afb1bc898e31b363e011a17f57217f6bf5a16e0b8ec168966301616c109144640b813ecee3512f62ab611cc76e71063bff30fc94a810f16fb550ec867210e9b37d00db140450cf5cb980a5c09f50a2f024c09d210e409a901a904becb9e04a43e4e047c4d1003eb20ac01e21a6a01c6b55201b1e65200d9bfc100409a6c003fdc58
  | 6, 1 => 0xa82cafeda169a27d9e6ab0ee9e32ad079bbf8efb9bbe14769aa66f0c99df84ff9846e5fc974be66f959aff4491b2ae5c9120ba9f8e6499af8d338c9b8cf978fa8cdb9e198c9852738b72df238b0b748a890e09fe8902f32a85e0620784a25f6382e3f6ce812efffb805a86237f54d1e87cdb78247c542bf47bea158a78c42824789afcba758e9334756cf2637376e27773129a8b72693ea071051a277009635a6f1c74b16e8238a46ba6a15b67d056d067981278664d32c9628b6c5f61a5ff1f5e83e3f15e0cd01e5d4cff715d3febd55ab6fbef5960bc74594311d4591270ca55a3f941537257b1522f3092517fe7f54d9787324d2e24f94b06844d4a722e71
  | 6, 2 => 0xffd4b84cfed3f6a6fe7bec17fc8ff7dbf74b0d6af7262164f5d78a13f490ecd5f28dc06ff19eeec4eea976f8edfee4a9e9306ee1e8dffbfae839ab62e7e853bce7ac0757e704dad0e34217c4e31fdc57e2f4c0f1e24eeb2cdf4548b4d6939dd7d45a1a2ed12d4ba0d08418cecb78c11acab14746c9439cb4c5cf0c20c405e489c1d316b4c18e893ec11ed75ac0560409c001035dbf5f408abf446e33bf191d62bec43a29be3679fbbbdce0baba1a5619b96108cfb7e249e0b798594bb6f35afdb3d276a7b37d4853b2536edab21a17efb2194038b1c02771adf4fb33abe591dca9c49ad2
  | 7, 0 => 0x9c7034909b6154509a901a90998f67109928d3a098f4acd09717e680959526e0947328e09380fd4090bc32608ff05a508f2a5d908c240fe0891d3ec0858b50d084fcf62080ed2800802870e07c502a807b3f6a507778738076ca8b507689f950758499e072f7f9a06eb86ba06e6a5af06cb4f9006931115068504fc067fba6506702c4b061fa53005d95f52053fd13904efe59204de04dd04c274a2048b09aa045ad592044817e304359a7403fd3d6703b6601303ac647f03ab2eb5037b898703652a7202ff5ee202d6b59702c3a51a0209e45301d9bbc601c0a2e7012c01f6012bbe9a010f314d010c7b6f0104198300e3454100bd3370008cadbf0026efe0
  | 7, 1 => 0x1557faf4152e33751524509814e9bf2214a27132147ae8ee146ac20b13db80c413cca60e13b644a2137d159a13525e141335302c12cdc2011297dbf81269369b12373fbc1217d218120d0f3e11dd249b11af082f1171bb40114521371129b4bb110d86001100ace410ffcc9c10c2f5051092fa65101d8e9e0ffd77280facef040fa5401f0f4dab8f0ebfc89f0e9ae28d0e41ea2f0e204cb00e18e35e0e150fb00d3044cc0d1cb5990d16ba5e0cd582ae0bda75390b9faaee0b802fe30b5267ab0b37ca880ad222a80ad0f4b90ab1d04f0a91bd830a8910280a6e173a0a6cb8d80a5779500a4627ff0a43a2c80a35e04f0a16031a0a15f3e70a03363809f56c9e
  | 7, 2 => 0x1ebb6f221e4bb9171e14bd7d1df8bd821de9b2d51dcbd4a91db97ebd1d48f2521cfffb461cf51ab41ceb37d71cbc460c1caf01861cadccc41c71e4881c355ec21c1b4f211c0f84c21c0da5871bf5e1041be5404a1bd7173a1b77b3c31b688d7e1b56186d1ae869901ae84c021abab8251aa030a61a8ed1bd1a8af6b419f6988819edad7f19c2d88119a4fbc219a3b797193520121910df2a190d62d6190c087619011df918e4ea4e1815c0da17fc2e0c17f3691517bf34b417b81d93179f56e01776e90c17756428176dceee175808f0174e236c172d951b16f4d72516672ff0166030cc165ad6cc1656649f165248d915e7beba15e1007b15c96317157da31b
  | 7, 3 => 0x2773b8db277030e4274327e327240e7a27006b9226bde4b626668a43265d76572604191425fbf88525c8bcd825c807b925a9658c259602d1254d36b0251ff9a0250a137524c6e28524a7126b249ed592246cacb823daaaca23daa7b4235fd2db233bb589231151c22309c28b22fe1ce922ee679722cbbd5722a62f72227c147622776461221d024921b89a8621af3d442192358f2182218f2175bda52174f9112165feb721330ddb20f3be7620d7c66920d44a1520ae554020a9d5a3209f5c86208e2214208cfc252086e9f0207ba2a3205b4efb204a2fe5203127332014f6c6200b1fe4200418631ff036351fdd55ed1fb56d7a1f5c86281f4709081ed15e40
  | 7, 4 => 0x30be6335309f5c53307aa7fa305d900f3051f2103029bc5c300855542fce003c2fbed9f72fa77c282f996bda2f8cd8d72f5f6fd42f4f3ae72f3605002f2ce4cc2ee22eff2ec3067e2ea2529b2e5aef112e30869a2e2d98992e17c79a2dfeff862df7d7e62d8fa4172d6574822d62ead42d3aff422cd3970b2cc663a72c76e7bc2c6d3d172c680b9e2c5210522be83dee2b895bc02b6264c42b57f9062b2ee6b12ae9ebb22ae907422adb17f52a9d14172a994cca2a6230c02a5c92ff2a46533729e34875296ceded2951ed042931c02929018c1128f77bf628f4c9af28e7344628c747de28b48a2f28a985ec28727a44283e12892822d25f27c49a3a278b7ca5
  | 7, 5 => 0x395d73d2395041b7393e29753927368d390fc926390150a3386bca8c386169bc3846089138153caa377e35a0373c43c536c96b7d36c2c61036b8760236b585e236ae2358366f70bd3652973f364a85543649fda23621d65035d8f80135d2ac593582d56735541c583535c065352c5bc1352a871634f5a8ff34b1ebf2349c32e33482b84e347febe2347ab70e3441319e3422af8e33fed9d133af252d33ab5f9133a2557d33a0c5fd3352c39633488212332092d73315346132efd1de32d8423c32b82aad32b0d2f13293c93d32865e7f328181fc327dfa0532698501325fc724322ea59131ce7703318250eb311bb38730f8a76830ea050630e893b330c18748
  | 7, 6 => 0x43fe618743f68e9f43ed5e42434e2aa4432d4a3a4305b75b428bfec142669154424cb66c421a610e41f503d841e6734e41dca50e41d1236f41af5a8141add9084128b85840f555e240b38b23406732c94062af314043898640383abf3f66c3a93f61959f3f3f760b3f0ca2f23ef440913ec2225c3e7ea2cb3e43a00d3df1af803dc4c6ca3dbcd7213dab0aa53da1925e3d8a41553d6d90453d4e2d983d3953f53cabcc2d3c799cf33c763adf3c2e3a943c2cc8ec3c1464d73bf15eaf3bdd40a63bbfd1513b8dcaae3b7246d03b614e5e3b56b80b3af7f12a3ae7c3353ae77a163aa6996f3a5a8dcf3a3fb75d3a15bdcf3a12801f39f0b0df39c3ebeb39ab11f4
  | 7, 7 => 0x4e8b04ec4e6d26c04e0ac3704e062f8e4e04f6154deb8f024daf738d4d745a754d5727714d23f2344d00fea84cdeec904cd089404cb0d6d94cafc42b4ca055284c83a5fa4c5cf5284c44d5cc4be803844bdc2bbb4b96cca04b5bdbda4b38e61c4ad8304c4a77870c4a2528ee49dd75b749b23141498c6bec4982a83a4974c047496638ed494dc8ea494aa0a1492d7257491384b748eba98648d1af4748a074f04873e2ea485aadf0484b38dc48471d16483e998a46ccef2a46c41dad468e74ce4634331746250cd246235d2a45cf858c4598f8e7458bae09455f45b645553f88450e38bb44f1bd3d44e89d0944e8105f44e2eafd44a83e89446036eb445e0ad8
  | 7, 8 => 0x58990b0c586e969a582e95fb5821f3d65810bbf3580195ae577cac4657105f8757070c4f56b5173b56b3e7e056b38935569d4a9c566cd1dc563cbfc755eca32755e5f96d55cf124055ac02c1556ef3b35566d9d9554d3e565506e36754ff352254aff8ce5497707f549072755476faa35442c4755422d80d5410e65d54101a5e53fe502253b74a9a537e628e536a91e2533d8a495336fdd752effc0552e892b3529eb8125283bea75249aa2d5229e09251f3d5ae51d1e6ce51bceae651a7b9e05141d9ee511e7b2551187d6150ffbcde5091884c507963dd50216f3b50145d9c4fce385c4fc893494f9dc3754f9b58fd4f9572af4f3dc68f4f3155844ebd8704
  | 7, 9 => 0x60946d55607aee0f602d75d8602730d05fe8db155fd6473d5fbd65735f57bf115f37d0405f0410315ef5e3255ef28c9d5e9287d65e7a70745e3190c55e21f32a5e087dba5e0501665dfd2e695de5ef405ddd122b5dd98a345dd449385d3864b65d2a089a5d095db55c8581a55c6f06355c45c1fc5c4423e25c09abb45bf9ce315beec3b25beaa7ec5bea40a25be9bf4c5bd7019d5bd210fe5bc1c96e5bb5aa935bac8a5f5b8b3dc95b70dd165b5bdba75b2f385c5b21f82e5b1afdf35b0e71645af9d14a5ae63bb05adb56825acaf7bb5a659f515a3f1ea55a25d2055a1bef2859fde2ca59d3124059b96e7759a76ea15998ce0d595a8fb5593190ac58bae348
  | 7, 10 => 0x6ac05b686ab70fe66a7750716a5d6d8d6a246d9a69837526697306c768cf74db68c9207468c8a28a67dfa94067cdcc3e67828600677f8e6c67506bad670e1cb866fc8cd366e94840669225b2668c1d896688032766545b96662ec624662ab787662772626623482a6602c52a66028f3c65f834e665a3f96a65a37ef76574781f6566451d653b971b6534f21a6522b22b64e7d4c564e4a61b643bb9366401096263d7187c63a10d95639973c2630a18df62edcbef62e1516562d1bbfe62c37339628ff35b627c9cab6261d50e6236c44d622f741e61f799d661f1b53461c56d4a61c4ca09615284dd612176f461207369610723526105ed1760b4ef9f60afac87
  | 7, 11 => 0x736600f473528da17318b35072fb49e772cc7d5d72b66a12725d131272562a0c724f2b1f721be5d9720aae9771ee1d6671deeb4971a14ffc7199e6aa71809d01715faa2e715f0c547154dd3a70dfdc7e70d40c7e70b1481870abd6ca709007b3708f8134708c04e0703d20ac6feafa706fe18a426fe02be06fc74e8e6fb99b076f0d31046edfc3786ed9ebf36eccc5766ec677196e93a4626e6618e16e295eb96def1a866de78ef06dc6791a6d85dfee6d5cf94d6d3864836cf2dada6cf2899a6cec92016ceafa406ce793366cc2c48c6ca2f2a26c8448876c4f90426c3955c36c0ef7276b9f19b56b7f01cc6b73e6246b47c2456b34f9f16b12ba756af39715
  | 7, 12 => 0x7d2177ed7caee35a7c8e66227c4de4f57bf4613e7bda38337bd4fcb57bc7bc8f7bb24fc07b92d5907b7157147b6994847b4e07a07b3f20127b2246947b205a2c7af6e92c7a9af9cf79f31e18794784407929a6147911f3f078cfeaa478c5d11c78af36c178a679a978a2fe2178975718788830f1786ac26e785591a8783dceec7818316778167233780b4f0077f5cd5477dab3ce77b14e727780824677805b8c776d562d76f2570576b79a6b76aa4bf8768628ac75eb62dc75b65fd375ae762f758df98c758401bd7567283f754a76b3753cd87c74ffc07c74f1ac8e74ae44da7480cfe8747e9d50746f70fc746f14e6746eb095743ee0ce73a2ad4573728860
  | 7, 13 => 0x8698f625868e9052868ac88b8687d549867f2035867d885d8647bd1d8645f25585d9911b85ad787d85ab29b3857a9b8085325e868505c93884f45e3c84e4168c84b16c7584a25f63848f9194847892e484554d61841fb4a5841b593183fc51d983bdb7d783b3d1098395fa12838fa9fc8386b1e2836a57f8835d25dd83134f6282c7909582bc655a82af60f182688dbc8266625e82649a208218446381ab1ba081a81155816145a28159c9f08142ead88141899c80c26a0880b062338096d1e380761e007f7740317f6643967f0d5c5f7ebd748f7eb5b3787e89b94e7e0913087dd76e347dd0fff87d7f39fa7d71db577d58310d7d475ee27d43dbcd7d3b79e1
  | 7, 14 => 0x8ff1716e8f89be728f4736618f212ce38f0d1f5a8eef412e8ec5d16a8ebddac68e8f31768e7adc4b8e6aeefe8e51afca8e446f9c8e2367cb8e112fb38dc931fe8dc6d0338db185918da15e9c8d4c72af8d44168d8d391bff8d32f1478d31ab898d2a907c8ce575f98cbb457b8bbbbc3d8ba7fbe18b7232308b7186288b4ec28a8b313f378b240d1c8a9f34e18a3a558d8a344baf89fc154189fbe1cc89d827e9898eedb2898c180c896d434e8959ec9e895177728949df0988dc4f8288db1f0e8889514788718ff1884a06e7880cee8687ef607b87e6404787c5dd0987bc1b07875bae168754db4c8746381b86e9adc286cc72ee86c2390086a6bff686a57798
  | 7, 15 => 0x9a0adbb499f0740999d72d4099d39a8b99a96ef6999e74a49964da9a993a630599229835991a769d9907b8ee98d5e95c9886f9ef988348d29876011e981f8bc4981c1dba97e1972497ad9c0c979656a297332a1496ec295d96c9855e96c3850396b6da3896a4174196908a20967128a0966c1a709631d63d960ed4269606b4f095ec4d45957ed42b95738f3a94cd206b94b35c5a94aba7e1949cb6d3937bc7e493456430933652cc9303171f92cbdb9a92581d029254013c9248a4349213dceb91d10b0191c827d0919a97cf91945fd991748ace912ca47d9113a2ba9110daea910866ae90faa97290f6c0a690efb96090bc028e907f140490779954903084ac
  | 7, 16 => 0xa2feb719a2ed63c6a2d4b0bba2d128c4a23c6f93a1d49452a1cdfa4aa1ca1c46a1c4a359a1bba7cca180e481a17419bfa14e09a6a144e972a13bc272a0fe42e3a0e5b9d8a0c97d86a0ba5741a05aed1ea03607f49fdc60179fc3045b9f7e5b969f73db939f28fb8b9ef5815a9e88e1079e522e459e18a1319dede79d9dbfc3e49d94ea5e9d8b78239d68ba619d65f69e9d487c209d1992669d0f26c79d0baa739cf785229cf576d99cbc98229ca0039b9c8253ef9c6c5b109c542b6c9c115c8e9c0cd8479beccdd89bab27c59b9549589b8ef1369b4c6b099b3c58519b0e5f319b0985389aff38ec9adddd159a9a9c9d9a8db0ae9a5d01ff9a552cae9a1ae87b
  | 7, 17 => 0xaba17a17ab983b43ab8d39dcab392a54ab2b35feaafa63baaac1d3c5aa858678aa5056b2aa1d5a1caa0b4670a9f47e91a9c70475a999d69aa9713cbba964a337a95088d8a93de178a92d13a9a8dbced6a89f6bfca82e5aaba7a34756a76876e0a7642426a7501816a736751fa71f4004a6d67604a699e0a7a6971700a696b787a67bea5ba66ecf14a668c145a6672961a638dc61a616e4bfa610798ba5f12649a5ecd2b1a5b70c88a5aa0983a5a74b17a5a23351a5894e32a556f62fa53e5d47a52edc54a52c2a0da51066fda4d55030a4d02f53a4cecc16a4cde5cda47572e7a450281ba44f2b4aa443ff5ca3d3bf86a3c6529da357bc29a355d875a3120dc9
  | 7, 18 => 0xb5a3bbd3b57b861fb574d8fab55bb435b5582c3eb54488cab4b86120b4b13997b47ea17ab4098ec8b3fe77f4b3dc40a1b350a29bb2df2d80b2de4f3db2b73e45b2b65ccfb27258d5b25f9167b25936aeb2115aa0b2050e1db1e2dbb3b1dab064b1d6f7a8b17be717b163bc1fb14d5fabb10c4537b0f7444bb096b845b03607c1afe89d7eafddf874afc067caafb0dd90afa095e0af7c2f46af6debc9af473628af2f0684aef18a41aee8334faedc33f9aec80526aeb1f0d4ae92901dae322b3fadf88a58adede56aadc0bf04adadf1bbad5ae6cdad49e388ad3007c6acf5c393ac9d4b7eac65e7a8ac5bd2c7ac52b293ac523555ac2a84c5abd1ae2fabc3169a
  | 7, 19 => 0xbf16cc31bf0c4115beb062d7be455becbe3316a8be14056cbe0edd4dbdc78934bdb05b7abdaed146bda6d551bd816734bd67066dbcf52ed7bc5c52a1bc53f60abc346a2ebc2492bebc1a0e58bc1792bdbbc864ccbbc3745abb3418a8bb08f23ebace1b3bbaa00935ba7e2584ba2a447dba1a5619ba0ae387b9b1511cb966b376b94cd0e8b9375b9fb9113bbdb89a4bd5b84bc6d0b84b57f0b8364a28b82e4e91b7e78a32b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb7774a5cb754e947b739b4d9b72c1aa2b71eda74b71603e4b6fad843b6d0dfbbb6a0808bb678c9cab6783b91b659775cb63c00ebb5f18713b5f12616b5ece8e1b5d99231b5a4d64f
  | 7, 20 => 0xc71ad989c694e9fcc65ac91bc639282cc61e73d1c5f8d7a5c5c6048cc5ba0898c5a0e8e0c59b4121c57678aac56630fac55a2346c54c0438c5464492c537b917c53386e3c53154c8c506b13dc4a55fa2c4a27a40c4a1cf13c47e3942c47709d4c45af3f8c4198dc8c3ede37cc3a503cdc3418c63c33afd29c3246cf4c31dbbbfc31497b5c2f96f19c2f55353c285137dc2589c56c24e5a2fc1ef4465c1e6d52bc19e8ce4c18d666cc18604b2c17e92afc16f202fc1609695c15d3254c14a74a5c1115faec0c99b53c0c41093c0b8bcd5c0b38eddc07bc497c05b6139c0560409c04ec98ac047c27ebff84702bfee87bcbfd91259bf96f89dbf7ad17dbf5f408a
  | 7, 21 => 0xd0c9ffecd0af28cfd07db22ed04e8caed045cd86d02833bad008803ecfcce651cfb91ec9cf03fb04cf007eb0cefcf6b9ce98c8f3ce860bb7ce85770ace3195c8ce2d735ace21b05ace18c81fce143b7dcdd53e1bcd9e3242cd96c8f0cd679067cd413f46cd3d5fe9cd37f8cbcd2dcdf1cd203388cd1e72efccf30174ccb0237dcc88d239cc669e25cc478247cc3dd6abcc15e770cb82671bcb7526edcb5fe99bcb48f4f9cb214f4fcb176c72cb03894cca148ff1c9ebfcccc9b8d592c994b0ecc945605bc91f10f5c90df1b9c8c84686c8bc9a67c8ab8a9fc871f6cbc861f688c854c46dc825cba5c7dde41ec7d6f5bac7adb006c75d741fc7383d11c731dc37
  | 7, 22 => 0xd92f797bd8d973fcd8c49050d8c02ba6d8b3a6c1d85153c2d8211faad7b762f6d7a28d68d79fc674d786c149d74fbb92d74b9fccd739dc77d72631afd723b091d71d3c72d6e6c563d6cee20ad69cffafd67fb7add66a4724d654ba97d64c5e49d6377cd4d633f60ad6037abbd600ba5dd5fe0f03d5d02e6bd5cb5d14d5669d3bd53383ddd5221d85d515bb5fd4e71ac7d4ac1907d4a27a0dd4a25d6ad4550fcad43ee6d4d42dbc0fd42cda16d4149cced40d082cd3dcceafd3bef083d39c51fed3984e2ad37de3dad37a674fd3628d8ed2bf91f9d275bea4d24a3b68d240b5b8d202a09cd1d3190cd174ff90d168923cd10a9143d0f9b3c2d0d19668d0ced0dd
  | 7, 23 => 0xe1d7d1d1e1a96f2de13de105e13c0a65e13b2f97e123dac1e10476d7e0f8803fe0f0d7fce0e4ca1ce0dd078ce0d06929e062fcdbe02fe6a6e02ea024e0277a65e01c9ac7dff0c459dfc005fcdf7e4a35df75648adf358e02deea97d0debaf748de92ec96de50faa1de4f43d2de096a95dda7b50cdd749ccbdd455094dd2554b7dd1950dedd191330dcc2863adc9f5b07dc730046dc203b73dc198727dc185a64dbef145fdbbe72bfdbbbd8b2dbb49797dba99926db8b9fa6db8828b0db80ec10db6325dcdb57c61adb3988a3dae8fa02dab1d0d2daa84752da706628da208f12da05f54ed9ec8cf9d9c5ebe6d9c529f5d9bea2ced969bdaed9541a87d940be13
  | 7, 24 => 0xea58daf6ea4dbb54ea410a85ea267ae4ea15d26bea0dd1faea010cc7e9f35729e9d6bf0ce9d2a346e9c8c069e99e7b6be95de944e93d17c1e8eb90d0e8bdf12de8b96856e8975068e892bc86e83f33b2e8314373e7f9ecdfe7e1bd1ee7ce666ee7759e87e7627b59e69c1567e696a1f6e668c321e603d098e5eb0704e5e99108e5d3c32de5abbc3ae592816be575d4bfe574d706e4d8d7a5e4d7559fe4d3fea7e4cb9d88e4adf424e49b19a4e485ba91e4687303e44e0aebe411372be3e35d16e3d9d697e3d48edae358905ce3006fe2e2a785dae2a5312be2a40986e293de15e25b2778e22c6feae2279065e2269ec9e2225662e1ed1569e1e899f6e1db59c8
  | 7, 25 => 0xf28e22a6f270447af264f621f254c6eff22eb883f1ee5b8bf1e5d68df1a46b17f14e7f90f0eb88a8f0ca90eaf0c94cbff0b3f493f0af8180f0a4b23ff0999919f0980234f008d9a9effe0a6fefd50b66efb97255ef9d6152ef5f6388ef5ca711ef3c85c6ee9f484bee667abeee5ea42fee5c41c7ee587d50ee50e382ee42a838ee10966dee0f2c2aede0a3acedc280a3edb5ee6dedb54efbedb1d2a7edaa811fed970a8ced853575ed7fca7aecfb6a2aecc76811ecb8e4d4ecb0f16cec8630b2ec581153ec1a5c24ec1a55b1ebf8487bebf2933deba62559eb7388ebeb477ce2eaf3ab7dead661aceac73b67eab89a10ea86bbddea72a264ea67d144ea5ac554
  | 7, 26 => 0xfb4c1dc1fb48fb2efb44f4a7fb3a3182faa06856fa7ade33fa72eb9afa6d2ca9fa0eb0fff9a1a99ef9573119f928661ef8e643b8f8d54773f8b68fc1f87f3635f85ab196f85763bff8534844f7f195c1f7e9b01ef7c4f1aef7aedcd5f7ae3510f7a0f4e2f77333cbf766e720f75b0221f6fc1b32f6d24ef4f6be1b59f6a6a6fdf65f197bf64e45d9f617cac1f5ef30d3f5ed564ff5d07cd1f5a78aebf55246cef51b9b1bf4f61812f4df953bf4c76597f4b52652f4a87c20f494a606f48dc47df4809262f4752f4af47418e3f4182a96f3e928d1f3c522d2f3b7e2a4f38b7a51f3667e36f3643e79f33ec79ef2f00546f2d5091bf2c866d9f2a5904bf293406a
  | 7, 27 => 0xffed5e5cffe094c3ffdf9f6affd52eb8ffb09ff9ff8e5b83ff68985bff49b02fff26c921fedb5971fe8323fafe6a0aaffe3e28e3fdd433f4fd9c6aa0fd3b8b21fd0886c5fcce3241fcb73987fc792c06fc6a6169fc5978d2fc38c45cfc09642efbdf11d5fb9fd784fb99fcd1fb8547f4fb71f144
  | 8, 0 => 0xc7be21b0c773f860c5d09e50c51f0e90c3965cf0bfe0a830bb540450b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a3509362f25092d7b59090539cd08f35af208f2a5d9088e2d48084ce464082f42f207c4f17b07a4118e078c230207778738074f5184072f7f9a06f8520306a7e25c069910f8068a0226068504fc0542e9eb04f8aa7204c06354048b09aa0455b239039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c0029f3d0302211b0c0207384501dbcf08017be39a012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1bfa5e071b7a5e6c1afe2ed51ac0a6871ab270b81a8e34071a8a871e1a69146e1a3c9bce19d9378519cec22119adf713194af0fa191da051190c087619056fde18f6971718d249fc18668b0217beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b9b2991398ef50137f559c13741cbf136e7e0313525e1413172ba712afea601297dbf812859ef0127e084312125046120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a0fc3b1df0f8b0a810f5b4b4d0f3ad1d20f0eb80d0ebf39420e5a47ce0dcb36fc0dadfa5a0d3268a60cd5cba30c96cc03
  | 8, 2 => 0x29c1469029bd37e2299e18fb292cd5a028f77bf628e43b1e28d33cda28c93b4a28c7ba93286ba29d283e128927b71d742788a41f2770017727335ae826e82b0126bb1858263c19f42629e4ba2617efd52603f20d25b09a142592bbe8254a64ef25050bbd24c6e285248ae71724582c84242898c82406283b23d66c0123c8f7f12386ef3922cbe4a522628db6224ab559213adaef211ed87820e76f1520d7c66920d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f233dd11f1de2f31f150aab1e1f0c7f1de9b2d51dc4a91f1d6cc1251d48f2521d29cf891cf51ab41ceb37d71cca14431cb620801c4f9d401c429a3b
  | 8, 3 => 0x360b263135d682b2357b3705352c5bc1351f28e73517af4534f24128342ef2dd3415ef49340a2dc333fa8a6f33af252d3380ffa7335439d7330fd5ca32f7a62632b0d2f1327bf053326090e2321af59831e4c1ee31caa44b31a90883316d48f4316461b031579351313616a930f8a76830ef0df930be63352fa0f73f2efb36e42efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d8fa4172d8ab2772d85324f2c76797b2c75d4d22c54b4db2c07c3d52be60a062b7606152b6edaf12b6276682b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b
  | 8, 4 => 0x443d19be4340ea8c4328eb01431145a442b3a25d4273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40bb7374404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f3c68383f2f8ff33eaffdf93ea9d6383e8e344a3e70b6583dd5d1c13db6d5af3d79f0be3d64d1663d421e443c82caf53c5a87423c4fa8a53c1a0eb13bef7fd43b7246d03b6409d33b6203c23ae77a163acd677c3ac240543ac0c3fa3ab903833a4adc8f39b5888339a231d33958a0f3394fb8b4392c4c5d38e1339038b5980338066d96379bce513799a41a37839df337599ab23758d8c136c21e2336b8da2f36703f89366502913621d650360eea82
  | 8, 5 => 0x52ffcd5b52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505146eedb50a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44eca5aec4ea4dd984e8b04ec4ddd2f934d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b53c2cf4a3e124249f943504982a83a4974c04748c49ed048812873487a726248729a87485d335648262bfc47fa03ff47b97a1f47aa8650479eb2bf4747e7a84729fcca4719203d467d24f34674aa7a466ebc01465f8381462e36a1460f732745f2116545c4a49d458bae09454ab35b451c491b44a1f9124464ac9d
  | 8, 6 => 0x6068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0070025efb95e65ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d5a6afc5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c4f4d0e5c19f3645c09abb45be9bf4c5bd7019d5b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed05ab1743c5aa50f235a659f515a5db14f5a3189ca5a04d7e259ae26245998ce0d58d9d41758afec955843cc1457d4acff57897d1857273c375709eed656cab36256bc14ea55b5695755802c59555817c954faa4b654e22ead5497707f548865cf547a381d544945c953f2a6e153af9a6d53a138d5536d36bc
  | 8, 7 => 0x6c9dac1a6c9c95426c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916ba28d866b6945db6ab65cf36aad1ab56aa6156169a020e96990f250698745fb696c7d4d6905f1de68cac957687693c66820446d67faecc967c38335679d2e7c670c27f966b03c9966a00faf668492776633c4bb661c891c65a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f837665386bc5650d018564ea79b1648b31c7640b0b2163edca6b63e0daa363c0dad3632cf89862e4a82462e1516562df2e226256236e623d59bb61cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c956119ebcc60de9ed7
  | 8, 8 => 0x7947844078e8b0d578bbf1df789c2ad678684b4e781bbe8877f911f87780824677666fac7761408c775fe21d7703944876f5200b7665f6b47656ba3b763fb6b17610422375ae762f75a33844757993917546e97a7506df3b744b2fc67433b9e77432ac4a74202eff741e585273f2d57473effae773d6544573c806ee739aba4d737e3fee736600f472f0848b7261ed79723112c2722f1a60716e180b712eded37124643071219ea570c409cc709f29e0709007b3703826c06ffb47d66ff842d26fed42076fe72bac6f08a1796efb5b9c6ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d8
  | 8, 9 => 0x85618e778529b7e684f45e3c84c7ef0684a4eb09848e733984833e2e84554d618379858d8335bccb82bdd06b82912c538245fc6c81a96b4a81825f16817a4a498147473580f8674380bf2f298096d1e380761e00805cdfa18059a252800163fe7fe33ba27fd0a08c7f4e6f717f4caa8d7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7e22d36f7dbe67387cd1c3137caee35a7c9d6db97c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479d6d6de796de2c7
  | 8, 10 => 0x92b76c1d926d21cf925f47ca924c0e4492271bc392251e76920cf37f916cbbed913ca0a890f3b9b090bdf75290bb5efa904481bd9016997d90063eec8fd5b8278fac9e2b8f7e85b78f0d1f5a8ebcff4e8e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518cbb457b8ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378b240d1c8af699a08af104c38abc432d8a80765f8a59084f8a31c07589e55ab8891d8b73890870db88895147887fc317887d9a7e8836d17687d44ae6878f7c00873e4523873abcfc873a781286b12f5d86b0ee8f869920c38679d8ee866a8faf863e8dca85e9baae
  | 8, 11 => 0xa250b03aa22ad984a1f93924a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f7083209eb0b8559e7fde839e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9c35912b9b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c29980045f99563c299953801d98a02c339856c76d980b9786973ed5bb973e1753971d1063971b78fa971576b396f806e596bfd52d9676bde99631d63d961097e395f6170295beaa369575775e9501a085946db52f9462b9ff943c37c093ef512a93808039936e5d7d92e0a5cc
  | 8, 12 => 0xaec42586ae42d19aae0204a9adeac070adb40031ad3efc7bacfa78fdacf5c393ac857047ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285aae6729eaaab0016aa913bfaaa8f5ebaaa83b7faa9dcb0daa9167427a89c5e09a87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a34756a7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a54897d8a53e5d47a4df6420a4c972f6a4c3c76aa4c18116a4bc5e18a493f4f9a46f7ccda443ceb6a3d3bf86a3bc95ada3a5a005a34e479da34944c9a2dc573ea2bcd0bba2b5914ca2856c09
  | 8, 13 => 0xbda79e73bd29a123bceb6dddbca839f7bca76cc7bc61b383bbec2fc5bbe65413bb73ec4ebb314856bafd5248baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0d321fb9b6b765b9a197a3b9797ea2b94a71c2b91eec95b917cd8fb91526ddb8acea46b8a6039ab893fc46b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db64c94f2b574d8fab54ee1f2b5416367b4bc9425b3a73663b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770b2fefee4b2f97e81b2eae545b288bb04b2840b19b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb066533bafe6373aafb0dd90afb0ccd5aedf1bd4
  | 8, 14 => 0xcbf52518cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944ca6f605dca247a61c9ebfcccc9c2ec3ac95ae30ec9544dabc93813c2c9317ce4c88e04d1c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc712a95cc6ac745fc665ab70c65c11b6c5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c401c7bcc3fbbc62c3de79fcc397ce49c3951c46c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c18d666cc13ca045c1162fb5c0b1d38bc05ae385c01f313fbf604b5fbe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bde04f65bdadf2e6
  | 8, 15 => 0xda3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d886ad6cd85153c2d7a55292d76b586dd7575791d744e4e4d70629ebd702bf77d6d9413cd64c5e49d6069045d5a17579d56e1b5dd56ac50dd54d50f2d544fd3ed4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd35e22d2d3261dd9d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd1bae1c4d170931fd134612bd0cad57cd0a58c92d08ef8b3d0198869cfe6e6c3cfa4cb5dcf7e006acf2bfc21cf0f4546cee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cd12eb77ccf611f9cc498e70
  | 8, 16 => 0xe79942e3e7919837e7484ecae6ede709e6dd75bfe6c9add1e6b6c017e6666fb2e646e807e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c69a9de48b24f7e4491768e3e7eb29e3db6be9e39c45fae3006fe2e2b31bb3e2699555e1daa23be1b418c1e15a8946e145aa89e11b01c6e10884fde0ad28e6e052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc730046dbcd82d2dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3da67937eda3e4308
  | 8, 17 => 0xf50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f43ab31cf412b20ef3f7ad9df3e99500f39a63bcf2d80fa1f2d2750bf2becd6af29d48ebf28e22a6f2721ab8f2301733f22eb883f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef07ed1b1f02010b5ef8f5aa1ef602a22ef56e089ef463ff4ef3c85c6ee9ef714ee5c5056ee48f08aee43f5cfee40ed3bed529dd5ed4cb68ced235708ec628b55ec49cb77ec02065cebd29a6deb9a0147eb6e52dfeb5d2db6ea5ac554e9f35729e9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae8975068e815afe5e7b46f4be7ab06f8e7a23e5e
  | 8, 18 => 0xffa59132ff42f187ff26a433ff11ddb5fea82cddfe27bbcafe2600bafe1aa226fe02d276fdcbb131fdae81a5fd95197efd7c02acfcfd74c7fc959272fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb6d6566fb443382faea3f8cfa3b72c5fa15893bf9305a69f891dd94f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7705476f6ba45b7f6b1a46cf65a6128f617cac1f5fca222f5e2e823f5d284e5f5b7f4c5f5a78aebf589f083
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8cbb457b85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f00000000000000000fcfcfcfcf0f0f0f0cccccccc00000000eeeeeeeeaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00eeeeeeeeaaaaaaaacccccccc00000000fcfcfcfcf0f0f0f00000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000fff00000fff00000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffcccccfffccccc0000000000000000
  | 0, 2 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000cccccccc00000000cccccccc00000000ffffffffffffffff000000000000000000000000ffffffff00000000ffffffffccccccccffffffff000000000000000000000000ffffffffffffffffffffffff
  | 0, 3 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ff00ff00aa00aa00ff00ff00aa00aa00aaaaaaaa00000000aaaaaaaa00000000cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00ffaaa0aaa0aaa0aaa0aa00aa00aa00aa00ff00ff0000000000ff00ff0000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa0000000000ffffffff0000ffffffffffffffff0000ffff0000000000000000000033333333333333333333333333333333ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 5 => 0xfff0fff0fff0fff0ff00ff00ff00ff00fafaaaaafafaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ff000000ff000000ff00000000000000ffffffff00000000ffff000000000000cccccccc00000000cccc000000000000fafafafafafafafafafafafafafafafaececececa0a0a0a0ececececa0a0a0a0
  | 0, 6 => 0xffccccccff000000ff000000ff000000ff000000ff000000ff000000ff000000ffaaffaa00000000ffaaffaa00000000aa00aa00aa00aa00aa00aa00aa00aa00cccccccc000000000000000000000000ff00ff0000ff00ffff00ff0000ff00ff000fffff000fffff00ffffff00ffffffeeeeeeee00000000eeeeeeee00000000
  | 0, 7 => 0xfff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccc00cc00cccccccccc00cc00fcfcececf0f0a0a0fcfcececf0f0a0a00f0f0f0f0f0f0f0fffffffffffffffff
  | 0, 8 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f011111111555555551111111155555555ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccccccccccccccc888888888888888855555555555555555555555555555555
  | 0, 9 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffcfcccccfcfccccc0000000000000000ffff0000ffff00000000ffff0000fffffff0fff0fff0fff00000000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 10 => 0xf000f000f000f000f000f000f000f000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffff0000aaaa0000ffff0000aaaa00000000000000000000ffffffffffffffffffff0000ffff0000ff00000000000000ffffffffff00ff000000000000000000
  | 0, 11 => 0xffff0000ffff0000ffff0000fffff0f00000f0f00000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fafafafafafafafa00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0a0a0f0f00000f0f0a0a0f0f00000aaaaaaaa55555555aaaaaaaa55555555
  | 0, 12 => 0xf0f0f0f0f0f000000000000000000000cccccccccccccccccccc0000cccc0000ececececececececececececececececcccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffccccccffcccccc00000000000000000000ffffffff00000000ffffffff0000
  | 0, 13 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000aaaaaaaaaaaaaaaa5555555555555555fcfcccccf0f00000fcfcccccf0f00000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaa8888888888888888
  | 0, 14 => 0xffffccccffff0000ffffccccffff0000cccccccccccc00000000000000000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0fafa0000fafa0000fafa0000fafa00005555555555555555fffffffffffffffffffcccccfffcccccffccccccffcccccc88888888888888888888888888888888eeeeeeeeeeeeeeee0000000000000000
  | 0, 15 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffff00f000ff00f000ff00f000ff00f0000000ffff0000ffffffffffffffffffffcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 1, 0 => 0xffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00000000000000cccccccc33333333cccccccc33333333ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f0000099999999999999999999999999999999
  | 1, 1 => 0xcccccccc88888888cccccccc88888888aaaaaaaaaaaaaaaaaaaa0000aaaa0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfc000000000000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffaaaaaaaaaaaa0000aaaaaaaaaaaa00003333333333333333ffffffffffffffff
  | 1, 2 => 0xff000000ff000000ff000000ff0000fcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaa5555aaaa5555aaaa5555aaaa5555030303030f0f0f0f030303030f0f0f0f0000ffff0000ffffffff0000ffff0000
  | 1, 3 => 0x333333333333333300000000000000001313131313131313131313131313131333333333ffffffff33333333ffffffffffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00ffffff00ffffff00ffffff00ffffffffffffffffffffffff00ff00ff00ff00ffff00ffffff00ffffff00ffffff00ff
  | 1, 4 => 0x33333333000000003333333300000000ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff033333333333333332222222222222222fffff0f0fffff0f0fffff0f0fffff0f0ececececececececa0a0a0a0a0a0a0a0
  | 1, 5 => 0xccccccccffffffffccccccccffffffffffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffff0000ffff0000ffccccccffccccccffccccccffccccccfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffff0000ffff0000ffffffffffffffff
  | 1, 6 => 0xccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000ccccccccccccccccffffffffcccccccccccccccccccccccccc00cc00cc00cc00ccccccccccccccccffffffffffffffff33333333333300003333333333330000ff00ffffff00ffffff00ffffff00ffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 7 => 0xffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffff00cc00ff00cc00ff000000ff000000cccccccceeeeeeeecccccccceeeeeeeef0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555505550555055505550555055505550ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000
  | 1, 8 => 0xcccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0000000f0000000
  | 1, 9 => 0xf0f0f0f0f0f0f0f0000000000000000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffccccccccccccccccffff0000f0f00000ffff0000f0f00000ff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff
  | 1, 10 => 0xffff0000fafa0000ffff0000fafa0000ffffaaaa00000000ffffaaaa00000000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffccccccff000000ffccccccff000000ff00cc00ff00cc00ff00cc00ff00cc0000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000
  | 1, 11 => 0xff333333ff333333ff333333ff333333ccccccccffffffff00000000ffffffffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000
  | 1, 12 => 0xdddddddd55555555dddddddd55555555f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f0ffffffffccccccccffffffffccccccccffffaaaaaaaaaaaa0000000000000000ffffffffffffffffff00000000000000cccccccc00000000cc00cc0000000000
  | 1, 13 => 0xffffffffffffffffff000000ff000000aaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555555555550000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505fff0fff000000000fff0fff000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 14 => 0xff00ffccff00ffccff00ffccff00ffcc1111111111111111111111111111111100ff00ff00ffffff00ff00ff00ffffff33333333ffffffff00000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccdddddddd
  | 1, 15 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffffffffffffffffaaaaaaaaaaaaaaaacccccccc00000000ffffffff00000000fffffffffafafafa000000000000000033333333333333333030303030303030ccccccccffccffccccccccccffccffccffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 0 => 0xfff0ff00fff0ff00fff0ff00fff0ff00000055550000555500005555000055550000ffff0000ffff0000000000000000f0f0f0f0f0f0f0f0fafafafafafafafacccccccccccccccccc000000cc000000aaffaaaaaaffaaaaaaffaaaaaaffaaaafafaaaaafafaaaaaf0f00000f0f00000ecececec00000000ecececec00000000
  | 2, 1 => 0xccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaa00333333003333330033333300333333eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0000000f0000000f0000000f00000005555555555555555550055005500550055555555550055005555555555005500
  | 2, 2 => 0x303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ffff00fa00ff00fa00ff00fa00ff00fa00ffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaaa000000aa000000aa000000aa000000ff00aa00ff000000ff00aa00ff000000
  | 2, 3 => 0xfffff0f000000000fffff0f000000000fefefefefefefefe000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000ecececececececec000000000000000000ff00f000ff00f000ff00f000ff00f0
  | 2, 4 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000cccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaa0000000000000000eecccccceecccccceecccccceeccccccff000000ff00ff00ff000000ff00ff00
  | 2, 5 => 0xfcfcccccfcfcccccf0f00000f0f00000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffaa00ffffaa00ffffaa00ffffaa00
  | 2, 6 => 0xffff0000ffff0000cccc0000cccc000000cccccc00cccccc00cccccc00ccccccf0fff0fff0fff0ff00ff00ff00ff00ffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ff00ff00aa000000ff00ff00aa00000000003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 7 => 0xaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefffcccccfffcccccfffcccccfffcccccf0f0a0a0f0f0a0a0f0f00000f0f00000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
  | 2, 8 => 0x3333333333333333000f000f000f000f00ff00ff00ff00ffffeeffee00000000ffeeffee00000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaccccccccffffffffffffffffffffffffffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000fcccccccfcccccccfcccccccfccccccc
  | 2, 9 => 0x55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffffffff00000000ffccffcc00000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffeeeeffffeeee0000000000000000cc000000cc000000cc000000cc000000faaaaaaafaaaaaaafaaaaaaafaaaaaaafff0f0f0fff0f0f0ff000000ff000000
  | 2, 10 => 0xffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffcc0000ffcc0000ffcc0000ffcc0000ff00ffaaff00ffaaff00ffaaff00ffaa
  | 2, 11 => 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaafcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccfffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aa
  | 2, 12 => 0xff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0ffffaaaaaaaaaaaaffff0000000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc000000000000000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00
  | 2, 13 => 0x333333333333333333003300330033000000fff00000fff00000fff00000fff0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f033333333333333333333000033330000ff00cc00ff000000ff00cc00ff000000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff00000055555555555500005555555555550000
  | 2, 14 => 0xffffaaaafafaaaaaffffaaaafafaaaaaff00ff00fff0fff0ff00ff00fff0fff0ffffff00ffff0000ffffff00ffff0000ccccccccfcfcfcfcccccccccfcfcfcfcffcccccc00000000ffcccccc00000000ffffffffffffffffff00ff0000000000ff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00
  | 2, 15 => 0xff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ff00ff00ff55ff55ff00ff00ff55ff55ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000
  | 3, 0 => 0xff00ff00aa00aa00ff00ff00aa00aaf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000f0f00000f0f00000
  | 3, 1 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fcccccccc88888888cccccccc00000000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa0000
  | 3, 2 => 0xfffffffffff0fff00000000000000000cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000ccccccccc0c0c0c0cccccccc00000000cccccccc00000000ccccccccccccccccff000000ff000000ff00ff00ff00ff00ff00c000ff00c000ff00c000ff00c000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 3, 3 => 0xffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff00ff00ff00aa00aa00ff00ff0000000000ffffffffaa00aa00ffffffffaa00aa00aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300aaaaaaaaaaaaaaaa8888888800000000
  | 3, 4 => 0xcccccccccfcfcfcfcccccccccfcfcfcff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffffaaaaaaaa0000000000000000ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 5 => 0xff00aa00ff00aa00ff000000ff000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffff000fffff000fffff000fffff000fffffeeeeaaaaaaaaffffeeeeaaaaaaaaff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000
  | 3, 6 => 0xfcfcfcfc00000000fcfcfcfc0000000000000000555555550000000055555555ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee3333333300000000ffffffff00000000ff00aa00aa00aa00ff00aa00aa00aa0055555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa
  | 3, 7 => 0xffccffccffccffcc0000000000000000ff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 3, 8 => 0xff008800ff008800ff008800ff008800ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 3, 9 => 0xf000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000eaeaeaeaeaeaeaea0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0cccccccccccccccc00cc00cc00cc00ccff00000000000000ff00000000000000ffffff00ffffff000000000000000000
  | 3, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaa000000aaaaaaaaaa000000ffffffffff00ff00ffffffff00000000
  | 3, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff1515151515151515151515151515151555555555555555555555555500000000ff00a000ff00a000ff00a000ff00a000ffccccccffcccccccccccccccccccccc0505555505055555050555550505555500000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 3, 12 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000ccccccccccccffffccccccccccccfffffcfccccc00000000fcfccccc00000000ffff0000ffff0000ffcc0000ffcc0000cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fff00ff00ff00aa00ff00ff00ff00aa00
  | 3, 13 => 0x33333333222222223333333322222222cccccccccc000000cccccccccc000000fffcfffcfffcfffc0000000000000000ff000000aa000000ff000000aa000000f0f0f0f0f0f0f0f000f000f000f000f0ffffffffffffff000000000000000000ff000000ff0000000000000000000000ffffaaaaffff0000ffffaaaaffff0000
  | 3, 14 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000
  | 3, 15 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 4, 0 => 0xff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00fffffff0f0fffff0f000000000000000000000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 4, 1 => 0xff00f000ff000000ff00f000ff00000000ff33ff00ff33ff00ff33ff00ff33ffffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccf0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc
  | 4, 2 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc0055005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ff33333333000000000000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 4, 3 => 0x33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 4, 4 => 0xaaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000ffff0000ffff0000aaaa0000aaaa0000aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 4, 5 => 0xfcccfcccfcccfcccfcccfcccfcccfcccffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccfcfcfcfcfcfcfcfcccccccccccccccccfafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0f00000000000000000fffffcfcfffffcfc0000000000000000
  | 4, 6 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafaaaaaaaaaaaaaaaaa
  | 4, 7 => 0xffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000
  | 4, 8 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 4, 9 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 10 => 0xffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffccffccffccffccff00ff00ff00ff00fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000
  | 4, 11 => 0xee00ee00ee00ee00ee00ee00ee00ee00fffff0f0fffff0f0ffff0000ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaafffffffff0f0f0f0ffffffff00000000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0
  | 4, 12 => 0xffffffffffffffffcccc0000cccc0000fafafafa00000000fafafafa00000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000f0f0f0f000000000
  | 4, 13 => 0xfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000
  | 4, 14 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfc
  | 4, 15 => 0xffaaffaaffaaffaaff00ff00ff00ff0055005500550055005500550055005500ffffaaaaffffaaaaffff0000ffff0000ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c022222222222222222222222222222222fffffffff000f000fffffffff000f000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 5, 0 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 5, 1 => 0xffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00
  | 5, 2 => 0xfffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff0055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 5, 3 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 5, 4 => 0xfffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0
  | 5, 5 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000
  | 5, 6 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 5, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa30303030303030303030303030303030ffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4028070300b50100a0240801d40400c02000055010030080601540400c02004005
  | 6, 0, 0 => 0x3c0e0340909c1860100a0380d09813600c25038140901360080e0340908c22603c020380908418605c020380d0241560102007c0d07813600c1d0381407013603c020381b024186010030381a02413605c020380d0540b603c190380d02418605c160380d0241560100a0381402413600c020241201c1160400f0080e034096
  | 6, 0, 1 => 0x1036038220300b600c35038140d013603c020380906033600c320380d0241360100e034090c413600c1d03830034136010030bc070300b6010030080e0b80c60100309c070300b60ac0e0340909c22600c190b40d02418603c2c0380d024186010030640901c0c60ac02038090842260ac020382a02422601003008290a0136
  | 6, 0, 2 => 0xc4503409110076010030080d10c13601003008421040b60100a0344004c076010030081401c0560103f0f80d0241360ac020340908807603c020380d0f418605c020383c02415603c0203409060076010030080d0000b6010030083b01c0b600c250383a09013601003008390241360e00400c020300b6010030dc0e024136
  | 6, 0, 3 => 0xc021340d02413605c020380d1001560100a0380904c0c6010030080e1300b600c19034090600760ac02038140242260100a0242104c076010020380d0244b603c020381402418600c450380d0244a6010030080901c116010030d84712413605c360380d024156010030083d01c0c6010030380d1201360100300847118136
  | 6, 0, 4 => 0x1003008070cc0b600c020380d1601360100311c4909c13605c0e0340909c1560103f15c0d15813605c0203809084156154030080e034096010031500d024136010530081f034136148040280d024076008510380d0241860280e0340904813600c2503409140076010030084101c0b613c170080e034156010031380e034096
  | 6, 0, 5 => 0x100203864024136010030084700413605c0218c0d024156010030086201c0c61480400c0211c4960100a0342604c07601003008091840760080e0340918013605c02034090540760100217c070300b6010361780d1741360ac0203409168226010030085c16c0c60100a0500904c07603c0203409168186010361640d024136
  | 6, 0, 6 => 0x1b8020380d02413605c020380d0546d6010030080e0346c6010361ac0e0241360ac6a0380d024226010360242201c0c605c02038140241560100a0380d02413601003008691a00c60ac02038090880c605c02034090546760ac02038660242260100a0380d04c0b60100d0243104c07603c02038090600c6010030740e194136
  | 6, 0, 7 => 0x10770d84702413605c0203809054766010361780d1d41360100300849018136010030741f03413601003008420300b601003008140000b6010030d809184076010361d00d1701361cc0400c0201c0c60103607c0d078136010720280e02413601003008690300b6010030087101c70600c02048070300b6010021bc0d024136
  | 6, 0, 8 => 0x10030084704c0561f4170080e03409603c020380d024186010030380d0247c60100211c4917c1360ac020380d0880b60280d0241204c0760107b1780d1741361e82b0080e03409603c020380d0600b605c0203409168156010030086801c0c6010030080e02479601003008780241360100a0241301c0c6010030080d01c056
  | 6, 0, 9 => 0x10030080d024866010030083b18807605c02038090540c600c450f80d0244460100e03409214136008840380d02422600c02038830241360100a0380d100136114820380d0244460ac022040d02422601003008070300b6010030080e2001360ac020380d0242260080e034091fc1860080e034091f8156010030084904c006
  | 6, 0, 10 => 0xc1d0388f0701360d8840380d024226148040280e034096010030d8070300b60ac020380d2382260ac360380d024226010030088d2300b600c0e0340922c1360108a0380d02413605c020380d2241562200400c0201c0b603c360380d0241860100a0341301c0b600c020380d02487600c0211c490481360100a03809084136
  | 6, 0, 11 => 0xfc450380d024136010020380d24813601003008492441360ac020380d10022603c020380d100186010720280904c076010900080e03409603c020b40d0241860100f0080901c0c6
  | 7, 0, 0 => 0x10030080d0249b04dc030380d0249a048137010032640d0245a111c040080e0340917c15700c36034091681204dc0400c0e06c0909c137010980380d0249704dc04008960380917c137010030d80e0501302dc0400c020384004c33700c0211c0d0241204dc040080e1240d17c13701003008950242101dc9403c020380d02418700c0e0500909c1204dc0400c930080d024137
  | 7, 0, 1 => 0x100328c570242104dc0400c0e0244109c137010030080e024a204dc042840217814024137010030081f0344004dc0400c0203809280137010032540d0242701dc0400c020345a04c0b7010030580d0245a04dc0400c020245a04c9f7010030080e0249e04dc0400c470500909c13701003008092745a04dc03008450380904c0c70109c0d80e0340904dc52010030080d1a4097
  | 7, 0, 2 => 0xcac0d80e0241204dcab00c022a8a90241372a0040d80e0340904dc360380d0245f0481371480400c020b40d025c0400c020380929c137010030082d0343d04dca600c2503814024137010030080e03413015c0400c0e0242109c137010022080d0245a04dca500c020380d0241371f40400c020380d025c030080e03424048137010030080d1001301dc03008a40380d048137
  | 7, 0, 3 => 0x10030080e0348c02dc000100300847124136000170080e0340905580400c02038142381372cc520100300809169c0400c02038092c813701002038092745f04dc0400c2f03809084137010b10340917c1301dc030080e2c07104813700c0e2bc0909c1204dc042b4020380d238227010030d80e0500904dc042b8200380d078137010990380d0245f111c042b4360380d024227
  | 7, 0, 4 => 0x10030080e2dc0904dc0400c020380904c4c7010032b0020381302dc0413c030080d04c0772d8170080e0348904dc0403c02038140241371480400c020380d101c040080a0380d02413700c020380d2241204dc040080e0345f04c0b7010030080e23c4004dc04008090845a17c1372d40400c020380904dc040580e0340917c137010020380917c1327dc0400c36038b4024137
  | 7, 0, 5 => 0x10032f40e0340904dcb3148040080e0245f72500400c0202407031c520104f00c020380d700c02038bc0241204dc52010030080e1940971480400c0203409109c04034091682717c137148042c40e0340917dc0400c022ec0d0241370103f0080d0241301dc0400c0218c0d100137010030080e034ba04dc030080e2e409048137010032e00e0340904dc0400c021005a04c0c7
  | 7, 0, 6 => 0x10023048d0245f04dc0400c7b0380d100137010020380d0245f04dc040385e03409268137010030d8c00340904dc0400c36038af024137010030082104c0702dc0400c020380d024bf7010020384017c13031c0400c190340904c077148040fc020380d025c9400c020b40d0241872ccbe1480400c02039c0400c020340901c7072cc0400c0203809031c0400c020386804c0c7
  | 7, 0, 7 => 0x220030080e0241204dc52010030080e0840b7010030342704c0702dc52010030640e034097010030640e0343d04dcc22cc0400c02024137010033100d024c304dc030ac020380d238137010022040d0245f04dc0400c0206c0904c077250030080e03440061cbe010030080e03413700c2b0d80e0340904dcc21480400c36034097010032b0020380904dc03008140241204c077
  | 7, 0, 8 => 0x10030081f0242104dc0400c0e0242704c337010ca0d80e0340904dc0400c020381b0f4137010030bc0d04c0702dc042b0360385e024137010c90380d0245f04dc0400c02038090540c700c02034401681204dc040080e3200931c13701003008141a40904dc5200c0203814024127010030380d024c604dc0400c0203409314137010020f80d0245f04dc0400c020380d04c2e7
  | 7, 0, 9 => 0x298030940e0e80904dc52010030084705009700c362100e0340904dc0400c3603840084137010ae0080d0785a04dc0400c020341302ccf71480400c0e0342702dc0400c020242104c077010ce0d80d0245a04dc7a010360380d024137010cd0080e03409089c0400c020244104c077010033300e0340904dc0400c02038cb1a00c7010360380d02418089c52010030080e06c097
  | 7, 0, 10 => 0x80e0344017c1204dc0400c020386604c0b70100334c020380904dcab008aa0340917c1371480400c0203809105c0400cd203409168137010030d80e0e80904dc030d80e0241204c0c70100307c0d0242704dc0400c0e0340934413700c022bc090481301dc030080e03468048137010030080d1585a04dc0400c020b414024137010030080e03409341c043380e03409268137
  | 7, 0, 11 => 0x10d70080e0340904dc0400c02038b4100137358030080e0500904dc9400c190380d024187010030080e04c0c02dc38010030080d04c0b7010030580e02413031c0400c0203814100137010360380d04c2202dc52010030080e024217010030340909c1301dc0400cd535009168137010ad0080e03440089c0400c020383d0841370409400c020380d025c0400c99038091100c7
  | 7, 0, 12 => 0x1002038dd0345f04dc0400c0e0343d09c137010033700e0340904dc0436c030080d024137010020380d1585f04dc04008820380904c0c7010030380d1009704dc520100328c57034097010b1038140245f04dcda00c020380d024137010d90080e3601302dc03008960380904813700c02038490341204dc0400c0218c09084137010ce2b0360380904dc5200c02038af024127
  | 7, 0, 13 => 0x10d5038d40245f04dc0400cac3480e024137010030245a09c13031cb605c020380d024157010d20380d0245f04dc0300845038e00241370104f00c020381404dc030080e034090481570100337c360380904dc0400c020380937813701003008140244204dc0400c020340904ccf71480400c0e0340909dc9400c020381b024187010030388f0242704dcb3010030d80e024137
  | 7, 0, 14 => 0xce90080e0500904dc040d80e0340904c227010030083c0245a04dc0400c7b038090841373a00400c020380d04dc5201002034091685f70103f0080e0500904dc0400c02038e70501370100318c0d0242704dc04008e603409394137010030d8e40340904dc52010030bc0e03409738c03008140245a04dc0400c020380d04ce2701003038490502704dc0400c363840e034097
  | 7, 0, 15 => 0x100e0242717c13031c0400c022040904c0c700c990380d02412111cc21480400c02034407010030d80e2a40904dcec00c020381c084137010021440e0340904dcc201003008eb034097250030080e02421061c0400c02038cb0300b7010031a80e0341302dc0400c02038af100137010030085e0345d04dc0400c0220466024137010030080d170ea04dcbe1480400c020345a7
  | 7, 1, 0 => 0x250030380d02427061c0400c020f80904c0c7010030080904c070cdcb605c020380d04c0b72d8170580e0340904dc030080e0341204c0b7010030080d0249104dc03008090845a04813700c160380d0241204dc030080e0241204c9f738c02038140245f04dc0400c02034ee168137010030080e034133b5c030080e0249d048137010030640e0500904dc030ac020380d100137
  | 7, 1, 1 => 0x10030740e0344004dc0400c0211c0d04c0b7010030080e024133d1c0400c0e0502704c0b7010030080d024f304dcbe010030080e034f27008820380d0241204dc0400c020ec091681371480400c020340702dc043c4020380d0241372f852010020380d17dcec00c0e0341c09c137010030080e3c00904dc040080e0f00917c137010023bc0e03409089c040d80e1780904c0c7
  | 7, 1, 2 => 0x10f70380d0245f04dcc2010020340917c1370080e0242117c1204dc0400c0e0349a04c0b7010030080e03489055c040080e034ee17c137010030080e0ec6204dcb3148030080e024127010030080e1c4f604dc0400c6a0380d024137010030d80d1681302dc0400c02254140240771480400c02038090cdc0400c0e034093d413700c0d0245a09c1204dc04284021780d174137
  | 7, 1, 3 => 0xc020380d0241204dc0400c360380d3f40b7010fc00c020380904dc0400c020380d024fb7010030d80e024a704dc0400c360380d174137308be010030080d04dc0400c020383a10013700c020384004813031c0400c02038093e81372ac03008aa02413031c0400c02038f9024137010030d80d1001301dc0400c6a2040d024137010ad0080e02421089c0400cf803834084137
  | 7, 1, 4 => 0x1003038090849704dc52010030080d024077010ae0080e07813031c0400c0223c0904c0770380d0242717c1204dc030088103409048137010030080d0f41301dc04338360380904c0c7010030080e4040d04dc0400c0203900024137148043fc030080e025c52010030081f0340972d8170080e0340904dc040080e0ec0917c13700c023048d0241204dc0400c0e034093f8447
  | 7, 1, 5 => 0x1003008490501301dc040080e0341e41813700c020f80d0241204dc040d80e0340904d0571480400c024100d025c0400c020385604c0c701003038140242704dc0400cac0d80e04c0b7298030940d0245a04dc0400c3603903024137010030080e0350204dc52010030d80e034407010360380d17c1302dc042b40e0340909c2270100328c570500904dc0400cb10380d100137
  | 7, 1, 6 => 0x10030080e0350904dc52010030080e23c0971480400c020380d0f5c0400c020380d420137250030080e024180cdc0400c0e03409268137010030bc0e0500904dc0400c020348e168137010030580e0348904dc360385e03409048137010033480e02413031c0400c360340916813700c020380d0242304dcb3010030080e10013701003038b40242704dc0441c360380d024137
  | 7, 1, 7 => 0x298250380d0245f04dc040080917c1301c0c701003354d20380904dc040080e0345f438137010030800e0344004dc5201003008630340971480400c0203849051c03264450380d024447010030080e0250d04dc0400c360380d1881371480400c020245a031c04364d2038d8024137010030080e0350c04dc0403c02034091681370100342d0a0340904dc04008140245a17c137
  | 7, 1, 8 => 0x250030080d0241801dc040080e0348e17c137010032b0360380904dc0400c024500e024137010030080e2a44004dc0400c0203913024137010030080e0041404dc040d80e0340917c137010034480e0351104dc0400c7b0340904c077010034400e0340904dc03008450380d04c0b700c2b0080e0242104dc52010030090f03809700c2b0080e0a80904dcc21480400c02024217
  | 7, 1, 9 => 0x10030081404c0702dc0400c020340946c137468030080e0340904dcae0080e0341e04813730852010030340909dcce0d80e03409048137010030080e02413465c52010020380917c0c7010030380d0251804dcec00c020341c04c077008452080e0340904dc0400c0e2bc0909c1372f80400c360380d04dc0400c022340945c137010030380d0251604dc0400d150380d024137
  | 7, 1, 10 => 0xcd5038d40241204dc0400c020380d0251e72200400c020381302dc030080e03409474137148ec00c020380d071c033480e034090481373b0030080e23c1c04dc0400d1c0380d024137250030080e0343d061c030080e3740d04813700c020380d1581204dc0400c1d03809084137010030080e2e40904dcbe1480400c020380c71480400c7b0380d025c030ac0e0340909c137
  | 7, 1, 11 => 0x4940400c020380904dc0400c0207c1402413701003490020380904dc0400c020380d48c137010030080e02522031c0400c020242201c0c7148030080d0245a049cc2010030080904c0c7010030d80e4840904dc034800e03409048137010030bc0e0342604dc0400c360242104c07700c021140e0340904dc0400c02038ee04c0c747c030080e0500904dc52010030080e0500b7
  | 7, 1, 12 => 0x10030383a0242704dc030380909c1204c0c7010030d80e0504004dc52010030d80e02421700c021143e0340904dc0400c020500904c077010032c40e0242104dd270080e03409498137010030086b0380904dc042b40203409088077010033e00d0d01301dc0400cd30d80e02413701003008060500904dc0400c020384029c13701003038400842704dc020340917c1204c077
  | 7, 1, 13 => 0x10030080e4b00904dcb605c020383c024137010ae008740380d04dc0400c02038140f413700c020383c0241204dc0400c020380d4ac0b71480400cf80380d0d1c0400c02034fd1080b7010030340925c1301dc044a8020380d02413701002034690245f04dc520080e0340917c127011290080e0340904dc044a0360380d024137010030d80e04c0c02dc0400c022d00904c077
  | 7, 1, 14 => 0x10020b40d0245f04dc52010030380d024977010b1034091685f04dc0400d300080e03413701003008630500904dc0400c20038090841372cc0400c0e0242704dc0400c022580e04c0b7010a10085e02413031c52010030080e2d0097010030080e4bc0904dd2e0080e034094b4137010030d80d0241333dcbe148030080e034127010030080d1005a04dc52010030080e050097
  | 7, 1, 15 => 0x10030d80e02413031c38010030d80d02413701003008af0241301dc0400c0d0253504c077011340080e0340904dc0400d330380d0241370104f00c020345a04dcc200c0203409048137010030080e1988e04dc0400d320380d024137298030940e02413031c030080e034ee048137010030080e0341502dc0400c360386602413701002038d80253104dc0400c160380d024157
  | 7, 2, 0 => 0x1003009390341302dc0400c7b03814024137010030d80e034133b5c030080e03538048137010d90d80e3600904dc040d80e035370241370100f0080e02413031c040fc020340916813700c2b0080d0241301dc0400cac0080e100137010030081f0341e04dc030080e0ec09048137010030740e0341c04dc040080e0344017c137010030080e23813031c0400c0e0249a4d8137
  | 7, 2, 1 => 0x10030640d0245a04dc5200c2b0080e034097010030080e2741302dc0413c020380d17c1373b0030080e0501c04dc043bc360380d02422701002038650245f04dc040080d0244217c137010032640e0344402dc9400c020381402418701003008740345c04dc0400d3a0080e0241371480400c02038af025c030d80e0341204c0b701003038a90242704dc0400c020342604c077
  | 7, 2, 2 => 0x284021780d0241204dc0400c020383c224137010030d9400380904dc0400c020380d4fc13700c02050091681204dc0400c250380d090137010020393e0245f04dc04264820380d024447010030740d0241301dc0400c020380d0241570113d0080e0340904dca600c0e034094f013701003008211681302dc0400c160380d04c0b71480400c020393b035c0400c020381302c9f7
  | 7, 2, 3 => 0x1480400c1d0380d025c0400c1d0388f0241370100e034092689704dc0400c0d1682704c0b7010030083a0241301dc03008090481301c0c7010030080e3f42102dc0400c6a0380d238137010030080e1742104dc04508020380d024137010030081b0245a04dc04008820380d04c0b7010030d80e32c09031c0400c02038fd1040b701003008400841301dd4100c020380d024187
  | 7, 2, 4 => 0x1003008091045a04dc0400c0e0345d09c137010030380d0254604dc03514020380d024137010032640e03409111c030080e0348e0481371480400c0203840085c0400c0d1002704c077010020382117c1302dcb605c360380d024137010190380d0245f04dc042b8530080e03413700c360380d0241204dcb31480400c020380b714804510030080e035d43010030080e024137
  | 7, 2, 5 => 0x10030086902413031c5200c02038090480c71cc0400c360380d04dc0400c160380d024137010030080e0241327dc0400c360a40d170137010030080e02547031c042b40203814024227010033e00e0503404dc52010030d80d02407701003008c10384904dc0400c0e034fd09c0b703c020380d0241204dc02038140245f048137010032c40d0241301dc0400c0e024a709c137
  | 7, 2, 6 => 0x10030080d1001333dc52010030380d10027700c021140e034ee04dc03008af0245a0481370100e0342717c1302dc0400c022040d04c0b700c020380904813045cb3010030080904c077010032b00e3500904dc0400c3611c0d02413701003008950346201dc040080e06c0917c137010030bc0d1001301dc0400c023048d04c0b701003008090845a04dc52010030080e0e8097
  | 7, 2, 7 => 0x10030080e01c0c02dc0400cac0394a0241370102f0280e0340904dc0400c020b40904c0c701003034091682704dc0400c020f80d04c0b7010030801f0340904dc04008950340917c07701003038140249704dc52010032c40e034097010030d9490380d04dc0400c02038620841370100211c140245f04dc04008820380d024137010035200e0340904dc0400c990f80d024447
  | 7, 2, 8 => 0x10030d80e0342404dc0400c362900e0341373b0030740e0341c04dc04008820f80d0241370107700c0211c0904dc040d80e0344004c22701003008145300904dc0400c020380d0254b701002038090845f04dc0400c200340904c0772cc52010030080e025c0400c3603809434137010030080e1984004dca600c250380d09013701002038091045f04dc040d80e1780d04c0b7
  | 7, 2, 9 => 0x10030080d5385a04dc52010030800e034097010030d80e2c07104dcec00c0203830034137010d90080e3604004dc0428c570340917c13701003450360380904dc0400c0232c690240c700d4d0080e0340904dc02038af0245f04813701003008a90241301dcbe010030080e084137010030d80e0347504dc0400c020384004c0c7010030380d1882704dc38010030080d100137
  | 7, 2, 10 => 0xc02034690241204dcbe010030380d09c13700c2b0080e0500904dc0400c020244204c0c7011500380d0245f04dc0400c360380d224137010032b00e0242704dcc21480400c02050097010030d40e0343404dc0400c1d0380d1701372ac03008aa0341302dc0400c020380d53c1372b42b0080e03409089c040380d0242717c137010b10380917c13031c0400c020500904c007
  | 7, 2, 11 => 0x10031a80e0344004dc03114360380d024137010030380d5502704dc042c40e0340954c13700ca31140e0340904dc520100324c020340970103f0080e02413031c0400c020345c04c5b7010ce0d80e0341302dc0400cc90380d02413714952010030080d025c040bc0e0340917c1371480400c02038a9025c0400c0a0380d024137010d9544020380904dc0413c030080e04c0c7
  | 7, 2, 12 => 0x10030080e0f009055c0400c02024a704c07700c02038090495a04dc0400c020345d04c077010030242109c1301dc0400cd5038d404c0b70100300809168130cdc04564360380d024137010030380d09d5804dc0400cd20380d04c0b7011570080e0340904dc0400c1d03814024137010035580e0340904dc030082d03409048137010030080e5540904dc0400c02038cb1000c7
  | 7, 2, 13 => 0x10020380d0256004dc042c40e0355f17c13700ccd0080e03409061c0400c2f0242104c077010365780e0340904dc0400c020380d574137010030d8140241301dcb605c020380d10013700c020380d1001204dc52010030080d1680b7010030080e0a00904dc041dc3603814024137010030640e02413031c0400c02034fd01c0b7010035700e0340904dc030080e0340956c187
  | 7, 2, 14 => 0x1003008470344004dca8148040d80e0340972200400c360380904dc0400c0e0504009c1371480400c020380929dcb10380d0245f0481371480400c020380d175c04338360380d02413701003008090841333dc520100303809084277010030080d0256304dc0400c020380d5880b71480400c020344001dc040080a0340904c077010030380d0256104dc040080d17c1301c0b7
  | 7, 2, 15 => 0x10033480e0340904dc0400c0e03440268137010021780d0256604dc0400c022540901c0c7011650380d0245f04dce300c020381404c0b7010030d80d1005a04dcb613c170080e0341371480400c3603814025c4f00c020380d048137010020380917c130cdc0400d640080e034137010032c40e0500904dc030080e1940904813700c02034091081204dc0400c0e09c130300b7
  | 7, 3, 0 => 0x5a4030940e0340904dc0400c0223c09168137010030080d0f45a04dc380100300809084137010034800e0340904dc0400c020380d5a013701003008472c00904dc0400c020346204c0770fc020380d0241204dc040d80e0242104c227010030380d0256704dc0400c020383c04c0b7010030340909c1333dc0400c160383c024137148040080e0345f02dc522d40400c02038097
  | 7, 3, 1 => 0x10360380d1005f04dc0400c2003814024137010032b0020241301dc0400c020382104ced7010034480e0343404dc0400c02024070300b7010020340917c1301dc0400c021241416813701003038660242704dc0400c02038095b0137010030d80e0346804dc0400d6b03814024137010032640e034ee111c040081f0340917c1375a8030080e0340904dc52010030080d0245a7
  | 7, 3, 2 => 0x10030080e0ec1302dc04008820380d3b8137010030080e0256f04dc0400c0e0242704c0c70e00400c0d0242704dc040080e034095b81373080400c020341302dcbe010030080d04c07700c02038210481302dc0400d6d0080d024137010032b0360384004dc52010030080e0346270100328c5702413031c030640e03409048137010031ec0e0345d04dc0400c020380d118137
  | 7, 3, 3 => 0x3c020380d02413061cbe1480400c020380d700c0e034270481302dc04008091685f04c0c71480400cac0080e025c0400c362580e024137010030380d09c133b5c0400d710380d024137010030d80e1240d04dc0400d700380d024137010030bc0e02413031c52010020380d0245f7010d9038d80242704dc040080e23c0917c137010020380d0f45f04dc030080e06c09048137
  | 7, 3, 4 => 0xc02038090841204dcec00c020341c16813700c02038091041204dc03008450380d100137250030080d0245a061c030080e5d009048137010035cc020380904dc030089503409048077308b31480400c02025c04008630340917c13700c025c80e03409061c0400c360380d024157010031ec0d0245a04dc0400c6a0380908413700c0211c140241204dc040080e1241417c137
  | 7, 3, 5 => 0x1cc0400c020382104dc0400c020504004c07701003008291702104dc5201003008090840770ac020380d02413089ca8011780080e0340970117700c020380d04dc0442c021780d02413700d760380d0241204dc045d4360380d02413701003038cb02427031c0403c020380d024187010a10085e0341302dc0400c020505a04c0b72d8170080e0242104dcc2010030080d024137
  | 7, 3, 6 => 0x10030d80e0241327dc000100a0380d0241362d8170380d0242704dc940080e0340917c18700c0e0340909c1204dc0400c3603809274137010030080d1a46804dc0400c02038143f40b7010030083e034ee04dc0400c0e5e8095e413700ca315c0d0241204dc0400c020381404c057010030080e0505d04dca600c250380d04c0b7010030081301c0c02dc041ec0e0340917c137
  | 7, 3, 7 => 0x5fc0400c990380d025c0400c290345c09c1370100f0080e0341302dc040ac020380d02422700c2f0380d0241204dc040080e0505f04c0b71480400c0d0242701dd7e05c020380d02413701003038090849a04dc0400c020380d0257d72200400c020384004dc0400d7c0380d0241373b0020380d0705f04dc0400d7b0380d024137010030d80e0341302dc0400c3602421168137
  | 7, 3, 8 => 0x1003008140245a04dc52010030bc0d024077010030080e0358204dc0400c026040d024137010ad0080d0245a089c0400cf8034341681370100311c0d0242704dc040d80e6000d0241370080d0245a17c1204dc04208360380d0241371480400c020380c02dc0400c0e0350209c13705c020380d02418089c0428c820380d0241371cc0400c0e0342704dc52010030080e050407
  | 7, 3, 9 => 0x298030940e0340904dc0400c020241301c0c701036038090845f04dc040d80d024130880771480400c020340933dc031140e0340904c4472cc52010030d80e025c52010db00c02034097010030081f02413031c0400c022d009168137010030080e0902104dc0400c022900e08413701003009850340904dc0400c021980904c077011840080e0340904dc0400d830380d024137
  | 7, 3, 10 => 0x10030940e0345604dc0400c020341301ced7010f80380d0d05f04dc0400c0e0342409c137011880080e0340904dc0400ca40380d09c1371480400c0203866025c0400c0203889084137010d9008d80241301dc0400c363048d024137010030d80e0340904dc0400c360384004c0c7010030380d0258704dc0400c020381418813701003034091689704dc040d80e6180d024137
  | 7, 3, 11 => 0x1003038b01c42704dcbe010030080e05013701002038b40245f04dc0400c022040d2381371480400c0203809031c381480400c02034097010030080e0f413031c52010030098b0380d70118a0380d0245f04dc0400c362040d02413700c020341204c0702dc0403c020380d02413701002038140245f04dc52010360380d024227010036240e0340904dc523a00400c020380d7
  | 7, 3, 12 => 0x118e0080e0340904dc0400c020380d1001571480400c020380d3b5c030084503809084137010030086302413031c040380d0249717c1371480436402038d8025c0400c0e0348909c13701003008af0245a04dc03008aa03409634137010030080e02413045c0400c020380916c0c700c0203809048130cdc0400c020398c04c0b7010030d83e0340904dc0400c022580e100137
  | 7, 3, 13 => 0x113a0fc020380904dc0400d920380d02413700c450380d0242704dc0400d910380d02413701003009900340904dc04364030084702413700c0207c0d0241204dc040080e034091fc1370103f2640e0340904dc0400c0232c0901c0c7010031a80d0241301dc030ac0203409168137010030080d1a41302dc5200c020380d0480b7010030098f0340904dc0400c1d038b0034137
  | 7, 3, 14 => 0x250030080e02418031c52010030080e658097010030740d0245a04dc0400c990380d100447011950080e0340904dc52010031a80e03409700c360380d1001204dc040080e2bc0917c137010031ec0e02413031cab00c362a80d024137010030082d0341302dc0400c026500904c0772d8170080d0241301dc030080d0241204c0771480400c0203993025c0400c020244401c0c7
  | 7, 3, 15 => 0x10030080e0519804dc030080e23c09048137148043f0030080e025c030080e0343d048137010030080e0340965dc042b8360380d078137308be1480400c02035c0400c0210021168137010030500909c1301dc0400c160380d100137010030080e1001327dcec00c020381c04c0c70ac020380d0245f04dc73010030080d04c077010030080e1009d04dcc2148040080d0245f7
  | 7, 4, 0 => 0x10b10380d17c1302dc030080e12414048137010022080e0344004dc0400c0d0249a04c077010036740e0341302dc0400c2f0500904c077010030d80e3740d04dc0400c020e809168137010030d80e0345604dc03008091681204c0c7670030940e0340904dc030080e0359b668137010030080e0259904dc030640e0340904c187148b605c020380d025c5200c020380d024127
  | 7, 4, 1 => 0x10030080e1a02104dc5201003008470340970101d0380d0245f04dd9f00c020380d024137010030080e0244a031c0400c0d1005a09c13701003008140241333dc52010030381402427700c0f0080e03409061c0400c020344204c0b72d817008630340904dc030080e0340967813700c0218c0d0241204dc731480400c020380d71480400c020a40d171c88010030380909c137
  | 7, 4, 2 => 0x10032b0360241301dc040080e0e80917c1370080e0245f04813031c040d80d0245f04c0772cc0400c020245a04dc040fc020380d04c0b7010ae00c1d0380d04dc52010030380d0249a7010ad0080e19809089c0400c020342404c07701002038400845f04dc52010030d80d0245a72cc52010030080e101c0400cb10340916813701003038d4025a104dc0400da00380d024137
  | 7, 4, 3 => 0x1480400c022900e035c0400c020348904c0770100e0344009c5f04dc0400c022040d10013700c2b0080e03409089c0400c020340968c13701003008b01c41301dc38010030081402413700c7b0380d0241204dda200c020380d024137010035b4360340904dc0400c0e0346809c137010ad0080e02422031c0400cf80383404c0c701003008c12344004dc040d80e0500904c227
  | 7, 4, 4 => 0xc02038140481302dc0400c0205009244137010030d80e0f00904dc04690360380d024137010030380925c13031c52010032b036038097010030083e0344004dc0400c020381404ced7010030800d0245a04dc0400c0203809084157148040d80e0340917dc042c40e0340917c137010030640e0341302dce300c3603814024137010036740e0340904dc52010030080e034247
  | 7, 4, 5 => 0x10030080e06c1302dc0400c0e1240d09c137010d90095e0380904dc030d402038140241370117e0080e03409089c0400da90380d02413700da80080e0340904dcb3010020380917c137010030080e69c0904dc52010030080e2c071701003009a6038b004dc040d80e1780d100137010030080d025a501dcbe1480400c360380d7010030d80e0253604dc0413c030080e034137
  | 7, 4, 6 => 0xc36038090841204dc0400c0218c0d224137010ad1a80e03409089c0400c360380d3b813701003008470501302dc0400c0e0340909c1570103f0080e0340904dc0400c2f0342604c077010035cc360380904dc03008450340904c0772ccbe010030080e04dc046a8030080e0341371480400c020380d225c042080e0340904c44701003008a90245a04dc0400c960380909c137
  | 7, 4, 7 => 0x10030580e0242104dc0400c360383b024137010030640e0340904dc5200c021140e03409700c250380d02413141cab00c022a80d100137010030080e1041302dc0442c361780d02413700c2b0080e1980904dc0400c9903809084447010200380d0245f04dc0400c0211c0e124137010031a80e0500904dc046ac020380d0241373080400c360340904dc0400c022540d01c0b7
  | 7, 4, 8 => 0xc02038b40241204dc88010030080904c077010ce0d80e0344004dc030080e2bc1204c0b749452010030080e025c5201003490020380972d8170080e0500904dc030080e05009048137010360380d025ae04dc030080e034096b5ac72b4020380d02412089c033e00e0343404813701002038a90245f04dc030ac020380904c0c7010030080e0841302dcc21480400c020240c7
  | 7, 4, 9 => 0x10030080929c5a04dc030380d02497048137010030080d1745a04dc0400c0e0342704c0b701003024211682704dc0400c020380d6c4137010030380909c1327dc73010030080e05013701003008290505c04dc0400ca315c0d04c0b71480400c020500901dc0400c0e0249d09c137010360380d0249704dc030080e035b0048137010036bc0e0341302dc040088203809084137
  | 7, 4, 10 => 0x10030088d02413231c0400c0e0350225c137010030080e6d40904dc0400c0e05009268137010820380d0242704dc040080e035b417c137010a10d85e0340904dc0400c2f0380d04c0b722052010030080e025c0400cd5038d4100137010030d8140245a04dc046cc030080e024137010030740e02413031c0400db20380d024137010033480e0344004dc0400c02034fd1680b7
  | 7, 4, 11 => 0x10020380929c5f04dc040080e0345d17c13700c02038af0241204dc04038090842717c13701003008810242104dc52010034c0020380d72cc52010030380909dc040080d1005f04c077010030080d0600702dc030ac6a0380d024137010030d80904c07031cab00c026dc0d024137010030080d1a01301dc52010030080d1005a700c020380d071b604dc040080d1685f04c0b7
  | 7, 4, 12 => 0x1480400c020380d1a1c0403c360380d02413701036038140245f04dc030080e2bc14024137010030080e025bd04dcc2148030080d024127010030080e6f00904dc040080e035bb6e8137010030384009c13031c0400daf0380d024137010030d80e0348e04dc040fc020380d158137010020380d3f45f02dc0400c020381409013701003008a40381404dc0400c0e034096e5b87
  | 7, 4, 13 => 0x10037080e0340904dc0400c810340909c137010020380917dc104dc52010020380d1005f7700030080e0340904dc0400c021240d04c077010030080d025bf01dc040d80e178090841371480400c3603809031ce300c0203814100137010030080d1885a04dc0400cc12340909c137010036f80e0340904dc0400c0e0340909c137010032c40e02413031c0400c020f809084137
  | 7, 4, 14 => 0x1480400c0203849035c0400dc70380d02413700c1d0380d0241204dc0400c02038130cc0b7718030080e0340904dcbe010030080d168137010030f80d0242704dc0400cac008091681377140400dc40380d025c030080e70c0904813701002034091685f04dc0400c2c0380d0241370000f0080e0340906180400c0203409054077010030080e0508904dc0400c020383c100137
  | 7, 4, 15 => 0xc021140e2d00904dc030d80d0241204c077010030080e0340104dc0400c020380d04dcc700c0203409049cb04dc030084503814024137010030380909dca04dcc2010030080d1001375a4037240e0340904dc0400c200380904c0c700c02038400841204dcab00c022a809084137010020380d1885f04dc0400c020380d5381371480400c022580e025c040d80e0340904dc87
  | 7, 5, 0 => 0x1003008471240904dc0400dce0380d024137010ac0080e0245f04dc0400c020249d04c077010032c40e0355f04dc042b8020381e084137010030086303409055c0001003008070300b601003034095181301dc043383603809084137010030081f0341302dc0400c020383b100137010032640d0244401dc03734020380d02413700c020383a0241204dc000ac020380d024226
  | 7, 5, 1 => 0x10030d80e035d104dc0400c3603469024137148030d80e03409049c032c40e03409048137010030081f0343404ddd000c250380d0241370100315c0d025cf04dc0400c0203856084137010361d00e0340904dc0400c020341301c0b700c0e0344009c1204dcbe010020380d17c137010b10d80e0340904dcab00caa0340909c137010030580d0241301dc0400c020241301c9f7
  | 7, 5, 2 => 0x1480400c020380927dc0400c020380d7581370100328c570345604dc0400dd50080e0241372cc030080e0241204dc52010030080e0249d7010030080e035d404dcec358030080e034137010ae0380d0782704dc0400dd30380d024137010022080d0241301dc0400d480340904c0773080400c020340901dc040fc250380d024137010030080e035d204dc0400cd203809084137
  | 7, 5, 3 => 0x10032640e03409129cb31480400c02024077010030085a04c0c02dc04284021780d10013700c02038af025d904dc0400c0e3740d09c137010030380d1582704dc0400c02050401681370102f0280d0241301dc041a80e0340904c2271480400c020380d02dc5201003008090845a700dd80080e0340904dc0400c020388f04c0b71480400c160380d025c0400c020380d75c137
  | 7, 5, 4 => 0x1480400c0d0245a09dc0400c020385d04c0c7010030080e035da04dc0403c020b40d02413700c200380d0241204dc0400c0203406024137010030080e0e82404dca600c250380d100137010030084004c07031c043fc030080e02413701003008630341302dc52010022080e03409701003058630340904dcec010030080e194137010020242117c1301dc0400c360b40d024137
  | 7, 5, 5 => 0x10030080e035dd04dcbe1480400c0203821701003008660245a04dc52010030080e1000c7010020385f04c0c02dc0403c020380d10013701002038141005f04dc0400ddc0380d024137010030080d0241519dc5201002038090845f70100d0242717c1301dc030080e2a409048137010030080e0506804dc0400c360380d100137010030080e76c0904dc0400c02038fd0300b7
  | 7, 5, 6 => 0x100e0340926813089c0400c020245a04c0c70104f00c360380d04dce300c0e0500909c137010037800e0340904dc0400c3603865024137010030d80d0244204dc5201003008c12340970102f0340917c1301dc52010030080e034097010360340916813089c0400c0277c0d024137010031ec0e0341302dc0400c020380d778137010030280d0241301dc170080e0340904c157
  | 7, 5, 7 => 0x1003009e30380904dc0400c020345a04ced70103f0d80e0340904dcc201003008090841372f852010030380d09dc04364023600916813701003008950ec0901dc0400c0e0f00909c137010030080e3b82104dc040080d0245f04ccf7148040380d0242717dc520100300881034097010030080e02413185c04788020380d024137250030080e0341802dc0400c0278414024137
  | 7, 5, 8 => 0x10030380d3b82704dc042b0360380904c227011e80d80e0340904dc030080d1001204c0770100379c020380d04dc0400c0e03409798137010030080d7941301dc0400c02039e402413701002038660245f04dc52010360385e034097010032f40e02413031c030080d1681204c0b7010030080e18813031c52010030083e034097010170080e03409055c0400c0203814024157
  | 7, 5, 9 => 0x10037b00e0340904dcbe010030080e04c0c7010030340909deb04dc0400c7b0380d024137010030d80e0841302dc030080e034fd0480b7010ae0081f0341e04dc030080e024a7048137010030080e034097a9cc2010030340909c13700c020380d1741204dc0400cef0380d025e9700c0e0242109c1204dc040080e0245f04c0c70e0040080d0245f04dc7a010ad0080e034097
  | 7, 5, 10 => 0x10030d80e06c0904dc0400c02038097bc137010035c80e03409111c0400c9903814024447010030d80e7b80904dc040080e0345f04ced7010030383b0242704dc9400c020380d024187010ae0080d0781301dc0400c0232c091680c7010ce0d80d0241301dc0400c6a034091681370100f0640e0340904dc030d80e05009048137010030080e0880c02dc0400c020380d025ed7
  | 7, 5, 11 => 0xc02034091681204dc0400cd20340904c077010037c40e0340904dc0428402178090841370100f0080e06c0904dc0400c020381404c0b7010030580e0500904dc042b4020380d0880b7010030080d1581301dc0400c99038b4024447010030080e034151b5c0400c0203469100137148030080e03440049c047c0360380d024137148ab00c022a80d025c020380d17c1204c0b7
  | 7, 5, 12 => 0x10030d80e0244104dc0400df40380d024137010030380d25c1302dca600c2503809084137010022080e0500904dc0400c0e034097cc137010033bc0e03409111c52010ae0080e0341e7010030d8950340901dc52010ce0d80e034097010030080d01c0c02dc0400c02034097c807701003354d40241301dcb605c0203409168137010030080e2d01302dc0400c3611c14024137
  | 7, 5, 13 => 0x10030080e2382104dc040080e0355f17c1371480400cd20380d025c042845e0340909c137010030d80e0242104dc0400c140245a09c137010030080e025f604dc030080e0346204813701002038cb0245f031c52010030080e3740d70106a0380d0245f04dc0400882038b402413700df50940e0340904dc52010030080e034567010030082d0344004dc73010030080d168137
  | 7, 5, 14 => 0x2cc0400c02039fc025ce300c020500904c07700c027ec0d025fa04dc042b4020380d02422700cac0080e0241204dd4105c020380d0241370080e0340917c1204dc0400c0909c1301c0c701003034091689a04dc0400c020380d7e413700c36038af0241204dc0403c02038090841371480400cd5038d4025c0400c020380d7e013701003009f70340904dc0400c0203409588077
  | 7, 5, 15 => 0x1003008810500904dc0400c020f00904c077010ad0088103409089c73010020380d17c137010035c40d0241301dc04008290345c17c137010b10380d1005f04dc0400c0e0348e09c137010037fc0e0343404dc0400c2f0241301c0c7148040080d0245f01dc0400c02038af04c0b7010036280e0340904dcbe00c020380d04813700c0203814025fe04dc0400dfd0380d024137
  | 7, 6, 0 => 0x148e300c0203814025c0400c020f81402413701036034091685f04dc0400c0e0340925c137010030080904c0c33dc040080e034098041371480400c0e02427031c030ac020380d04c0b70100211c0d0245f04dcc21480400c020340b7010030380d0260004dc0400c02034241681372f852010030080d01dc0400c02034421001370100f0380d0242704dc04038140242717c137
  | 7, 6, 1 => 0x10020380d02606089c0400c020380d8141371480400c020383c025c040080e03409810137010030080d3b81301dc0400cac03809268137010030083e2d00904dc040fc020380d10013701003008b01c45a04dc040d80e178140241370100f0b00e0340904dc030940e0340980c137010360380d024e504dc040380d0249a17c137010030080e02602031c0400cac0d809168137
  | 7, 6, 2 => 0x10030082d06c0904dc0400c02038af024137010030380d0253504dc520100300a08034097010030083b0241301dc0400c0218c3c024137010020380d0905f04dc04008a40380d17c137010030740e0341302dc38010030080904c0c70100381c0e0340904dc040d80e024130880c72d8020380d0247e04dc0400c190b40d024137010030080d2245a04dc03008090841204c077
  | 7, 6, 3 => 0x3b00400c0207c0d04dc030084503409168137010363045e0340904dc030080e05040048137000040280d0241301d80400c0203813030ed72ac03008aa0500904dcc21480400c0203409701003008690242104dc5200c020380908412700c0d024270481301dc042b0360380917c1371480400c020380d3b9c0400c020340904c007010020340917e0904dc0400c190380d100137
  | 7, 6, 4 => 0x10030080e024151d9c030ac022040d0241371480400c020383b025c0400c020387104c70700c2f034090481301dc040080e0348917c137010030080e06c4004dc040080e034098301370100342c570340904dc0400c020383a04c0b700c020381204c0c02dc0400c0e0340982c13701002038b01c45f04dc0400c0e8280909c137010030d80d04c0702dc030ac020380d024137
  | 7, 6, 5 => 0xc02038093781204dc0400c020b409084137010032c40e0341302dc0400c02039c302413701003034690242704dc030080d0241204ccf7148030380d02427049c0400c0e0340983813701003008470504004dc0400c6a0386602413701003754360380904dc042b80203814078137010ce0d80e0500904dc0400c360380904c337010030080e03409835c0305c020380d024157
  | 7, 6, 6 => 0x10030380d0261504dc021140e0340917c1372cc0400c020381302dc04510030080e034137010030080e1044004dc0400cd203814024137010031a80e02413031c0400c020380904e147010030740e0340904dc0400e130380d024137010030080e0505604dc030080e0341284813701003008950344001de1100c0e034098401371480400c360380d02dc0400e0f0380d024137
  | 7, 6, 7 => 0xc020380904813031c3800c020340904813714804284021780d025c0413c036c80e034137010030d80d0241301dc0400c2d0340909c1371480400c0205009169c360380d0241204c227010770d80e0340904dc88010030080916813700c022100e0340904dc0400c020384008413700c02038660241204dc0400c0e03434858137298030940d0241301dc0400c3607c0d024137
  | 7, 6, 8 => 0x1480400c0202407031c0400c020381411813701003008091082104dc0400c200380d04c0b70100328c570344004dc0403c020340904c077010020500917c1301dc042c40e0242117c1378640400c020380d025c0400c0202442104137010030080d0261804dc0400a170340917c137010030080d2381301dcb605c020380904c0c700c02038af1001204dc0400c36039db024137
  | 7, 6, 9 => 0x10030080e2a41302dc0400c02034681681371480400c360380d025c0400c190381b024137010030d80e23c0904dc0400c360380d0f4137010032c40e0340904dc0400c0e0361c86c13700c020380d048133b5c0413c030080e0841371cc0400c0203813031c0400c020a45c04c0c700c020380d0261a04dc0400c0e0344009c13736402038d80241204dc52298030940e034097
  | 7, 6, 10 => 0x1003038650242704dc038780e0340987413701003034091082704dc0400c0e0249a04c0c7010030d80e1241404dcb3010030080e02413701002034401685f04dc520100f0080e034097148040080e0500917dc0400c360380904c6170100f0080e0343d04dc040fc0203809084137010030d80916813031c0400c2f0380d1001371480400c020380d239c88010020380917c137
  | 7, 6, 11 => 0x10360380d0262104dc0400c021240d168137010030640e0242104dc040fc0e0340909c13700c02038cb02412031c0428c3f15c0d024137010035ac0e0340904dc031a80e03409048137010a11ec5e0340904dc0400c023840e034097010030080e0362004dc0400c02034091400772f852010030080e051c0413c030380d09c137010030080e0261f04dc0400c3618c0d024137
  | 7, 6, 12 => 0x10030d80e0362704dc040080e03409899057010030080e2d0ee04dc0400c02034091681573080400c020500904dc040d80e0245f04c0c78962400c020380d025c030080e3e40904813705c020380d0262304dc0400c02038143b8137010020380d1a05f04dc0400c200380d024137010030080e0362204dc0400de70d80e034137010030080e09013031c0400c022900e04c0c7
  | 7, 6, 13 => 0x7300c020380d0481373b0030d80e0341c04dcbe010030080e0340b700c020a40d1701204dc0400c02038a704c0b7148030080d0241201dc0400c0e0842704c0b7010030080e22413031c9400c360380d0241871480400d920380d025d52010030080d024137010030080e0362902dc0400c020380d026287
  | 8, 0, 0 => 0x400c020380d0241369600001003448020380d0241380000400c020380d0253104e000010ad00c020380d04c0b8000e3010030080e0344004e00001003008c1038140241380000400c02038af0340904e000010020380d6ec0917c1380000400c360380d0251104e0000100300a2a0380d0241380000400c020380d025ad04e00000c020380d350090481380000400c02034091005a04e0000112800c020380d0241380000400c170080e0344004e000010030380d0245a09c138
  | 8, 0, 1 => 0x400c0203a2c0340904e0000000400c020380929c13700000010030080e0345d04dc000000400c0e0242109c1370000400c022540e0341302e000010d900c360380d024138000040080e034091005f04e000010030380d0247109c13800000010030080d1001301dc0001003008250380d0241380000400cd50080e0241303200001003008290340916813800000010030080d1681302dc000104f00c170080e034138000a600c020380d0241204e0000100300a2b0340904c078
  | 8, 0, 2 => 0x400c020380d1002104e000010030080e1240d0241380000400ca30080e0341302e00000c020380d024270481380000400c028bc0e0340904e000010030080e0c00d0241380000400c020380d0261004e000010030080e2a80904c0c80000400c021140e0340904e000010ae00c020380d10013800000010030d80e0500904dc00010030080d0241e04c078000048b8030080e02413032000010030080e8b40904c0c800000010030080e034fd02dc00010030d80e0340904c228
  | 8, 0, 3 => 0x52010030080e0500904e0001480400c020380d0241e80000400e310080e0340904e0000000400c0203409168137000042b403008810340904e00000c020380d0241204c0c80000400c02036300241301e000010020380d0245f4b41380000400c020d80e0341302e0003b0030080e0340904813800004364030080e3600904e000010030080e0353702413800004008290380d0245f04e000010ad00c020380d024138000001480400c020380d101c00000040080e0345f04c0b7
  | 8, 0, 4 => 0x400c020380d0260604e00000cd50080e0340904813800094010030080d0241301e0008d00400c020380d0241380000400c020380d3f44004e000010030080d3600904c07800004284030080e024130320000000400c020380d188137000040080e0340917dba04e00001003008950380d0241380000400c02038140245c04e000010030080e2c0090841380000400c020380d8cc0904e000010030080e8c80d024138000042b803008290380d04e0002980400c020380d090138
  | 8, 0, 5 => 0x52010030080e034d8026000010030080d3f409108138000002f80400c020380d04dc00010033e002034091681380000400c170080e0242104e0000000400cac0080e0241370000400c020d80e0340904e00001003264020380d1001380000400c020380d04c1802e000000040080e0340917c137000048d8030080e0340904e0000100328c020380d0241380000400c0e2c00d0242704e0000100300a350380d024138000b3010030080e0340904e00029803008250380d024138
  | 8, 0, 6 => 0x400c02038cb0346804e000010f80080e0340917c1380000400c02034091c41301e000010020380d0245f04c0780000400c020380d024130560000100305c0e0340909c13800052010030080e0340916a000010030080e0340904dbf8000e3010030080e0242104e000010030080e03409634138000030080e2a80d0241204e00014894010030080e034098000b600c170080e0340904e000010030080e034094ac13800094010030080e0343d04e0000100300a370380d024138
  | 8, 0, 7 => 0x400c020380d1001308a000010ae00c020380908413800004364030080e0344004e000010038e4020380d0241380000400c020385e0341302e0002ac0400c360380d0241380000400c020380d024138e2000284030080e034090481380000400c020380910013032000010030080e0340904c18800004008e60380d0245f04e000010030080e034096d81380000400c023100e0340904e000010030080e034098981380000001003008090841301dc0038c0400c0e0340909c138
  | 8, 0, 8 => 0x400c02038140241e04e00001003009c40380d0241380000400c020380d0263b04e0000000400c2f0340904c0770000400c020a40e024130320000000400c02038130300b70000400c360380d0245f04e000010032640e0340904c44800000010030080e0504004dc00010030080e0340973c138000001480400c0203809085c000000400c0d0242704c0770000400c020380d100133b60000100300a3a0380d02413800052010030080e034091c600001003009a60380d024138
  | 8, 0, 9 => 0x400c022c00d0241301e000010ce00c020380d04c0b80000400c360380d0500904e000010030080e3f4090841380000400c02038fd0244104e0005a40400c020380d0241380000400c020380d024a704e0000000400c020340904ccf7000c2010030080e0340904e00000052010030380d0242770000400c360380d0241204e000010030380d0242109c1380000400c0203a3c0340904e0000100328c020380d1581380000400c020380d66c0904e000010ae00c0e0340909c138
  | 8, 0, 10 => 0x94010030080e0500904e0000115900c020380d0241380000400c0e034fd0242704e000010030080e0363d024138000520122400c020380d0260000000400c020380904c0c7000000e00400c020340904dc0000c020380d024400481380000400c990080e0242104e000000040d80e0340904c2270000400c360380d2340904e0002d80400c0203409168138000b31480400c020380904e000010030080d0241c16813800000010030080e1980904dc00010030080e034096e4138
  | 8, 0, 11 => 0x40080e034090705f04e000010030080e3740d024138000042c4020380d0245f04e00000c020a40e034090481380000000c020380d0481302dc00010032640e0340909c1380000400c0203a3e0340904e000010030095e0380d0241380000400c02038140245a04e0000100305c020340904c07800000010030080e034133b5c000000436402038d8024137000041dc030080e0500904e0001480400c02038b00340980000400c02038cb0341302e000010030080e15c0d04c0b8
  | 8, 0, 12 => 0x400cac0080e0340904e00001003448360380d02413800004908030080e0340904e000010030080e0340904de980000400c020380904c070320002a052010030080e0340980000400c020380d025fe04e00038c0400c020340904c07800004904030080e0340904e000010ce00c020380d024138000030080e034090499a04e000010030080e9000d02413800141010030080e0340904e0002d8040080e0340917c1380000400c020380d04c4402e0000123f00c020380d024138
  | 8, 0, 13 => 0x400c02038cb0340904e0002ac0400c020380d1001380005238c0400c020380d026000010030080e0242104c2280000400c023040d0245a04e000010030080e0344090c1380000400c250d80e0340904e0008940400c020380d02413800000010030080e32c09031c0001003008950383b02413800000010031a80e0340904dc000100328c250380d02413800004364030080e0242104e000010030080e034d404c0b80000400cf80080e024130320001480400c170080e034098
  | 8, 0, 14 => 0x1480400c020340901dc00010030080d0242104c0780000400c0e0340909c1308a000010030080e0344017c1380000400e460080e0340904e000010030080e0340904c4480000400c0203a450340904e000010030940e034090d013800004364030380d0242704e00001003008190380d024138000042b8030080d0241301e000000b605c020380d02413700244010030080e0340904e000000030080e03409048137000042b8030081f0340904e0002980400c020380d04c0b8
  | 8, 0, 15 => 0x52010030080e3ac0d0260000100300a470380d0241380000400c020380d09c1302e0000000400c360340916813700052010ae00c020380d026000010030080e03440048138000ab01003008aa0340904e0000000400c0211c0d02413700004008c10380d0245f04e0002f852010030080e034098000042b4030080e0348e04e0000000400c0e0500909c13700052010035e0020380d026000010ad00c360380d024138000001cc0400c020380d04dc000000400c020a40d170137
  | 8, 1, 0 => 0x30080e034090492604e00001003920020380d0241380000400c020380d2344004e0001480400c02034091681380000400c02034fd0241301e000010030080e034095981380000400c362540e0340904e00000cf80080e034090481380000400c020380d04c0c02e000010030080e034097c8138000a6010030080e0340904e000010030080e03414100138000030080e034090481301e0001480400c020380d02421800000010030380d0249a04dc003b00400c020380d04c0b8
  | 8, 1, 1 => 0x10030080e2c07104dc00010030d80e0340904c0b80000400c020380d0264b04e0001480400c020380d3f409800000010032b0360380904dc000117500c020380d0241380000400cd50080e0341302e000000040d80e0340917c1370000400ca30d80e0340904e00001003928020380d0241380000400c990080d0241301e000010030080e0340904d6280000400c02038b00500904e0000000400c020380d0901370000001003008a40380d04dc00010030080e03409924138
  | 8, 1, 2 => 0x400c02038090864d04e0002f852010030080e0341380000400c02038aa0341302e000010030bc020380d0241380000400e4c0080e0340904e0000100305c02038140241380000400c360380d0243404e0001480400c990080e0340980000400c020380d024136e2000148040080e0340917c138000ec010030080e0340904e0002d80400c020380904c0c800000010030080e0348904dc00010030080e0241c04c0c80000400c020380d0242704e0000100328c0215c0d024138
  | 8, 1, 3 => 0x400c020340904c2201e000010d900c020340904c0780000400cd50080e0340904e00001003334020380d0241380000400c360380d0241306200001003008250380d1001380000400c0203a500340904e00093c0400c020380d0241380000000c021140e0340904dc00010030080e6000d024138000e3010030080e0500904e0002ac0400c02038090841380000400c022080e0340904e000010030080e0340956c1380024e010030080e0340904e000010020380d0245c17c138
  | 8, 1, 4 => 0x400c020380d0262304e00014804364030080e0340980000400c020340916a5404e0000122e00c020380d0241380000400e530080e024130320006700400c020380d0241380000400c020380d8b40904e0000100342c020380d0241380000400c029480e0340904e000010030080e2c00d07813800004284030080e0341302e0000000400c020500904c077000ab010030380d0242704e0000100300a510380d0241380000400c02038090845f04e000010030080e0340904d228
  | 8, 1, 5 => 0x400c0e0340909c1204e000010030d80e1780d0241380000400e550080e0340904e0005a40400c360380d02413800000010030080d1005a04dc0000052010030080e050097000b600c020380d0241204e000010030380d0242717c138000002200400c020380904dc0000c020380d0241c048138001c5010030080e0340904e0001480400c020380d024228000042b8030080e0500904e00001003008c10380904c0c8000042b4030080e0344004e000010030080e02421048138
  | 8, 1, 6 => 0x400c0e0348d0242704e000000040080e0344017c1370000400ca30080e0344004e00095c0400c020380d0241380000400c02038143f40904e000010030080e034093a813800000010030d80e02413031c000000400c020380d1a013700004284030080e0340904e00001003009c90380d0241380000400c250380d02413112000010030380d0500909c138000040080e0340917ce504e0000100300a560380d0241380000400c022540e0344004e000010030080d0241e168138
  | 8, 1, 7 => 0x1003008960380904dc002500400c02034091681380000400c0e5e80d0242704e0000000400c020384903413700003008c10380d0241204e000010030080d360091681380000400c990080e2d00904e0002980400c250380d02413800052010030080e0241303200001002038c80340917c1380000400c025c80e0340904e000010032640203814024138000040080e034090785f04e00001003008470381402413800258010030080e0340904e00001003008360380d100138
  | 8, 1, 8 => 0x400c020380d1001306200001003964020380d0241380000400c020380d02413142000010a30fc020380d024138000b6010030080e0348904e00001003008ef0380d0241380000400c020940e0242104e000010032b0360380d02413800000010030080e03409055c0001003008290380d04c0b80000400c0e0340909e1b04e000010030d80e0340904de980000400c020380917013032000010030080e035bb024138000042b8030080e0341e04e000010ce00c360380d024138
  | 8, 1, 9 => 0x400c02038140241308a000010020380d0245a17c1380000400c021ec0e0340904e000010030d80e0340904c44800000010032640e03409111c00010030080d0245f04c078000042b4030080e0242104e000010d900c02038140241380025a010030080d0241301e000000030d80e034090481370000400c250380d0242704e000250040080e0340917c138000040080e034d80245f04e000010030d80e32c0d0241380000400c36038570340904e0002ac0400c020340904c078
  | 8, 1, 10 => 0x400c02034090481301e000148030080e034090481380000400c360380d3500904e000010030080e0340951c1380000400c020380d0252d04e000010030380d024278401380000413c030080e0340904e00001003008290380d02413800000010030080e0341302dc000000400c020242116813700000010030580e0340904dc000000400c020380904c9f70000400c02034091c45a04e0000000400c0203809274137000522ac0400c020380d026000010170080e0340904c228
  | 8, 1, 11 => 0x400c360380d5280904e0000400400c020380d0241380000001003034091682704dc00010030080e1780d100138000a6010030d80e0340904e0000100300a5c0380d024138000030080e034091701204e000010030080d0500904c0780000400da40080e0340904e00096c0400c020380d02413800000010022080e0340904dc0001003008950380908413800052010030080e0340917e000010ad00c0e0340909c1380017f010030080e0340904e000010030080e0340945c138
  | 8, 1, 12 => 0x400c02038090841302e0001480400c020380d05009800000010030080e10013031c00010033e0020380d04c0b80000400c950380d0242704e0000100300836038090841380000400c020380d04c0702e000000040080e0242117c1370000400ca30080e0242104e000010030080e9800d0241380000400c0203a5f0340904e0001480400c020380d024128000002cc52010030080e025c00010020380d0247117c13800004978030080d0241301e0009740400c020380d024138
  | 8, 1, 13 => 0x400c360380d0242704e000010030080e03663024138000000100e0340909c5f04dc000000400c022040d0241370000400c02038090d02104e0000100328c0e0340909c13800004260030080e0340904e000010033e0020380d0d01380000400c0232c0d1a40904e0001480400c020380d2340980000400c0203809078130320000126200c020380d0241380000001003008c12340904dc0001003984020380d02413800000010030080e0340904dc00010ae00c200380d024138
  | 8, 1, 14 => 0x40080e0340917d5304e000010030080e0242104c1880000400c02034091681333e000010030380d0243409c13800004358030080e0340904e000010030080e0340925c13800000010360385e0340904dc009900400c020380d04c0b80000400c360380d02413032000010ce00c020380d10013800000010030083e0340904dc00010030380d0242704c0b8000ec010030d80e0340904e000010030080e034096b81380000400c022c00d0245a04e00000c020380d0241204dac8
  | 8, 1, 15 => 0xb6010030080e034090560ab010030080e0340904c2290000400c020380d0252604e00001003008960380d02413800094010030080e0241303200001002038b00340917c1380000400c02038cb0344004e000010037fc020380d0241380000400cd50d80e0340904e000010a100c021780d0241380000400c02038570344004e00001003008e60380d0241380000400c170080d0245a04e00001003008250340904c07800004994030080e0340904e000010033e0020380d024138
  | 8, 2, 0 => 0x42b4030080d0241301e0009900400c020380d0241380000400d0b0d80e0340904e000010030080e0344004c4480000400c029980e0340904e0001480400c020940e0340980000400c020380916813032000000030080e03440048137000ab010030080e0500904e00038c0400c0203409168138001d0010030080e0340904e000000ab00c022a80d0241370000400c020380d024131c2000010030380d0242704c1880000400cc40380d0242704e000010030080e03409684138
  | 8, 2, 1 => 0xab01003008c10340904e0000000400cd20380d0241370000400c020380d99c0904e0000000400c02038dd0341370000400c020385e0242104e0000000400c020380d1581370000400c020380d3504004e0000100303c020380d0241380000405c020380d0245f04e000010030080e0500917c13800000010ae0080e0341e04dc00010030080e0242129c13800000010ce0d80e0340904dc00010030d80e2a80d0241380000400ce90080e0340904e00000c020380d0241e048138
  | 8, 2, 2 => 0x400c0e1780d0242704e00000052010030080d0245a70000400e690080e0340904e000010030080d024211681380000400c020380d0241327e000010030081d0380d02413800000010033540e3500904dc00010ae00c02034091681380000400c022540d0241301e0002d80400c020380d04c0b80000400c02038140241204e0002980400c020380d100138000b6010030580e0340904e000148042b4030080e0340980000400c020340916a6804e00038c040080e0340917c138
  | 8, 2, 3 => 0x10030380909c13031c00010030080d0241301c0b80000400c020380d9ac0904e0001480400c020380d7f00980000400c020380d0247e04e0001480400c022540e0340980000400c020d80d0241301e000000040080d0245f04c0770000400ca30080d0241301e000250030080e034090481380000400c0e034096e42704e0009a80400c020380d024138000030080e034d80241204e000010a100c360380d0241380000400c020380d02413722000010030d9c90380d024138
  | 8, 2, 4 => 0x400cb10080e0340904e00000052010020380d0245f70000400c029b40e0340904e0001480400ca30080e0340980000400c02034090d01301e000010020380d0242117c138000ec010030080e0344004e000010030080d3f409168138000b31480400c020380d026000000e300c02038140241370000400c020380d1002704e000010ce00c0203809084138000042b8020380d0245f04e0009b00400c020380d0241380000400c020380904c180ce00000c020380d0245a048138
  | 8, 2, 5 => 0x400c029c00e0340904e000010033bc360380d02413800004338030380d0242704e000010030080e9bc0d0241380000400c023040e0341302e00001003264020340916813800052010030080e0340902e000000be1480400c020380d70000400c02038af0241204e000010030080e0344004c0c800000010030080e0f00904dc00010039b8020380d024138000b6010030080e0340904e0001480400c020d80e0340980000400c020380d0261604e00001003008740380d024138
  | 8, 2, 6 => 0x400c360380d0244004e000010020380d0245f31c138000040080e034fd0245f04e000000c2010030080d0241370000000c02038090841204dc000127200c020380d0241380000400cd50080e0344004e0000000400c020380d3b81370000400c02038b00241303200000c020380d0247104813800003878020380d0241204e000010030080d0241306007800052010030080e034090d20009c40400c020380d0241380000400c02038cb0242104e000010030080e15c09084138
  | 8, 2, 7 => 0x400c0e0340909c13112000010030d8290380d02413800000010030d80e0341302dc000100305c020380904c0c80000400e530080e0340904e000010030080e2a80d1001380000400c029cc0e0340904e000000030380d0242704813700004264020380d0245f04e0001480400c020380d02418800000010030080e0ec0904dc0001003038cb0340909c1380000400c0e15c0d0242704e00001003008200380d0241380000400c020380908413112000010030082503814024138
  | 8, 2, 8 => 0x1003008140245a04dc001480400c027100e03409800052010030080e0341302e0009d80400c020380d0241380000400c0e034d40242704e0009d40400c020380d024138000e3010030080e02413032000010030080d0245a04c2280000400df50080e0340904e000010ad00c02038140241380000400cb10380d0245f04e0000127400c020380d024138000a6010030080e0242104e000010030080e1241402413800004364030080d0245a04e00001003008c10380d024138
  | 8, 2, 9 => 0x400c530080e0340904e000010d90080e0340917c138000ab010030080e2a40904e0001480400c020385e0340980000400c0203a780340904e000000a600c250380d02413700000010030080904c07031c00010030089503814024138000030080e2c00d0241204e000010a100c020380d1001380000400c3f0080e0340904e0002980400c0e0340909c138000c21480400c020380d026000010030080e8cc14024138000049dc030080e0340904e00000004284021780d024137
  | 8, 2, 10 => 0x400c02038140241302e000010030080e03409418138000001480400c0203809031c00010030083603814024138000000100f0080e0340904dc00000040080e0500917c1370000400ca30080e0500904e000010ae00c020380904c0c8000ec010030080e0242104e000011e800c020380d0241380000400c026dc0e0340904e0000000400c020380d2381370000400c02038090842704e000010020380d0245f04c22800000010030d80e0340904dc000111f00c020380d024138
  | 8, 2, 11 => 0x400c0e0340909c13032000010030d80e0340904c078000049ec030080e0340904e00038c030080e034090481380000400c020380d0241316e000010030380d0242704db880000400c02038140243404e0003b00400c0e0340909c138000047c0030080e0340904e0002b4030ac020380d0241380000400c02038090867a04e0009e40400c020380d02413800052010030080e0340904e000010030080e0340980c13800004338030080d0241301e00000c170080e03409048138
  | 8, 2, 12 => 0x400e390080e0500904e000010033540e0340909c1380000400e7f0080e0341302e000000030080d0241204c0770000400c0203814024130620008440400c020380d0241380000400c020380d0267e04e000010030080e0361c024138000049f4030080e0341302e00001003008cb0340904c0780000400c02038fd024130320002d80400c020383c02413800052010ce00c020380d026000010033e0360380d0241380000400c0203a7c0340904e000010033540203809084138
  | 8, 2, 13 => 0x10030080d1a40904dc000005200c020380d0241270000400e810080e0340904e00000c020380d024210481380000400c02034d40241301e00001003008290380d1001380000400c020380d024136b2000250030080e0340904c188000ae00c020380d0241204e0001480400c02038cb03409800052010030080e15c0d02600089452010030080e0340980000400c020340904c4401e00001003264020380904c0c800280010030080e0340904e000010030080e2a809084138
  | 8, 2, 14 => 0x400e7f0080e0340904e0003b00400c020380d0701380000400c0203a2b0340904e0001480400c020380d350098000030080e03409049fa04e0002500400c020380d0241880000400c02034091685f04e000010a100c0203809084138000049f4030080e0340904e000010020380d0245f04d058000a6010030080d0241301e0001480400c020380d0244480000400c0e2a80d0242704e000a0c0400c020380d0241380000400c02a080e0340904e0002ac0400c0203409168138
  | 8, 2, 15 => 0x400c020380d3601302e00000c990080e034090481380000400c02034140245a04e000010a100c0e0340909c13800000010030080e0344004dc0001003a14020380d0241380000400c020380904c22032000010030080d0245a0481380000400c02a100e0340904e000148a6010030080e034098000ab010020380d0245f04e000010d900c020380904c0c8000030080e034fd0241204e000010030080e178140241380000400c020380d0241312a0000000400c020b40d024137
  | 8, 3, 0 => 0x400c020380d1681302e0000000400c0203865024137000b6010030d80e0340904e0000000400c02034091081370000400c020340904c07032000010030d80e034090701380000400c023045e0340904e000000042c40e0340917c1370000400c02038c80340904e000010d900cd50080e0241380000400c360390a0340904e0003b00400c020340904c07800004a18030080e0340904e0002500400c020380d04c0b80000400c020340909c1301e000010ad0080e0340904c228
  | 8, 3, 1 => 0x400cf80080e0344004e000010020380d0500917c138000000103f0080e0340904dc0000c027ec0e03409048138000523b00400c020380d0260003b00400c020388f02413800004338030080e0500904e000010030080e0344004c07800052010030080e0340909e000010030080e03630024138000040080e0340917c1204e000010030080e03409a241380000400c020380da200904e000010030080e03409a1c138000000104f00c020380d04dc00010030bc020340904c078
  | 8, 3, 2 => 0x400c02a340e0340904e000010030080e03409a30138000041dc030080e0340904e000010030080e32c140241380000400c02038570500904e000364030080e0340904813800004008360380d0241308a000010030080e0340904e8b800094010030080e0340904e000010020380d2340917c1380012e010020380d0245f04e00001003354020340904c07800052010030080e034090320001480400c020380d024f2800004a28030080e0340904e000010030080e02440084138
  | 8, 3, 3 => 0x400c363040e0340904e0000000400c020381b0241370000400c0203814024131120000100300a900380d0241380000400c020940d0245a04e000010030080e03409a3c138000c21480400c020340904e000000030080e050090481370005201003354020380d02600001003008290380908413800004a38030080e0340904e000010030380d0244009c13800000010030080e0841302dc00010030080e034093f8138000030080e034090481308a0000000400c190380d024137
  | 8, 3, 4 => 0x4284030080d0241301e0002980400c0203814024138000042b4030080d0245a04e0000000400c02038091041370000400e920080e0340904e00001003878020380d0241380000305c020380d0241306200071452010030080e0340980000400c2b0080e0340904e0000000400c022540d02407700052010030080e2a80d0260000000400c0211c140241370000400c290380d0242704e0000000400c0e0342704c0b70000400c020380d024f604e000010030080ea440d024138
  | 8, 3, 5 => 0x400c020380d0269604e000010030080e0245f04c0c8000000100328c570340904dc0001003a54020380d0241380000400c02038b00341302e000000030080e2bc090481370000400c020380d0262104e000010030080e03409a50138000ec010030080e0345c04e00049c030080e0340904813800000010030080e0242104dc002ac0400c020380904c0c800004008250380d0245f04e000010030086a0380d02413800003264021140e0340904e0000129300c020380d024138
  | 8, 3, 6 => 0x400c022540e0346204e0003b00400c02038140241380000400c0203809048130320000000400c2f0380d0241370000400c02038140242704e000010030080e0242104c07800052010030d80e0340904e0002d80400c020380d10013800004260030380d0242704e000010030080e2c00d0d0138000042b4020380d0245f04e0000100300a980380d04c0b800004a5c030080e0340904e0000000400c0e0340909c1370000400c022540d0245a04e00014804284030080e034098
  | 8, 3, 7 => 0xe3010030080e0341302e000010030380d0242704c07800004008950380d0245f04e00001003008290380d07013800004890030080e0340904e000010030380d0242725c1380000400c020380d0249a04e000010030080d0245a04c0b80000400c020380d0255304e0000100305c020380d04c0b80000400c360380d0245c04e0000100300836034091681380000400c0203a990340904e000000040080d0245a17c1370000400ca30080d0245a04e000010033e00203809084138
  | 8, 3, 8 => 0x40080e0340917c1302e0000000400c020341301c0b70000400cac008360380904e000010030080e0340904ccf800004008360380d0245f04e0000100300a980380d0241380000428c020380d0245f04e00001003354020381402413800004284031ec0e0340904e0002ac030080e034090481380000400c02034090d05a04e000010033e00e0340909c1380000400c02038650340904e000010030080e2c00d0241380000400c02034091001301e0000109c00c020380d024138
  | 8, 3, 9 => 0x400c02038090841327e000a6c0400c020380d024138000040080e034090d05f04e000010ae00c020380d04c0b800000010030080e024130cdc0000c020380d024128741380000400c02038aa0500904e0000129a00c020380d0241380000400c023040e0344004e0000100305c020380d024138000042b4030080e0340908a000010030080d0245a04c188000a8010030080e0340904e0001480400c020380d024408000030080e0340917c1204e00001003008290340904c078
  | 8, 3, 10 => 0xec010030740e0340904e00000c020380d23409048138000040080e0340917c130620000000400c0207c0d0241370000400c020340916a3b04e0000129c00c020380d024138000040080e034098985f04e00001003008250380904c0c80000400c023040e2c00904e00000c020380d05009048138000042b8030080e0343404e0001480400c020a40e034098000a6010030080e0e80904e00000052010030080e0340b7000e3010030080e0340904e000010030080e0342104c0b8
  | 8, 3, 11 => 0x400c360380d0241e04e000010ae00c020380d024138000b6010030080e0242104e000010030080e034099a01380000400c02038090702104e000010030080e0369f0241380000400c020380d3f41302e0002f80400c020380d0241380000400e9e0080e0340904e000010ad00c02038660241380000400d780080e0340904e0000000400c360380d10013700004284030080e0500904e000010030080ea740d02413800000010030080d0241301dc00010030080e0340904e298
  | 8, 3, 12 => 0x400cf80080d0241301e00001099008820380d0241380000001003008630340904dc002d80400c0e0340909c1380000400c0e034090702704e0000000400c0203849050137000030080e2bc0d0241204e000010030080e034094f013800000010030080916813031c0000c020380d025ad0481380000400c990080e0341302e0001480400c020380d100138000001480400c020380d025c000000400c020388f02413700000010030080e0343d04dc00010ad00c020380904c0c8
  | 8, 3, 13 => 0x400c028d40e024130320002500400c360380d0241380000400c020380da840904e000010ce00c02034091681380000400c360380d3600904e000010030080e034409f813800052010030080e0340901e0001e80400c020380d0241380000400c020380d3f40904e00000c020940e034090481380000400c020380d0241808a00001003328020380d024138000045f8030080e0340904e0000100300aa00380d024138000040080e1780d0245f04e00001003008950380904c0c8
  | 8, 3, 14 => 0x4364030080e0341302e00001003008c103809084138000030080e03409049d904e000010030d80e034091681380000400c990080e0340904e000010030080e024130300b8000940100f0080e0340904e0000000400c7b0380d0241370000400c02038140244004e000010030080e0340904c8c80000400c0211c0e0340904e00001003008360380904c0c8000042b4031a80e0340904e0001480400cf80080e03409800000010020380917c13031c000100328c020380904c0c8
  | 8, 3, 15 => 0x400c020340916813112000010033040e0340909c1380000000c02034091681204dc0001003264020f80d02413800004338020380d0245f04e000010030380d0242730c1380000400c020a40e0500904e0000000400c020381404c0b70000400c02038090d01303200001003008cb03409168138000ad00c020380d0241204e000a8c0400c020380d024138000003b0030080e0341c04dc00010030080e034130880b80000400c020380d102a204e0000009400c020380d024187
  | 8, 4, 0 => 0x400c020380d0241308a000010030080e03409aa013800004364030080e0340904e000010030080ea9c0d024138000040080e32c0d0245f04e00001002038570340917c1380000400c02034d40245a04e0000000400c36038090841370000400c360380d0247104e000010030080e024130600c800003008950380d0241204e000010030380d024275e41380000400ea60080e0340904e000a940400c020380d0241380000400c027ec0e0340904e000010030080d0245aa90138
  | 8, 4, 1 => 0x400c02034090701301e0003b00400c02038b0034138000030080e034090481302e00001003264020380d02444800000010030080e0500904dc001480400c0203809084138000040080e0340917c13112000010030080e0340904eaa80000400c020380d024133b6000000042b4020380d02422700000010033e00e0343404dc0000c020d80e03409048138000a6010030080d0245a04e00001003aa4020380d024138000000080e0340917c1204dc0000ca30080e03409048138
  | 8, 4, 2 => 0x52010030080e03409072000298040080e0340917c1380000400c360380d0249a04e000010030080d0245a92c1380000400c020385e02413032000010030080e0340904ead800052010030380d0242704e0000100300aac0380d02413800000010030380d0249704dc0000c020380d02434048138000040080e034d40245f04e000010030080e0245c0841380000400c020580e0340904e0002d80400c020340904c0780000400c020380d026ab04e0000000400c02038b4024137
  | 8, 4, 3 => 0x400c0203aaf0341302e000010030080d0245a04c0c80000400c020380d3604004e000010030d80e2c00d0241380000400cf80080e0500904e0000112700c020380d024138000030080e0340904813062000010d900c023040e024138000ec010030080d0245a04e000012ae00c020380d0241380000400c02038140241301e000010030380d0245c09c1380000400c02034091682704e000010030080e0340904e028000522d80400c020380d0260002500400c020b40d024138
  | 8, 4, 4 => 0x40080e0340909c5f04e00001003008c10340904c0780000000c2b0080e0340904dc00000c21480400c02034097000ab010030080e0341302e000010030080e034401681380000400d510080e0340904e0008440400c0e0340909c1380000400eb30080e0340904e00001003ac8020380d0241380000400c0e0361c0242704e0000000400c02038af024137002b1010030080e0340904e0002500400c020380d100138000b601003008630340904e0000100300ab00380d024138
  | 8, 4, 5 => 0x30080e1780d0241204e0001480400c023040e03409800000010030740e0340904dc000100341c020380d024138000ec010ae00c020380d04e00038c0400c360380d0241380000400c020380d02413416000010020d80e1780d02413800004364033480e0340904e000010020380d0245f04c0c80000400c020380d17c1302e000010ce00c020380904c0c8000030080e0359b0241204e0003b0040080e0340917c1380000400c170d80e0340904e000010033540203409168138
  | 8, 4, 6 => 0x94010030640e0340904e0000000400c360340904c0770000400c020380d0501302e0002ac0400c020380d0241380000400c990080e034ee04e000010030d4020380d02413800004354020380d0245f04e00001003008a40380d02413800004284030080e0345d04e000010030080e32c0904c0c800000010030080e1002104dc00010030080e034099341380000400c020385702413032000010030080e0341204c0b8002b4010030080e0340904e000010030080eabc0d024138
  | 8, 4, 7 => 0x400c02038090868704e000010030080e0340917c13800094010030080e06c0904e0000000400c0e0344009c137000042b8030d80e0340904e0009680400c020380d02413800003008250380d02413062000010030080e03440a581380000400c020380d2341302e000010030080e024131100c8002b5010030080e0340904e000010030080e0241e08413800244010030080e024130320000000400c020383a0241370000000c020380904813031c00010030080e03440a50138
  | 8, 4, 8 => 0xb6010170080e0340904e0002d80400c02038140241380000400c020380d0241204e000010030080e05009070138000002cc0400c020380904dc00338030080e034090481380000400c020380d0261d04e000010030380d0241e09c13800004338020d80e0340904e00000052010030d80e03409700004284030080d0245a04e000010030d80e0340908413800004ad8030080e0340904e0001480400c020340904c07800000010032c40e0340904dc0001002038aa0340917c138
  | 8, 4, 9 => 0x2b8010030080e0340904e000010030080e0242116813800000010030800e0340904dc0000c02038cb0340904813800004284020380d0245f04e0000125e00c020380d024138000030080e15c0d0241204e0001480400c020380d0245c80000400c360380d3f40904e000010030080e2c00d1001380012e010030080e0340904e0002500400c02038090841380000400cd50080e3500904e00001003008d20380d024138000a6010030080e02413032000010030080e03409adc138
  | 8, 4, 10 => 0xec010030080e02413032000010030080e5e80d0241380000400c020a40e2c00d04e000010030080e0242704c0c8000030080e034090481311200001003264360380d02413800000010030080e2a40904dc002500400c0e0340909c1380000400c020380daec0904e000010030080e02421ae81380000400c0e034d80242704e0000100328c990380d0241380000400c020940e0341302e000ae40400c020380d024138
  | 9, 0, 0 => 0x30080e03409048137010030080e32c0d024138010030080e15c0d024138010ce00c020380d0241380000400c020380904c0c7010030080e1780d024138010030080e0340904c188010030080e034090d0138010030080e0340904c0b801003008360380d024138000040080e0340917c1370100328c020380d02413801003008950380d0241380000400c0203409168137010ad00c020380d02413801003008250380d024138
  | 9, 0, 1 => 0x10030080e03409070138010033e0020380d024138010030080e0340904c0780000400c020380d02413701003008290380d0241380000400c020380d04c0b7010030080e03409100138010a100c020380d024138010030080e2a80d02413801003354020380d024138010030080e0340904c0c83b00400c020380d024138010030080e0340909c1382980400c020380d024138010030080e034d4024138010030080e0340904c448
  | 9, 0, 2 => 0x38c0400c020380d0241380100305c020380d024138010030080e2c00d0241380000400c0e0340909c1370000400c0203809084137010030080e034091c4138010030080e034091681382500400c020380d024138010030080e034d8024138010030080e034090781380000400c020380d100137010030080e034091701381480400c020380d0241380000400c360380d02413701003008c10380d0241382d80400c020380d024138
  | 9, 0, 3 => 0x10030080e0348d024138010030080e03414024138010030080e03409048138010030080e0340917c1382ac0400c020380d0241380000400c0203814024137010030080e0340904c228010d900c020380d02413801003264020380d024138010030080e034fd02413800052010030080e034097010030080e03409084138010ae00c020380d0241380000400c020340904c077
  | 10, 0, 0 => 0x400c020380d024137
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0x38380003f87f0000000000000038380003f87f3c3cf1e6c0000e0706039b36e68000000000000fffff000000003fffffffc0000fc000fffc00003fff00003ffff03fc0fc03ff800000fff83fff0e0706039b36e6bc3cf1e6c0000038380003f87f0000000000000
  | 0, 1 => 0xfc000fffc00003fff000000000038380003f87f3fc0fe073fc0f00000e3e3c778fc3cf1e6fc38c00000e3e3c778c000000000000e0706039b36e6800000000000000000fc000000000000003fff0e0706039b36e6b332cd95b336a00000ffe3c778c000000000000
  | 0, 2 => 0xfc000000000003fff00000000003fc0fc0000000000fff83fff0ffffffffc0000000000000000000000000000003c3cf1e6c0000fffffffffffffc00000000000000000ffffffffc00000003ffff00000ffffffffc00000000000000000fffffffffffffffffffff
  | 0, 3 => 0x330663fc0cc053fc0fe000003980000333200003336a03fc0000336800000fff833360e0706000000003332cd958000000000e3e3c778fc3cf1e6c0000fc03fe01fc70703c3f1e13c38303fc0fc03ff800000fff800000fffff000000000000000000000
  | 0, 4 => 0xfc03f03fc007fffff0007c000f00700000336e60000cd903336003fc0000000000000fff800000e0706000336803332cd95b336000000ffffffffc000ffffffffffc000fffc00000000000000000fffff1c1c388703c30e1903c7300700fc0336800000cd903fff0
  | 0, 5 => 0x3ff8fc03ffff0000fff83fff0e0706039b36e68000000000000038380003f87f3fc0fe070000000000fc0000000000000000000fffff000000003fff00000000000000000000003c3c000000000e3f3e039bfeffbff2ff97bff6f00000000330663f3cfde7f300a
  | 0, 6 => 0xfc000000000000003fff000000fc000000000000003fff0e3fc6000000003332fffd8000000700000336800000cd90333600000000000000000000000000003fc003fc007fc000fff80000ffffff03ffffffffffffffc000fe0706000000003f3efdf7c0000
  | 0, 7 => 0xfc0000003fc000003ffff038380003f87f0000fe003fc00e0706039b36e6b332cd958000000000e3e000003c3cf1e6fc38c00000e3e3c778fc00f0063c00c00000e003c7003c3cf1e6fc38000000000330663ffcfde7ffc0ffc7c7fffc0780fffffffffffff
  | 0, 8 => 0x38380003f87f3ffcffe7ffc0f1f8f9fc64c91940c102080cc95fffff000000000000fff80000003fc0fc03ff8000000000000001c0c1fc673166730dcc6d7309a038380003f87f3300cc053300a00000e3e3c778f030c184b03081f8f9fc64c9194ccd326a4cc95
  | 0, 9 => 0xfc706039b36e6bfffcd95b336afc03f03fc007fc000fff83fff003838fffc0780ffc0fe07003f000000e3e3c778c000000000000fc000fffc00000000ffffc000003ff8fc03ffff0000000000000e0706039b36e6bf3efdf7f336a1c739006736994ccdcd9273365
  | 0, 10 => 0x38000003f8000000fe003fc0000700000336e63300cd953336a00000ffffffffffffffffc0000ff80703fff800c03ffe00ffc00fc000039800003fff00003336a00000000000003fffffffffffffc000fffc00000000000000000ffffffc03ff800000000000000
  | 0, 11 => 0x3fff0003ffffc000ffffc000000000000000003fc000003fc0fe0000039b30663332cc053336a00000000330663300cc053300ae3f3e039bfeff8000000000000fc7c7fffc0780c03f01f8c03f000000000000003fc0cc053fc0fe0706fc64c9197332cd958cc95
  | 0, 12 => 0x383800000000000000000000000000e3e3c778fc3c00003c38c00000e3e3f77eff3cfde7ff38e03fffe3e038873c3c0e193c38c03838000000003fc0fe073fc0fe0706039b36e6b300cc053300a00000ffe3c778c00000000000003ffffffc00000000fffffffff
  | 0, 13 => 0x7c700000780ffc001f8ffc0ffc0000003ffffffff000000000e0706039800000000000000000e0706039b36e68ccd326a4cc9500000000000003ffcf1e6ffc0f03fc0fc03ff80000000003fff0038380003f87f3c00f0063c00ce0706039b36e6b030c184b0308
  | 0, 14 => 0xfc000fffc00003ffff1e6fffff00000e3e00000000000000000000000000330663300cc053336ae0000039800003ff200003ff6f1f8f9fc64c9197ffffffffffff00000ffe3c778fc3cf1e6ffffc0000003830660b030c184b0308e0706e3fbf7fec000000000000
  | 0, 15 => 0x3fff0003ffffc000fffffffff03fffffffffffc000fffffffff000000003fffffffffffffffff03fc0fc03ff803fff0007c000f03800fc03f8000000fe003fff003fff0003fffffffffffffffff00000e3e3c778c3c30e1903c73fc7c71c1fc0f83c03f01e3c07c
  | 1, 0 => 0xfffff00000000000000003ffff038380003f87f003f01f8c03f0fffc003ffff803ffffff80000ffffff000000000000000000000000001c1c38873c3cf1e6c3c73fc000fffc0000000000003fff0038380003f87f3fc000003fc0f1f8f91f870e61b0f1c38cb0f19
  | 1, 1 => 0x3830660bc3cf1e6f0308e0706039b36e6b33200003336a000000003c0783c00f0063c00c03838e3e3ff7fc000000000000fc03ffc03ff803fff0007ffff00003ffc00007fc0000007ffff0e0706039800003332cd95b336afffff1c1c38873ffffffffffff
  | 1, 2 => 0xfc00003fc00003fff00000000f00000e3e3c778fffcf1e6fff8ffffffffffffffffc0fe073fc0ffffffffffffffffffffffc0000038380003f87f3fc0ffff3ffffe38f90398c9197332326a7336afc7c7fffc0780c0030018003f003fff0003ffffffff00003ffff
  | 1, 3 => 0xfffff1c1c38870000000000000fffff1c1c088100c3021800c71fffffffffffffc3c30e193fffffc000ffffc7003ffff1e03fffffc7c7fffc0780c032019080360fffff03ffffffffffffffc000ffffffffffffffc000fff83fff0fc03ffffc007fffff0007fffff
  | 1, 4 => 0xfffff0000000003c30e1900000ffffffc03ff803fffffffffff0fffff000000003fffffffc0000e0706039b36e6bff2cd95bff6f03ff8fc03ffff3fc0ffff3fffffffff1c1c388703020c1103062ff838fffff87f3ffffe073ffff00000e3e3f77ef300cc053300a
  | 1, 5 => 0xfffffffffc3cf1e6ffffffc706ffff36e6bfffcd95bfffffffffffffffffffff00003ffff00000ffe3c778fc3cf1e6ffffcfffff0003f87f3fffffffffc0f03838000000003fc0fe0700000000000003c0783c3cf1e6fc00cfc000fffc00003ffffffffffff
  | 1, 6 => 0xe3e3c778fc3cf1e6fffffffffffffc00003ffffffffffff00000e3e3c778fffffffffc38c00000e3e3c778c000f1e03c38000000e3e3c778ffffffffffffffffff1c1c000003c30e1903c7303ffffc03ffffc000ffffffff0e0706e3fbf7feff3efdf7ff3ee
  | 1, 7 => 0xfffffffffffffc000000000000e0706039b36e6bffffffffffff00000fc03c700000000003fff000000e3fbf7fefc3cf1e6ff3ee038f90003f97f7fc0fe6f7fc0f038f8fc00c9190cc0326a0cc9500000ffffc778fc3cf1e6fffff03fc0fc000000000000003fff0
  | 1, 8 => 0x3c778c000f1e6c0000fc03f03fc007fffffffffc000ffc7c7fffc0780c03f01f8c0000ff83f03fff87ffffffe07ffc0f000380000007f3fc000070000f038380003f87f3ffffffffffff03838e3e3ff7ffffcffe7fff8f038380003f87f000000003fc00
  | 1, 9 => 0xfc7c7fffc0780c000000000000fffc0ffffff803ffffff83fffffffffffffffffffff00000000003fc7fc03ff80c000fff8ffff0ffffffffffffffc3cf1e6fc38cfc000000000003fff00003fc0f03ffffc03ffffc000fff83fff003fffe3e3fffffc3cfffffc38c
  | 1, 10 => 0xfc000039800003fff00003ff6ffc706000000003fffcd958000003fc0ffe3fff8fc3cfffeffffc00000e003c7000000f1e03c38000000fc0000003c3cf1e6ffff000000fc03c7000000f1e03fff0fc7ff03fc07ffffff01ffc000fffffffffff87f0000000000000
  | 1, 11 => 0xffffffc1c388703c30e193fff300000ffffffffc00000003ffffe0706039bf6febf32fd97bf36e03fc0fc03ff800000f1e03fff0038380003f87f3ffffe073fffffffff000000003ffffff800000fc000ffffc778fffff1e6fffff00000e3e000003c3c00003c38c
  | 1, 12 => 0x1f8f9fc64c9197cfdf3eeccc9503fff0003ffffffc0ffffffc0f038380003f87f0000fe0700000038380003f87f3fc0fe073ff6ffffffe3e3c778fffffffffc38cfc706039b36e68000000000000fffffffffffffc00000000000000000000000000000f1e000000
  | 1, 13 => 0xfffffffffffffc00000003fff0e0706039b36e68000cd90333601f8f9fc64c9194000000000000fffff039b36e6bffffffff336a00000000000003fc0fe073fc0f1c0c1fc640100400d00684009003ff8000000003fc0ffff00000e0706039b36e6bffffffff336a
  | 1, 14 => 0x3fc0fc03fff8c000fffeffff01f8f91c04080100c1020800c11fc03f03ffffffffff0007c000ffffffffffffffc000000000000fc7c7fffc0780c03f0000003f000000000000003332cd95b336afc000fffc00003fc000003ffff00000ffe7cf79fc3cf1e6fcf9d
  | 1, 15 => 0xe3e3c778fffff1e6fffff00000000000003fff0007c000fffffffffffffff332cd95b336a00000000000003fffffffc0000fffff039bfeff8000000000000fffff1c1c388703c00e0103c0300000ffe3fff8fc3cf1e6ffffce3fc6ff9bffe6b332fffdbfffa
  | 2, 0 => 0x3fc0fc03ff803fc0fff83ffff038f90000c9194000326a4000003fff0003ffffc000000000000038380003f87f3ff2ff97bff6f00000e3e3c778c00000003c380fc70603ff36e6bfffcd95b336fe0706039b36e6bfc000003fc0f00000000000003f3cfde7c0000
  | 2, 1 => 0xe3e3c778fffcffe7fff8fe0706039b36e68000cd9580000fffff001c388703c30e1900003e0706039bf6febc00f0063c00c03838fc03f87f3fc0fe073ffff0000000000000000000003fc001f8f9fc64c919400032680cc901f8f9fc00c9000ccd326a4cc90
  | 2, 2 => 0xfc7c71c1c00800003001800070fc03ffffcc97fffff0007ccc9f03f00fc03fe800000ff903fff000000ffe3c778c00000003fff000000e3e3c778fc3cfffffc38ce0706ff9b36e6b332cd95bfffa0000000000000000000003336000700fc0000000000cd903fff0
  | 2, 3 => 0xff838000000003ffffe0700000e3f3ee3fbffffc00000000000000000ffffffffc00000003ffff03fc0fc03ffffc000fff83fff0fc7c7fffc0000003f01f8c03f0ff838000000003fffffe7c000000000e3e3f77ec000000000000fc03803fc007f3fff00070000f
  | 2, 4 => 0xfc000ffffffffffff00003ffff00000fffc0000000000003ffff00000000000003ffffffffffff00000e3e3c778fc3cfffeffffce0706039b36e6bfffcd97f336ffc706ffff36e6800000000000000000e3e3c778fc3cf1e6ff3ec00000fc03ff80000000003fff0
  | 2, 5 => 0xe3e3c778ffc000003fc0ffffff0003ffffffffffffc000003fff000000000000ffffc000000000e3ffc77ffc3cf1e6fc38f00000000000000ccd326a4cc95fc000fffc00003fff00003336afc000fc0000003fff00003fffffc700ffff36803fffcd903ffff
  | 2, 6 => 0xfc000fffc00003c3c00003c38c0000003e3c778fc3cf1e6c000cff83f03fff87fffff0007c000ffc000fffc00003fff00003fc0f03fc0fc03f8000000fff83fff003fc0000000000000fff83336003fff0000388700000e1900000e0706039b36e6b332fffdbfffa
  | 2, 7 => 0xe07c7039b37e6f332cdfdf336a000000003c778fc3cf1e6c000000000ffe000003ffc00003fffffc03fffffffffffff0007fffffe0706039b36e6bf3efdf7ff3ee00000ffe3c778fffcf1e6fffff00000000330663fc000003fc0f00000039b36e6b300cc053336a
  | 2, 8 => 0x3c30e1903c73fc00703fc0000ffff0007c000fe3fc6000000003f3effffc0000e0706039b36e6bfffcd95bffff00000ffffffffffffffffffffffc000fffc00003fff00003c38cffffffffc00003fffffffc000000000e3e3c778fc3cf1e6fff8c
  | 2, 9 => 0x1f8f9fc64c9194c0c30624c084fc7c7039b36e6b33fcdfdf336afffff000000003c3cfffec0000038380003f87f3c00f00600000fc706fffff7fec00000000000000000e0000000000000003c380e0706039b36e6b332cd95bff6a03838fc03f87f000000003fff0
  | 2, 10 => 0xfc000fffc00003fff00003fff003ff9fc03ff994000fffa7fff000000e3e3c778fffff1e7fc38fe070603fb36feff3ecd97f336e03fc00003ff800000fff800000038380003f87f3fffffffffc0f00000ffe000003c3c00003fffc03fc6fc03ffe68000fffdbfff0
  | 2, 11 => 0x706000336e68000cd95b336000000e3e000003ffc00003ff8fe0706039b36e6b332fffff336a03fc0fc03ff800000cd903fff00000000000000000000003ffff00000e3e3c778c00000003c38cff800fffff8003ffffe003ffffe0706039b36e6b33200058000a
  | 2, 12 => 0xfc03f03fc007fffff0007fffff007c700000780c00001f8c000003ff8fc03ffff0000ffff3fff0fc706039b36e6bfff000000000fc7c7fffc0780c00001f8003f0fc000ffffc778c000000000000fc00603fc0066bfff00058000f03fff0003ffffc000fff800000
  | 2, 13 => 0xfffff1c1c388700000e1803c7003ff80003ffff0000ffff00000038380003f87f3fc0fe073fc0ffffff1c1c388703c3000003c7300000fc0000000000f1e03fff0fffff000000003fffcd9580000ffffffc0000003fffffffffff01f8f9fc6400000ccd326a4cc95
  | 2, 14 => 0xfc706039b36e6bfffcd95bff6f03fc0fc03ffff0000fff83fffffffc0fffc00003ffffff83ffff00000e3e3ff7ffc3cf1e6fff8f00000000000003c3cf1e6c0000fffffffffffffc000fff80000003800fc03f800000000003fff000700fc03f7800000fdf03fff0
  | 2, 15 => 0xfc03f03fc007ffffffffffffffffffffffc00003fff00003fffffffffffff36e6800000000000003fc0fc03ff80000000000000003fc0fc67ff994000fff83fff5fc03fe3ffc77ffffff1e7fc38f0000003e00078fc3c0006c000c00000000000003fff00003ffff
  | 3, 0 => 0xfc03f03980066bfff0007c000a038000003f8003fc0fe003fc0f038380003f87f3fc3fe1f3fc7ffc000fffc00003fff0007fffff03fc0e003f7800000fff83f3e0fc70703ff36e6f33fcd95f336a038380003f87f3ffffe07ffc0ffc000fffc00003fc000003fc0f
  | 3, 1 => 0x38380003ffffffc0fe073fc0ffc000fffc00003fff00003ffff00000fffc0780c0000000003f00000003830660bc3cf1e6c0000e0706039b36e6bff2ff97bff6f03ffffc03ff800000ffffffff003800fc03ff000000ffe03fff0fc000fffc0000333200003fffa
  | 3, 2 => 0xffffffc03ffff000000000000000000e3e3c778ff3efdf7ff3eee0000ff9800003ff200003ffff000000003c0783c3cf1e6c000000000000000003c3cf1e6fc38c00000fc0000000000fff83fff000000fc03c0000000f0003fff0038380003f87f3fcdfe6f7fc9f
  | 3, 3 => 0xfc706000000003ffffdf7c000000000ffffffffc00000003fff003fc0000336800000fff800000fffff000336803ffffffff3360e0706fffffffff332cd95bffff00000039b36e6800000003336afffff1c00388003c30e1903c70e0706039b36e6b030c18480000
  | 3, 4 => 0xffffc7f8fc3cf1e6fc3fc038380383fe7fbff0ff87bff0ffffff039b36e68000000000000fffc0ffffff800000fff83fff0fc7c7fffc0780c03c01e0c0380fffff000000003ffffe0700000fc03f001c000703c300010000303fc0fc03ff800000fff83c380
  | 3, 5 => 0x700fc033680000000003fff00003f0000007fc0000007c0000fffffffffffffc00000003ffff00000ffffffffc000000000000fc007fffc0000ffff0000ffffffc706039b36e6bffffdf7f336a03fc0fc0000000000fff80000003ff8000000003ffcffffc0000
  | 3, 6 => 0x3838000000003ffcffe7c000000000fc64c919400000000cc9500000e3e3c778fcfdf3eefcf9de0706039bf7fef332fdf7f336afffff000000003fffffffc000000700000336800000cd90333601f8f9fc64c9194cc032020cc05e0706039bfeffb332cd95bff6f
  | 3, 7 => 0x3fc0ffe3fff8c00000000000003fc0fc03ff800000fe003fff0fffff1c1c388700030e190007000000e3e3c778fc3ff1fefc3fce3fff039bfffff332fffff336a00706000336e68000cd9580000fffffffffffffffff0007c000ffc03f03fc007fc000000000000
  | 3, 8 => 0xfc0306000000c1803fff0fffff000000003ffff1e6c000003fc0fc03ff803ffffffffffff00000000000000000fff83fff000000fffffffffc3cf1e6fc38c03fc0fc03ff800000ffffffff000000e3e3c778c000f1e6c0000fffff000000003fffffffc000f
  | 3, 9 => 0xfc00703fc0000c03f0000c000003fc0fc03ff800000fff83fffffffff000000003332fffd80000e0706039bf6fe8000000000000038380003f87f000000003fc0f00000e3e3c778fc3c0006c000c00000000000000000000000000fffc0ffffff800000000000000
  | 3, 10 => 0xe0706039bfffff332cd95b336afc706039b36e6b332cd95b336a00000e3e3c778fc3cf1e6fc38c038f9fc64c9194000326a4cc9503ffffc03ff870000fff93fff0e0706039b36e6b3f3cf9db3f7be0706000000003332cd95b3360ffffffc03ff803fffffffc0000
  | 3, 11 => 0x38380003f87f3fc0fe073ffff1f8f9fc64090140cd026840c911f8f9fc64c9194ccd326a4000000000fc0330000000cc003fff000000ffe3c778fc3cf1e6fc38c1f8f9fc64c919400d326a4009000000e3e3c778c00000003c38cfffff000000003fc0ffff00000
  | 3, 12 => 0xe0706039b36e6b332cd95b336afc03f03fc007fffff00000000fe0000039b3066333200003336a00000e3e3fffffc3cf1e6fc38c00000000000003ffcf1e6c0000fc000fffc00003c3c00003fffcfc7c7fffc0780fc3ff1fec03f003fc0fc0336800000fff83fff0
  | 3, 13 => 0xfffff0018308603c30e190306200000e00000003c3cf1e6fc38003ff8ffe3ffffc00000000000000000000000000000000033360038380003f87f3fc000070000ffffffffffff80000000000000000000fc0000000000000000000fc706fffc00003fffcd95bffff
  | 3, 14 => 0x38380003f87f3fc0ffffffc0ffffff1c1c388703c30e1900000ffffffc03ff800000fff83fff003fc0fc03ff800000fff83fff0fc03f03fc00003fff0007c000f0000000000000003f01f8c03f003fc0fc03ff800000fff833360fffc0ffffff803fff00003ffff
  | 3, 15 => 0xe3fc6039b36e6b332fffdb336a000001c1c38870000000003c7303fc0fc03c7000000fff83fff000000000000003c3cf1e6fc38c03838ffffffffffc0fe073ffff000000003f87f000000003fc0fe0706039b36e6b332cd95bffff1f838fc64c8190ccd32020cc95
  | 4, 0 => 0x3fc00003fe800000fff83ff6000000000000000000ffffc0000e0706039b36e6b33fcdfdf33fafffff03ffffffc03fffffc00000000003fc007fc00000000000fff838fffff87f000000000000003fff0003ffffffffffffc000ffc00003fc0078ffff0006c000f
  | 4, 1 => 0x3800fc0000000000fe003fff0fffff03fc38ffffff0e1fc000ffffffffffc778c00000000000003fff0003ffffc000ffffc0000fc03f03fc007fffff0007c00000000003e00078fc3cf1e6c000c038380003f87f0000fe0700000038380003f87f3ffcffe7fff8f
  | 4, 2 => 0x38380003ff7fffc0ffe7ffc0f1c039006400194ccd000240005ff8ff03fcc97fffff326fc000ffffff00000000000000000000003fc0fc03ff800000fff83fc00e0706039b36e6800000003336afffff03fc007fffffffffc000ffc03f000000003fff0007c0000
  | 4, 3 => 0xfffff0000380703c30e1903c0303fc0ffffffffc000fff83ffff00000fc03ff80000000003fff0fc73f03ff36ffffffcd97f336fe000603980066b33200058000a00000ffffffffffff0007fffff00000000000003fffffffffffffc706fffc0680803f0190803f0
  | 4, 4 => 0xe0706039b36e68000000033360fffffffffffffc000ffffc0000fffff000000003ffffffffffff00000000000003fffffffc0000000000003ffffc0000000000001f8f9fc64c9194ccd00000cc95fc000fffc0000333200003336ae070603ff36fff332cd95b336f
  | 4, 5 => 0x3800e3e3ff78fc3cffe6fff8cfc000ffffc778ffff00003ffffe0706e3fbf7fef332cd95b336a00700e3e3f7f8fc3cfdf6ff3ec03838e3e3ff7ffc3cf1e6fc38ce3f3e039b36e6bff2ff97b336afffff0003f87f0000000000000ff838ffffff7fc000000000000
  | 4, 6 => 0xe3f3e0003f87f3ff2ff97bfc0ffffc0fffffff8fffffffefffff03838e3e3ff7fffc0fe073fc0ffffffe3fbf7feffffffffff3eeffffffffffffffc3cf1e6c0000e0000e3fbc778ff3ef1e6ff3ee03ff8ffe3fffffffcfffffffffe3f3e039bfeffb332cd95b336a
  | 4, 7 => 0xfc000e3e3c778fffff1e6fc38cfc000ffffc778fc3cf1e6fc38cffffffffffffffc00f0063c00cfffffe3e3c778fc3cf1e6fc38cfc7c700000000003f01f8c0000e3f06039bfee6b332ff95bff6a03fc0fc03ff803c3cfffeffff0e3fc6ff9bffe68000000000000
  | 4, 8 => 0x3838e3e3f87f3ffcfe073ff8fe0000ff980000333200003fffae0706e3fb36e6bf3ecd95bf3eefffffe3e3c778ffffffffc000000000e060c1184c0c30624c084fffc6ffffffe6bffffffdbfffffffffffffffffffffcd95bfffffffffffffffffff3efdf7ff3ee
  | 4, 9 => 0xfffffffe3fff8ffffffffffffcffffffc03ffff3fffffffffffffc0001c1c000003c3000003c73fc000fc0000003fff00003fff0007c0fc000780000001f8003f0e3fc6fffbfffeff3effffffffe03fc0fc03ff800000cd903336003ff80003f87f3fc0ffff3fc0f
  | 4, 10 => 0xfffffffffffffffffffffffff0e3f3ee3fbfffffffefff7fffef03fc0fc03fff83c00fffe3fffc00000e3e00700c03c01e0c038003fc0ffe3fff8c000fff83fff0ffffffffffffffff2ff97bff6ffffff0003f87f3fc0fe073fc0fe0000e3f800003f3e00003f3ee
  | 4, 11 => 0x700e003f7800000fdf03f3e0ff838fffff87f3fff00003fffffffffffffc778fffffffffffff03838e3e3c778fffcffe7fc38cfffffffff36e6bfffffffffffffffff0003f87f3fffffffc0000fc000e3e000003fff00003c38cfffffffffffffffffffffffc0f
  | 4, 12 => 0xffffffffffffffc3c00003c38ce3f3e000000003ff2ff9780000ff838ffffff7fffffffe7ffffffffff039b36e6bfffffffc000003fc0fc03ff800000f1e03c380ff838fffc00003ffffe073ffff03fc0ff83ffe0b030fffcbfff8fffff000000003fc0fe0700000
  | 4, 13 => 0xfffffffffffffffc000003fc0f03fc0000000003c3cfffec000003838e003ff7f3fc0ffe73ff8ffffffff9bffe6bfffffffffffafffff000000003c3cf1e6c0000fffff039bfeffbffffffffff6fffffffffffffff332fffdbfffafc000fffc0000003f0000003f0
  | 4, 14 => 0xfff3efffffeffbfffff97bfffffffffe003c7003ffffffffc380ffffffffffffffffffffff336affffffffffffffffff1e6fffffe3838039bf87f3ff2fe073ff6ffc000000000003ffff1e6c0000fffff03830660bffffffff0308ffffffffffffffffcffe7fff8f
  | 4, 15 => 0xe3fc6ff9bffe68000fff83fff0038c0fc00c900000032680cc90fc706ffff36e6bfff00003ffff03fc0ffe3fff8fc3cf1e6fc38cfc000ffffc0783ffff0063ffffe07060018308603020c1103062fffff0003f8003fffffffffc00e0706e39bf7e6b332fdf5bf3ea
  | 5, 0 => 0x3fc01c00388000000e1803c70ffff8ffffffff3fffffff3ffff03fc0ffe3ff803c3cfff83fffc03f000003fe800000ff903ff60fffff000000003fffffffffc0f03fc0e003c7000000fff83c380ffffffffffffffc3cfffeffffcfffffffffff803ffffffffffff
  | 5, 1 => 0xfffffffffffffc000cd9033360fc000ffff0660bfffc184bffff03fc00003f8000000fff83fc00ffffffffffffff030c184b0308fc000000000000000000000000fc000ffff30663fffcc053ffffffffffffffffff332cd9580000fffffffffffffc000f1e03c380
  | 5, 2 => 0xffffffffffffffffffe073ffff1f8f9000000000ccd326a4000003ff8fc03ff803fc0ffff3fff01c000fc6400000ccd00000cc95fffc0fc03ff803ffffff83fff0e3fc6fc03ff803332fffdbfff0e0706e3e3c778ff3efdf7fc38c03ff8fc03ffff3fc0fe073fc0f
  | 5, 3 => 0xfffff039b36e6b332cd95b336afffffffffffffffc0ffff3fffffffffffffffffffc0fe0700000fffc0000000003ffffff800000fffffffffffffffffffffffffffc706fffff7fefffffdf7fffff03fc0fc03ff800000fe003fc00e3f3e039bfeffbfc0fe073fc0f
  | 5, 4 => 0xfffffffffffffc000fe003fc00e3fc0ff9bff803332fff83fffafffffe3e000003ffffffffc38ce0706039806808032019080360fffffe3e3ff7ffffffffffff8f038380000c8190cc032020cc05e3fc6ff9bffe6b332cd95b336a03f380003feff3fc0ff973ff6f
  | 5, 5 => 0xe0706e3fbf7fefc3cf1e6fc38cff8380003f87f3ffffe073fc0ffffffe3e3c778c00000000000003800e003ff000000ffe03ff80ffffffffffffff300cc053300a03fc000000000000000000000003fc0e3e3c778fc3cfffefc38cfffff000000003332cd9580000
  | 5, 6 => 0xffffffffffffff33200003336affffffffffffffffffff83ffffffffffffff87f3fffffffffffffffff0003c0783ffffffffc00c03fc0fc03ffe63300fffd3fffae3ffeff9bffffbff2ffffbfffffffff000330663ffffffff300aff838fffff87f3fc0fe073fc0f
  | 5, 7 => 0xfc706ffff36e6b332cd95b336a038380000380703c00e0103c03ffffffffffffffffffffffc38cfffff039800003ffffffff336a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ba3c48aff87f2a80a8072a80f6fb7fcaeffd7ffebcf9e7fe98fe5f5fa7dbb7f6ea28a947e224afffff9242a554ffffffffd55b0fe4a0fffd5aab3fff56b83ffff93fc0fd13ff801557fff83fff0e5f5fa7dbb7f6fe3cf9e7f63ca6fb7fcaeffd7feaa8a947ea80f
  | 0, 1 => 0xfe4a0fffd5aab3fff56b83ffff4ba3c48aff87f3fc0fe073fc0f25153e3e3c778fc3cf1e6fc38c25153e3e3c778e828a146e820ce0f0e279b36e6a2208905a224ada4a0fdbd5aab3fd756b83ffffe0f0e279b36e6b332cd95b336aff5f3ffffdffbeaa8a146eaa4f
  | 0, 2 => 0xfe4a0924000003fff56b8155b093fc0fd13ff801557fff83fff0fffffffffffffeaa8a947eaa4f2515382428550fc3cf1e6d4180fffffffffffffeaa8a947eaa4f000006dbd5aab000000002aa4f25153efffdffbe828a146eaa4f000006dbd5aab155756b83ffff
  | 0, 3 => 0x4aa2c48af786f3fc0de053fc0fe0400279912a2333244903336a93fc0b513b7801557fff8377f0e0f0e02022444b332cd959112025153e3e3c778fc3cf1e6fc38c4916ce10fc7071694f1e13c38393fc0fd13ff801557fff83fff0fffff9242a554eaa8a947c0000
  | 0, 4 => 0x6c03f02ec007feaa80007c000fc0f0c259b36e63312cd953336a93fc09002a5001557fff8155b0e0f0e271336c4b332cd95b3360000006dbd5aab000000002aa4ffe4a0fffd5aab2aa800002aa4fdaeac1c1c388703c30e1903c7392f80fd137e801557dfb83fff0
  | 0, 5 => 0xdbffcfdbfffff3fd7ffff3ffffeaf2e6fbf7eefaaa08905aaa4f4ba3c48aff87f3fc0fe073fc0f92480fd115a80155756b83fff0fffff9242a554ffffffffd55b02515382428550fc3cf1e6d4180ebf3e6fbffeffbff2ff97bff6f65b5f82cbb576ff3cfde7f718a
  | 0, 6 => 0xb75d3ff53dfd0fd7ff7feffff092480fd115a80155756b83fff0f3fce9202a544b777fffd955b080f00251336801112cd90333602515382428550e828a146c000093fc090aea52b1557fff8155bf25b5f0242a554c028a947c0000e5f5f8242a554ff3efdf7d51a0
  | 0, 7 => 0xda4a0fdbd5aab3fd756b83ffff4ba3c48aff87f3fc0fe073fc0fe0f0e279b36e6b332cd95b336a25153e3e3c778fc3cf1e6fc38c25153e3e3c778fc28f146fc20c25153e343c750fc3cf1e6fc3806fb7fcaeffd7ffffcffe7ffd8fb45c3b7500780d57f57f8d57f0
  | 0, 8 => 0x6fb7fcaeffd7ffffcffe7ffd8f1a0a05824480900c1020808c15fffff9242a554ffffffffd55b093fc0fd13ff800000a9402aa4054acd90cb3166730dcc6d7309a4ba3c48aff87f3b80ec073b80f25153e3e3c778f838e1c6f830c1f0f1d864c9194ccd326a4cc95
  | 0, 9 => 0xfefaeb7db36e6bfffdfbdb77fa6c03f02ec007fffff56bfd55bf4ba3c2512a2d43fc0fe07156406f173ebefdf7beaa8a146eaa0ffe4a0fffd5aab2aa800002aa4fdbffcfdbfffff2a80a9472aa4fe5f5fa7dbb7f6ff3efdf7f73ea8cf3125773699599acd9273365
  | 0, 10 => 0x3a004803f8001540fe003fc00c0f0c259b36e63312cd953336a000006dbd5aab155756b83ffff27a034a43f800d568fe00ffc00fe4a0b7d912a23fff56b8377fa0000000000000155756b8155b0fe4a0fffd5aab3fff56b83fffffffffff53ffd4eaa8a947eaa40
  | 0, 11 => 0x1b5f0002a554c000a947c00004a02048ad582b3fc056003fc0fe0e0c279b32e63332cc953336a40a0c008b30663300cc053300aebf3e6fbffeffaaa0a907aaa4fb45c3b7500780c03f01f8c03f04aa2c48af786f3fc0de053fc0fe0f0e4a266c4db332cd9599925
  | 0, 12 => 0x4ba3c48aff87f2a80a8072a80f25153e3e3c778fc3cf1e6fc38c65b5fe3ebf77eff3cfde7ff38e24a0ce3e1622c3c3c58a13c38c4ba3c48aff87f3fc0fe073fc0fe0f0e279b36e6b320cd05b324ab75d3fff3dff8e828a146eaa4c01b5f6dbfffffc000a947eaa4f
  | 0, 13 => 0x4a16348ad5d2bffc05740ffc0ffe4a0924000003fff56b8155b0e0f0e279b36e6a2208905a224ae0f0e279b36e6a6659b2da66da6f173caefdd7bfffcf7e6ffd8f93fc0fd13ff801557fff83fff04ba3c48aff87f3e80f8073e80fe0f0e279b36e6b230c985b234a
  | 0, 14 => 0xff5f3ffffdffbfffff7fefffff25153e3e3c778e828a146e820cc0e0c259b32e63312cc953336aea4206fbd5aab3ff256903ff6f1f0f1d864c9195ddf76fa5ddb5ff5f3ffffdffbfffff7fefffff2010223830660b030c184b0308e5f5fe7fbf7feea28a947ea24e
  | 0, 15 => 0x1b5f0002a554c000a947c000001b5f6dbfffffc000a947eaa4f0000000000000155756b8155b093fc0fd13ff800000a9402aa4093e80fd13fa801557feb83fff001b5f0002a554d557ffffd55b025153e3e3c778e96ba75ee963c9149054b3c0f83c03f01e3c07c
  | 1, 0 => 0xfffff9242a554eaa8a947c00004ba3c48aff87f2a97a8bf2a9bf6db6002eea52b2aa8a9400000ffffff9242a554ffffffffd55b0251538e5e9dd3fc3cf1e6d69c3fe4a0fffd5aab3fff56b83ffff4ba3c48aff87f3fc0fe073fc0f3a1a23b870e61b0f1c38cb0f19
  | 1, 1 => 0x25153a3c38770fc3cf1e6f4388e0f0e279b36e6b332cd95b336a0101040a3c0783c00f0063c00c6fb7febefff7feaa8a947eaa0f6c03f6f515ad4eaa80007eaa409249ffd115ad4d55756bfffff0e0f0e279b36e6b332cd95b336adaeac1c1c388717d75eb917df3
  | 1, 2 => 0x6c02002ec002b2aa800000000f6f173ebefdf7bfffcf7e6fff8ffffffffffffffffe8ff47ffe4fffffffffffffffffffffffffff4ba3c48aff87f3fd7febf3fdbfe1451279993b2733264d27336a9048035100280000300180027001b5f0002a554d557ffffd55b0
  | 1, 3 => 0xdaeac1c1c388702800801028439a4a01c14088100c3021800c71daeac7dbd7aaf03c30e192be7fff5e0ffffdfab3ffff7f83ffffb45c3b7500780c03a01d0c03606db7f02eea57feaa8a947c000ffffffffffffffffffffffffffffe4bffffd5affffff56bffffff
  | 1, 4 => 0xdaeac1000200403c30e1901430fffffff53ffd4ffffffffffff0fffff9242a554ffffffffd55b0eaf2e6fbf7eefbff2df95bff6fdbffcfdbfffff3fd7ffff3ffffdaeac1c1c388703820c1103863ffebcfffffaff3ffffebf3ffff65b5fe3ebf77efb28ed47fb20e
  | 1, 5 => 0x25153efffdffbfc3cf1e6febcffefaeffff7eefbfffdfbdbffffffffffffffffffffffffffffffb75d3fff3dff8fd7ff7feffffcfffffdaeffd7fffffffffffdbf4ba3c0002a0543fc0fe071540025153c2e3c578fc3cf1e6fc18cfe4a0fffd5aab3fff56b83ffff
  | 1, 6 => 0x25153e3e3c778fc3cf1e6fc38cffffffffffffffffffffffffff25153e3e3c778fd7ff7fefd7bc25153e3e3c778fc3cf1e6fc38c25153e3e3c778fd7ff7fefd7bcdaeac1c1c388703c30e1903c7393fdffd13ffd4d557ffffffff0e5f5fe7fbf7feff3efdf7ff3ee
  | 1, 7 => 0xfffffffffffffeaa8a947eaa4fe0f0e279b36e6b777dfbdb77fa935c0fd13df801557f7f83fff025153e7fbd7fafc3cf1e6fe3ce4ba7d48aff97f7fc0fe477fc0f1b0f0d824c9190cc5326a0cc9525153efffdffbfc3cf1e6febcf93fc0fd13ff801557fff83fff0
  | 1, 8 => 0x115300028550c000a146c00006c03f02ec007feaa80007c000fb45c3b7500780c03f01f8c03f06fa3f4aeff87fffe8fe07ffc0f4803c00ac007f2a8000070000f4ba3c48aff87f3fd7febf3fdbf6fb7febefff7ffffcffe7fff8f4ba3c48aff87f3fc0fe073fc0f
  | 1, 9 => 0xb45c3b7500780c0280140c0240fffe0ffffffab3ffffff83ffffffffffffffffffffffffffffff93fc3fd13ff80d557fff8ffff0ffffffffffffffebcf9e7febcffe4a0daed582b3fff56b83fdbf93fdffd13ffd4d557ffffffff025b5fe3e3e77cfc3cf9e7fc38c
  | 1, 10 => 0xfe4a0fffd5aab3fff56b83fffffefae92422444bfffdfbd955b0b7fd3fff3fff8fd7ffffeffffc01140e103c7001414f1e03c380b75d3ff53dfd0fd7ff7feffff0935c0fd13df801557f7f83fff06c17f02ec057feaa80147c000ffffffffffffffeaa8a947eaa4f
  | 1, 11 => 0xdaeacfd1d7a8717d75eb93fff325153efffdffbe828a146eaa4fe1f1e67bbf6febf32fd97bf36e93fc0fd13ff801557fff83fff04ba3c48aff87f3fd7febf3fdbffffff9242a554ffffffffd55b0ff5f3ffffdffbfffff7fefffff24000e3e142283c3c50a03c38c
  | 1, 12 => 0x3f1f3da66cd59fcfdf3eedcd954bb7f48affd7fffc0ff47ffc0f01a1c0002a0540000a80700000cbe3c6dbffaff3fd2fe973ff6fffffff3e3e77cfffffffffd7bcfefaeb7db36e6aaa88905a224affffffffffffffffffffffffff2515382428550fc3cf1e6d4180
  | 1, 13 => 0xffffffffffffffffffffffffffe0f0e279b36e6b332cd95b336a1f0f1d864c9194888204248805fffffb7dbb7f6fffffffff77fa00000000000001540560015400140c190400100400d006840090dbffc9002a5543fd7ffff155b0e0f0e279b36e6b777dfbdb77fa
  | 1, 14 => 0x93fd3fd13ffd0d557fffeffff01a0a01804080100c1020800c116c03f02ec007feaa80007c000fdaeac7dbd7aaf028008012aa4fb45c3b7500780c03f01f8c03f000000000000001112449011120fe4a0fffd5aab3fff56b83ffff25153ebe7cf79fc3cf1e6fcb8d
  | 1, 15 => 0x25153e3e3c778fd7ff7fefd7bc00000000000000000000000000ffffffffffffffbbaedd7fbb6f2515382428550fd7ff7fed55b0fffffffffffffeaa8a947eaa4fdaeac1c1c388703c00e0103c4325153eff3dff8fc3cf1e6febccf3fceff9bffe6b777fffdbfffa
  | 2, 0 => 0xdbfe0fdbfffab3fd7fff83ffff0105100008110400020424000001b5f0002a554c000a947c00004ba3c48aff87f3fd2fe973fd2f25153e3e3c778fc3cf1e6fc38cecf2e27ff36efbbbacd95b336feaf2e6fbf7eefbfe0df05bfe4f65b5f8242a554ff3cfde7d5180
  | 2, 1 => 0x25153e3e3c778fd7cf7e6fd78ce0f0e279b36e6a2208905a224a48a2c000c20070280080100003e1f1e67bbf6febe20f907be24edbebcfdbffaff3fd7febf3ffff0200048015800154056003fc001f0f1d864c9194ccd326a4cc951f0f1d840c9104ccd326a4cc90
  | 2, 2 => 0x904801410008000030018000706c03f4aec487feaa80007c880f93f80fd13fe801557ffb83fff0b75d3fff3dff8fd7ff7feffffc25153e3e3c778fc3cf1e6fc38cf2f8eff9b7ee6b777dfbdbfffa8040025111280111244903336092f80fd137e801557dfb83fff0
  | 2, 3 => 0xffebc9242a0543ffffebf155b0eff7fefffffffeaa8a947eaa4f000006dbd5aab000000002aa4f93fc0fd13ff801557fff83fff0b45c3b7500780c03f01f8c03f0fffff9242a554ffffffffd55b065b5fe3ebf77eea28a947ea20e6c03c02ec007f2aa800070000f
  | 2, 4 => 0xfe4a0fffd5aab3fff56b83ffff000006dbd5aab000000002aa4f2515382428550fd7ff7fed55b025153e3e3c778fd7ff7fefd7bce0f0e279b36e6b332cd95b336afefaeffff7eefaaa88905aaa4fa5553e7f3d7f8fd3ef5f6ff3ec92480fd115a80155756b83fff0
  | 2, 5 => 0x6f173ebefdf7bffe8f746ffe0ffffff9242a554ffffffffd55b001b5f0002a554c000a947c000025153e3efc77bfc3cf1e6fc38f00000000000000445122804490fe4a0fffd5aab3fff56b83fffffe4a0fffd5aab3fff56b83fffffefa0ffff7eab3fffdfb83ffff
  | 2, 6 => 0xfe4a0fffd5aab3ebc50a03ebcf2515302e28578e828a146c000c6fa3f4aeff87feaa8a807ea80ffe4a0fffd5aab3fff56b83ffff93fc0fd13ff801557fff83fff093fc0b513b7801557fff8377f000a0c000020040000080100000e0f0e279b36e6b777dfbdb77fa
  | 2, 7 => 0xe0f4f279b37e6f332cdd5f336a2515382428550fc3cf1e6d4180fe4a0fffd5aab3fff56b83ffff6c03f6ffd5affeaa80007eaa4fe0f0e279b36e6b736ddb5b73eaff5f3ffffdffbfffff7fefffff4aa2c48af786f3fc0de053fc0f40a0c259b32e63300cc053324a
  | 2, 8 => 0x1430618014302400302400000c0280000c0000f7fdf9242a554ff7fffffd55b0e0f0e279b36e6b777dfbdb77fa25153efffdffbfd7ff7feffffffe4a0fffd5aab3fff56b83ffffffffffffffffffffffffffffff27153ebe3df78fd7cf7e6fff8c
  | 2, 9 => 0x1f0f1d864c9194c8c30624c885f4fcfb7db37e6f33fcdfdf33fafffff9242a554ffffffffd55b04ba3c48aff87f3e80f8073e80ffffffffffffffeaa8a947eaa4f00000e1014200141450a03c380e2f0e6f9b7ee6b772df95bff6adbebcfdbffaff3fd7febf3ffff
  | 2, 10 => 0xfe4a0fffd5aab3fff56b83ffff93fd1fd13ff905557fffa7fff025153e3e3c778fc3cf1e6fc38ce4f1f27fb36fefb3acd97f336e01b400002a5000000a940000004ba3c48aff87f3fd7febf3fdbfb6480fff15aa83d7f56b83fffc93fcefd13ffc49557fffdbfff0
  | 2, 11 => 0x80f0e251336c49112cd95b33606e020ebed5a2b3ffc56a03ff8fe0f0e279b36e6b332cd95b336a93fc0fd13ff801557fff83fff00000000000000000000000000025153e3e3c778e828a146e820cffea0fffffaab3ffffeb83ffffe0f0e279b36e6a2208905a224a
  | 2, 12 => 0x6c03f02ec007feaa80007c000f0014300000500c0000140c000093fdcfd13ffd41557ffff3fff0fefaeb7db36e6bfffdfbdb77fab45c3b7500780c03f01f8c03f0ff5f3ffffdffbeaa8a146eaa4f6c02e02ec006faaa800058000f01b5f0002a554c000a947c0000
  | 2, 13 => 0xdaeac1c1c388703c30e1903c7301b5c0002a5540000a94700000dbebcd8aff87f3fd7febf3fdbfdaeac1c1c388703c30e1903c73935c0fd13df801557f7f83fff0fffff9242a554ffffffffd55b0fffffff53ffd4ffffffffffff01f0f1d864c9194ccd326a4cc95
  | 2, 14 => 0xfefaeffff7eefbfffdfbdbffff93fc0fdbfffab1557fff83fffffffe0ffffffab3ffffff83ffff25153ebefdf7bfc3cf1e6feb8fb75d392428550fd7ff7fed55b0ffffffffffffffffffffffffff93e80fd13fa801557feb83fff093fc0fd13ff801557fff83fff0
  | 2, 15 => 0x6c03f02ec007fffff56bfd55bffffffffffffffffffffffffffffffffffffffffeaa8a947eaa4f93fc0fd13ff801557fff83fff093fc0fd37ff891557fff83fff56d17fe3efc77ffebcf1e7fc38f2401302e00078e8280006c000c0000000000000155756b8155b0
  | 3, 0 => 0x6c03f02c80076eaa80007c000a4ba2048aff82b3fc0fe003fc0f4ba3c48aff87f3fc3fe1f3fc3ffe4a0fffd5aab3fff56b83ffff93fc0f513f7801557fff83f7f0e4f0f27db36e6f33acd95f336a4ba3c48aff87f3fc0fe073fc0ffe4a0fffd5aab3fe856003fe4f
  | 3, 1 => 0x4ba3c48aff87f3fc0fe073fc0ffe4a0fffd5aab3fff56b83ffff0000025100280000000000024025153a3c38770fc3cf1e6f4388e0f0e279b36e6b772df95b776a93fdffd13ffd4d557ffffffff093fc0fd13ff801557fff83fff0fe4a0fffd5aab3fff56b83ffff
  | 3, 2 => 0xfffffffffffffeaa8a947eaa4f25153e3e3c778fd3ef5f6fd3acfa4a0ffbd5aab3ff756b83ffff25153c2e3c578fc3cf1e6fc18c2515382428550fc3cf1e6d418092480fd115a80155756b83fff093480fd13da801557f6b83fff04ba3c48aff87f3fc5fe2f3fc9f
  | 3, 3 => 0xfffff9242a554ffffffffd55b0000006dbd5aab000000002aa4f93fc0b513b7801557fff8377f0fffffb753b7d4fffffffff77f0e0f0e6fbf7eefb332cd95bbb6f00000259912a2000000002224adaeac1c10388403c30e1903c70e0f0e279b36e6b230c985b234a
  | 3, 4 => 0x25153e7f3c7f8fc3cf1e6fc3cc6bb3e6baffe7fbff0ff87bff0ffffffb7dbb7f6eaa8a947e224afffe0ffffffab3ffffff83ffffb45c3b7500780c03c01e0c03c0fffff9242a554ffffffffd55b04802c000c0007028000010000393fc0fd13ff801557fff83fff0
  | 3, 5 => 0x92f80fd137e801557dfb83fff00001f00000054c0000007c0000fffffffffffffeaa8a947eaa4f000006dbd5aab000000002aa4ffe4a3fffd5aabffff56b8ffffffffffb7dbb7f6fffffffff77fa93fc0fd13ff801557fff83fff0fffff9242a554ffffffffd55b0
  | 3, 6 => 0x6fb7f8242a554fffcffe7d55800000048244809000000000880525153e3e3c778fc7df3eefc79ce1f5f279bb7f6f332edd7f336adaeac1000200417d75eb9155b092f80b51336801557dfb8377f01f0f1d864c9194cc832424cc05e0f0e6fbf7eefb332cd95bbb6f
  | 3, 7 => 0xb7fd3fff3fff8e828a946eaa4c93fc0fd13ff801557fff83fff090e8c14102084000308190007025153e3e3c778fc3ff1fefc3bce1f5f279bb7f6f332edd7f336a00b0e000224448000890580000fffffffffffffeaa8a947eaa4f6c03f02ec007feaa80007c000f
  | 3, 8 => 0x92580fd135e801557d7b83fff0fffff9242a554ffffffffd55b093fc0fd13ff801557fff83fff00000000000000155756b8155b025153efffdffbfc3cf1e6febcf93fc0fd13ff801557fff83fff025153e3e3c778e828a146e820cfffff9242a554ffffffffd55b0
  | 3, 9 => 0x2400302400000c0280000c000093fc0fd13ff801557fff83fff0fffff9242a554ffffffffd55b0e1f1e67bbf6feaa20a907aa24e4ba3c48aff87f2a80a8072a80f25153e3e3c778e828a146e820c9248090000000155756b8155b0fffe0ffffffab2aa8a9402aa4f
  | 3, 10 => 0xe0f0e279b36e6b332cd95b336afefaeb7db36e6bbbacd95b336ab75d3f3e3c778fd7ff7fefd7bc010514824c919400020424880593fccfd13ff841557fff93fff0e0f0e279b36e6b373cf9db377ae0f0e271336c4b332cd95b3360fffffff53ffd4ffffffffffff0
  | 3, 11 => 0x4ba3c48aff87f3fc0fe073fc0f1e0e19844090140cd026840c911f0f1d864c9194ccd326a4cc9592e80fd137a801557deb83fff0b75d3fff3dff8fc3cf1e6febcc150d190408110400d206a400900000061a14228000000002820cfffff9242a554ffffffffd55b0
  | 3, 12 => 0xf2f8eb79b36e6b777dfbdb77fa6c03f02ec007feaa80007c000fe0e0c279b32e63332cc953336a25153e3e3c778fc3cf1e6fc38c6f17382428550fffcf7e6d5580fe4a0fffd5aab3fff56b83ffffb55d3b75287d0fc3ff1fed43f093fc0fd13ff801557fff83fff0
  | 3, 13 => 0xdaeac1418308603c30e190347225153e343c750fc3cf1e6fc380fffffffffffffeaa8a947eaa4f92480b5111280155756b8377f04ba3c48aff87f2a80a8072a80ffffffffffffffeaa8a947eaa4f92480fd115a80000000002aa40fefaeffff7eefbfffdfbdbffff
  | 3, 14 => 0x4ba3c48aff87f3fc0fe073fc0fdaeac1c1c388703c30e1903c73fffffff53ffd4ffffffffffff093fc0fd13ff801557fff83fff06c03f02ec007feaa80007c000f0000000000000001700b8001b093fc0fd13ff801557fff83fff0fffe0ffffffab3ffffff83ffff
  | 3, 15 => 0xf3fceb79bb7e6b777fffdb77fa000000c1c1883000000000284393fc0fd13ff801557fff83fff00000000000000141450a0141804ba3c6dbffaff3fc0fe073fe4f0000048ad582b000000002a80fe0f0e279b36e6b332cd95b336a1f0b0d864c8190ccd322a0cc95
  | 4, 0 => 0x93fc0fd13ff801557fff83fff000000000000000000000000000e0f0e279b36e6b337cdbdb33fa25b5f0242a554c028a947c00000000000ac002b000000000000fffebcfffffaff2aa8a8072aa4f01b5f0002a554c000a947c00006c03302ec007beaa80006c000f
  | 4, 1 => 0x93e80fd13fa801557feb83fff06ca3f02ec207feaa80807c000ffffffffffffffeaa8a947eaa4f01b5f0002a554c000a947c00006c03f02ec007feaa80007c000f2515382e28578fc3cf1e6d418c4ba3c48aff87f2a80a8072a80f4ba3c48aff87f3fd4fea73fd8f
  | 4, 2 => 0x4bb7f48affd7fffc0ff47ffc0f0c0310064001948880002400056d07f02ec817feaa82047c000fdaeac10002004028008010000093fc0fd13ff801557fff83fff0e0f0e279b36e6a2208905a224afffff92eea57fffffffffd55bf6c03f02400054eaa80007c0000
  | 4, 3 => 0xdaeac180c380703c30e1903c3393fc0fdbfffab1557fff83ffff000006d115a80000000002aa40ecf3f27ff36fffbbacd97f336f6000e02880066a22000058000a000006dbd5aab000000002aa4f0000000000000155756b8155b0b4582b7500680803f01b8803f0
  | 4, 4 => 0xe0f0e279b36e6b332cd95b336afffffffffffffeaa8a947eaa4ffffff9242a554ffffffffd55b00000000000000155756b8155b0000000000000000000000000001f0f1d864c9194ccd326a4cc95fe4a0fffd5aab3bba44903bb6fe0f0e27bf36efb332cd95b336f
  | 4, 5 => 0x27b53ebe3ff78fd7cffe6fff8cff5f3ffffdffbfffff7fefffffe5f5fe7fbf7fefb3aedd7fb36ea5f53e7f3f7f8fd3efdf6ff3ec6fb7febefff7ffebcf9e7feb8febf3e279bb6f6bff2ff97b776afffffdaeffd7feaa8a947ea80ffffffffffffffeaa8a947eaa4f
  | 4, 6 => 0xebf3e4aaffc7fbff2ff97bfd2fffff3fffffffbfffffffefffff6fb7febefff7fffe8ff47ffe0fffffff7fbf7feffffffffff7feffffffffffffffebcf9e7febcfe5553e7fbd7faff3ef5f6ff3eeffffffffffffffffffffffffffebf3e6fbffeffbbb2ed97bbb6f
  | 4, 7 => 0xff5f3f3e3c778fffff7fefd7bcff5f3ffffdffbfebcf1e6febcfffffffffffffffea8f947fea4fffffff3e3e77cfebcf9e7fc38cb45c392400500c03f01f8c01b0e3f0e6f9bfee6b772ff95bff6ab7fd3ff53ffd0fd7ffffeffff0f3fceff9bffe6a220a945aaa4a
  | 4, 8 => 0x6fa3cebeffa7f3ffcfea73ff8ff2480ff995aa2377756b83fffae4f0ee7fb76eebf3eddb5bf3eeffffff3e3e77cfffffffffd7bc05051c060c1184c0c30624c084fffeeffffffefbffffffdbfffffffffffffffffffffffffffffffffffffffffffffbefdf7ffbef
  | 4, 9 => 0xffffffff3fffcffffffffffffcffffffffffffffffffffffffffda4a01c1c188303c3061803c73fe4a0ff515a803fff56b83fff0905c0b5100780001701f8003f0f7fdffffbfffeff7fffffffffe93fc0fd13ff801112edd03bb60dbffcd8affd7f3fd7ffff3fdbf
  | 4, 10 => 0xffffffffffffffffffffffffffeff7feffffffffffefff7fffef93fd0fdb3fff83d57fffe3fffc24143a3400700c03c01e0c0380b7fd3fff3fff8fd7ffffeffffcffffffffffffffffaffd7fff6ffffffdaeffd7fffe8ff47ffc0fe4400e7f952aa3f3e54b03f3ee
  | 4, 11 => 0x81f40e513f7801516fdf03f3e0ffebcfffffaff3ffffebf3ffffffffffffffffffffffffffffff6fb7fe3e3e77cfffcffe7fd78cfffffffffffffffffffffffffffffffdaeffd7fffffffffffdbffe4a0f3e142283fff56b83d7bcffffffffffffffffffffffffff
  | 4, 12 => 0xffffffffffffffebcf9e7febcfebf3e0202a454bff2ff9795520fffffffffffffffffffffffffffffffb7dbb7f6fffffffff77fa93fc0fd13ff801414f9e03ebc0ffebcfffffaff3ffffebf3ffffb3fc2ff93ffe0b577fffcbfff8fffff9242a554ffe8ff47d5400
  | 4, 13 => 0xfffffffffffffffe8ff47ffe4fb7fd39242a550fd7ffffed55b04bb7ce9afff7f3fd4ffe73ff8ffffffffdbfff6ffffffffffffafffff9242a554febcf9e7d4180ffffffffffffffffffffffffffffffffffffffffffffffffffffb4480b7500280003f00b8003f0
  | 4, 14 => 0xfffbefffffeffbfffffbfbffffffffff343e754fffffffffd7b0ffffffffffffffffffffffffffffffffffffffffffffffffffffebe3c6fbffaff3ff2fe973ff6fff5f392428550fffff7fed55b0fffffb3c3a774fffffffff57b8ffffffffffffffffcffe7fffcf
  | 4, 15 => 0xf3fceff9bffe6b777fffdbfffa130c0d800c900044532680cc90fefaeffff7eefbfffdfbdbffffb7fd3fff3fff8fc3cf9e6febccff4b0ffffdafb3ffff6be3ffffc0e0c0418308603020c1103062fffffda43fd54ffffffffffdb0e1f4ee79bf7e6b736fdf5bf3ea
  | 5, 0 => 0x92e801c10388001430e1803c70ffffcffffffff3fffffff3ffffb7fc0fff3ffa83d7ffff83fffc83f006d13fe801552ff903ff60fffffdaeffd7fffffffffffdbf93fc0f103e7001557fff83d7b0ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 1 => 0xffffffffffffffbbaedd7fbb6ffe5a2ffff5eebbfffd7bcbffff93fc0d803fd001557fff83fdb0ffffffffffffffab8e9c7fab4ffe4a0924000002aa8000000000feeacffff7aef3fffdebd3ffffffffffffffffffbbaedd7fbb6fffffffffffffffebcf9e7febcf
  | 5, 2 => 0xffffffffffffffffffffffffff1f0f1904081104ccd326a44490dbffcfd13ffd43fd7ffff3fff01e0a0d86448090ccd12280cc95fffe0ff53ff803ffffff83fff0f3fceff13ffc4b777fffdbfff0e5f5fe3e3e77cff3efdf7fd3acdbffcfdbfffff3fc0ff473fe4f
  | 5, 3 => 0xfffffb7dbb7f6fbbaedd7f336afffffffffffffffffffffffffffffffffffffffffe8ff47ffe4ffffe09242a5003ffffff8155b0ffffffffffffffffffffffffffffffffffffffffffffffffffff93fc0fd13ff801540ff403fe40ebf3e6fbffeffbfe0ff07bfe4f
  | 5, 4 => 0xfffffffffffffffe8ff47ffe4ff3fc0ff9bffa23777fff83fffaffffff3e3e77cfffffffffd7bca0502271006808032019080360ffffffbefff7ffffffffffffbf0b0304824c8190cc032020cc05f3fceff9bffe6b332edd5bbb6acbf3c6dbffeff3fd2ff973ff6f
  | 5, 5 => 0xe5f5fe7fbf7fefe3cf9e7fe3ceffebcdaeff87f3ffffebf3fdbfffffff3e3e77ceaa8a947e820c03b40e903ff001554ffe03ff80ffffffffffffffba8ed47fba4f93fc09002a5000000a94000000b7fd3f3e3e778fd7ffffefd7bcfffff9242a554fbbaedd7d1120
  | 5, 6 => 0xffffffffffffffbbaedd7fbb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2e3e57cfffffffffd5bcd3fccfd9bffe63757fffd3fffafbffeffbfffffbff7ffffbfffffffff92cbb576fffffffff75baffebcfffffaff3fe8fe073fe4f
  | 5, 7 => 0xfefaeffff7eefbbbacd95bbb6f4aa2c080c380703c00e0103c03fffffffffffffffffffffffffffffffb7dbb7f6fffffffff77fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 700 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 700 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 700 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 700 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 7
  | 7 => 423
  | 8 => 255
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xea15d26b99ae75c4885eb33c68005f17465440a82d1375a9091b1741
  | 7, 0 => 0x27531fb926cf67d32616ccf425b09a142592bbe825302d0b24e08d7223f4142323d66c0123981680228d49a221811b9d213bcf5820e552502095c482208cecac1f88a60e1f150aab1dd37b561c9b82401ba8c3501ad303bf19a37236195e111b1931313f18780cfb16db87d516d9da461677a17614cb53df14a7a45913a9910b130cb9c812344f221224450011ed677b10e7aa0c0f3ad1d20d69f8b30c7697f70c51f0e90b20270b0ae507220ac65b250a373a720975d7d2091783d608d2564307c4f17b074f518406ec4776060a6a3f05f79f46057547160562d82e0508f76c04bc78390469870f04597f0c039d8bc802dd72760285c8da00ddacaa002bd691
  | 7, 1 => 0x51fa356a51b27c0b51234980508cb8124f794c924f29e0d14f10b6a24ddd2f934d599d444d51dbb64d34ddb04be2eb4c4acb698b4a3c5412487a7262471f02be44b8afa143c02be143865724421dfd1941c9edef411cef8640b9507d3fa462ac3e37eaf63e06d4c33d79f0be3d459d153c5a87423b54e5a03abf5c353a13611739b5888339a231d337235dc336fff84636e9b4de36c87d193431acea342ef2dd34169700341521d8335a973e330fd5ca32f7a626327e91ab32607e9c30fdb59830cc821c2eecde952e44bd4a2dc2dfc42dc2b55f2db8c1c32d3c4e342d1f897c2cb24ee02ca25c9e2bb7946e2ba14e5f2b93620728d8faf32898237227b71d74
  | 7, 2 => 0x79f6d0847966c62c787d4dbb7827639378273e62744b2fc6740f871773da92ed72ba791d728c1df77261ed7972311bb1722f1a6071b9222870c409cc7086f366705096566fea429c6dc9ac696da735336cd6c8606c15e9156bc734426b56c2126a77f3216a73980169745b966889e073687693c6679e9220679d2e7c6770f19466dbb40165a0717364b2fce3640b0b2163e67dd563e0daa3638280e96351ed8062ccf2c46212ade960fd27c85ec9c80b5e542e935d8b50955d81b6995d2738d75cbea7345c19f3645b4549cd5b2b97465b2597be5aa9b19959b50b9859b2f5d35908c12d58abd5f65795867e545d04a753f4d42853877f1852ffcd5b52d7e4e8
  | 7, 3 => 0x9d8085719d693aad9cfce02b9c3bf0219b69b2ca9a3a2cdd9a1f044199cf7a309845fb4397acbdb19751a6df97457b0a973c9ebe973c8cc797033c9d96dbb83896d95f6595c5ea9c942c9236928f37499066cae3901edd428fe4f7088eac1c1c8df3f5888d6196138c5bedf68b4205528b41cc588b02c9b08afb01f28a6c67b389a8159289602e07890870db88aaf131887a3a62882df26787c41d70846045eb84408b868422344c83e6ada883d55b4e83b1fbbd82bdd06b817ed133817774a2800163fe7ff077797fefb15a7f34ac6f7f16c98d7e36f1407d6d98b07cea26557c7c8b577c35fc257bfd909a7b694c667b5378e87b35cfc17afae5a77a7d5151
  | 7, 4 => 0xc03691f8bfc0ef26bebb03bdbea24833be31eb63bd5deb7cbd3559e1bd0f724abc6a13d8bc09f5bcb9a197a3b8734063b7599c14b73af671b6b87180b5c738d6b5c72fceb44b4698b3a760c3b398956eb34a013ab2d58441b2d3af00b28eac9cb288bb04b1bad7c1b12b8a76b0a26912b066533bae68b58cae42d19aada54cd5ac013418abb50bbfab5e0574aaab4b85aaa477dfaa2adcf2a9430d46a8a488f4a890d603a84c7657a7d3d57ba7732e94a728727da6daaecca4c3c76aa4bc5e18a49e2640a46037bda454e127a28f9fb3a257c8cfa20951b7a11191f4a0b572eaa00a0aa4a00816c69f5d5d809f5d357f9f15a4db9ee8402f9e57715f9e216545
  | 7, 5 => 0xe5d6ef6ce5ba54d6e59e1bbbe53c10bfe43165f4e3cd5a8ae2989782e270f368e2134819e1f47ebbe11b01c6e0943642e0183b01df9f142bdf752a01df1e4874dedfcd84debad3e1de6f68a2dd85be9cdc3ecb7bdc2f9540dc1e7956db89aee9db640746db2c0f0edb126aabdaeafa2fda925f1dd7d56081d7494f29d70629ebd5f63ab4d53a5323d4f9c91cd40fa247cfa4cb5dcf1008b0cf0f4546ceb9b6ddce7418f4cdea06cecdb5eb8acd88a925cd12eb77ccf611f9cc76e58bc9c41893c9544dabc952a32ec8894cafc8844109c7cf6e20c7bf2e41c7a5d554c4a68e92c412c2bac3de79fcc3569fdbc31ddb72c219a844c1816788c16ce0f6c11c134c
  | 7, 6 => 0xffa51c9eff17005dfe2600bafcef2995fbb3eaeffba17b77fb7b65c8fb70e3a1fb48ea22f9ff19d6f905cab7f88b93dff882ce78f72cb833f6bc8ae0f6819ca5f67a3747f5feb24ef5fe56ccf5aa601df53ae9b1f323f456f29d48ebf1558e16efc8a02feefdf988ee994dd7eda1b045eca7257eec3446d8ebc13645eb5b6847eab87239ea43a18ae8d49d57e804970ae74e6f55e6d02b6de5fdd998
  | 8, 0 => 0x3a93fdb63a5d6d8d378e462f375cae673674907335758c3a353ad8eb343d60ba31cd2cc22f2a78582eaf12402eada9342dbc729b2b44983c298a64c92946da27281f5435264ef7d724ebbc0223ba19b02337f35b22a83ace227957f721bca9591dedaf2f1b5837d81b23c1681aea0a4d1a017ca41795e897166637bb165c071915d5932113753dcd120700081203cd3d11f56dd811984aaf113370610fccaf800f3fa5900ebc67fb0e0eabe20e0815b50dd52f760d82bce40c0d30c80a318f1509d68ccf089092cb0833f08107db97c8074f616d060e483705dedabf053879fc04d926380449746d03b7b6530373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0x7a73dcc577e7dc9d769239d8762e800a75835276757c98e974c2d76b74b531aa748f851c73f5bfea73ce2ab66ffad12e6fe334a96fdeeb236dbc6b376be756ea6992b6f7687be4eb686b79bd67fd978d6673a3f365b7cff064fe0ced62c0d36d61ea5a3f6123ef4760e2837260b4fdac5d9313835985c237586cdc5d57071c3856f6dacc563eb45255eec6f455ca6f1f53064a725169f3c250a5f51e4b68370a4999d4f8493fdda9475dbbe84732c7a146710d20455186bb4518904744fac76444bce07c43007ac44127055141063c8740fbaa5140c7e7073ff68f7c3f2081f13ef803273ebff62d3e95daab3dd234a33d5b38783d4653de3cecc7523b7a38d3
  | 8, 2 => 0xbf043721beaa9bedbd803bb0bc493651bb57e24fb8d96746b8c5c946b87c35b6b873dd03b5f3d32ab2f317fab1c03c6db07cfb78b074c118aec60e88ae13f666ad2b887facd12ef0ac905a35ab2c30bbaa179779a873edcca787170ba4219285a390573ea31aba409f665d639f1e214a9ea809f79e6b37349d88b8ae9c2db8489be8037b9b53d3019a2e810c99a889eb988a940b96d0746a95cf9faa95a5e4029422854893ed392e92e93b1e9222e7708ed83cbc8e6174548dbb17a38d6ad0bf8cbc55858c564a1f8a5c003187eccaff878bfb7786ca8c498552cf1785096e75847d64f584515c6283f51b858162dfe37e6dab6a7df89e587d7af2fe7b9511f5
  | 8, 3 => 0xff4ee851ff1600c5fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def83aaf27f7965a78f60d202bf4d53b27f4062968f3b5d1abf3481209f11ca230f110d2ecf0ec9208f0cb414af08bbb4af023cf4befced22eed407379eb937f53ea6b2033ea52f08fe87f2d23e682d354e2a438f4e04b7191def13f23dd4e61d9d9ce1a0cd8a178c2d85ec19bd7202886d5785759d3803890d3360f72d305d437d2cc32a8d20732cdd12c9509d0a04b2ccfa4eee7cf539ec1cd087d4bccaea0ebcbf8a2e1caea6e3dcad798a1c9d63b18c7b2b977c6961c3bc5d12534c3c94e1ec28895cfc2838668c23db30dc11ea7c2bffa6377bf932072bf5373f7bf203be4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc8100c8100c8100c8100c8100c8100c8100
  | 7, 0 => 0x2000020000000001c8100000020000000001000000000200001000010000000000000020000000002000020000000002c81000000000000000010000200002000000000100001000010000200002
  | 7, 1 => 0x200002000010000100000000010000100000000010000200002000020000000002000000000000001000000000200001000000000000000000000000000002000000000100002000020000100001
  | 7, 2 => 0x200000000000000200002c81000000100001000010000100000000020000200002000010000100001000020000000001000020000200001000010000100002000020000100001000010000100001
  | 7, 3 => 0x100001000010000100001000010000200001000020000000001000010000100001000010000100001000010000200002000010000100001c810000001000020000100002000020000000002
  | 7, 4 => 0x100000000020000100001000020000000000000020000000002000000000200001000000000200000000020000100002000010000100002000000000000000c81000000100002000010000000001
  | 7, 5 => 0x1000010000200000000010000100001000020000200001000010000000002000010000200000000000000100000000020000200000000000000100001000010000100002c8100000000000000001
  | 7, 6 => 0x20000000000000000000100002000010000200001000020000100000000000000100000c810000002000010000000001000010000000002000000000100001000000000100000000000000000001
  | 7, 7 => 0x200002c810000000000020000000001000010000200001000000000200001000020000100001000020000100000000010000100000000020000000002000010000200002000000000200002
  | 7, 8 => 0x1c8100000000000000001000010000100002000020000100001000020000200001000020000000001000010000000001000010000000002000020000100000000010000200000000020000000002
  | 7, 9 => 0x20000000000000020000200000000010000200001000010000000000000020000200000000010000100001000020000100001000010000100001000010000200000c810000001c81000000100001
  | 7, 10 => 0x10000100002000020000000000000010000200001c810000001000000000100002000010000100000000000000200000000010000000000000010000200001000000000000001000020000000001
  | 7, 11 => 0x10000000000000000000200002000000000200001000020000100002000020000100000000020000000001000020000100002000020000200000000020000200000000000000200002
  | 7, 12 => 0x200000000000000100000000010000100000c81000000100002000010000100001000010000000001000000000100001c810000002000020000200001000020000000002000010000200001
  | 7, 13 => 0x2000010000100002000000000100000
  | 8, 0 => 0x200002000010000000001000000000100001000010000100002000000000200000000010000100000000010000100000000010000200000000020000100000000000000200001000010000200002
  | 8, 1 => 0x10000200002000020000200001000020000100000000020000200000000020000000002000010000200001000010000000000000000000000000000000000200002000010000200000
  | 8, 2 => 0x20000100002000000000200001000020000100000000010000100000000020000000002000000000100002000000000200000000010000200001000000000000000000010000100000
  | 8, 3 => 0x1000010000200002000000000100001000020000100002000020000000002000020000100000000020000000000000020000000002000020000100000000020000200002000010000200001
  | 8, 4 => 0x2000010000000000000020000200001000000000100002000020000100002000010000100002000020000200000000010000200002000000000200002000010000100001000020000100002
  | 8, 5 => 0x2000010000000001000010000200001000000000000002000020000000001000020000000002000000000000002000010000000000000000000100002000000000100001000000000100001
  | 8, 6 => 0x200002000010000000000000010000000002000010000200001000000000100002000010000000001000000000200001000010000200000000000000100002000010000100000000010000000002
  | 8, 7 => 0x1000000000100001000010000100001000000000000001000020000200002000010000100002000010000000002000020000000001000010000200002000010000100002000020000200001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 185 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 185 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1757 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1744 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1757 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960))) (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))))) (range_split (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632))) (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)))))))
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
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1198 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 1184 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1198 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800))) (range_split (range_split z8_816 z8_832) (range_split z8_848 (range_split z8_864 z8_880))))) (range_split (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944)) (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024)))) (range_split (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104))) (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266403157678533983882673736923480064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100969__k11_aux

theorem PEqualNP.Outside.V_meta_100969__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403157678533983882673736923480064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403157678533983882673736923480064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100969__k11_aux.upper, PEqualNP.Outside.V_meta_100969__k11_aux.lower⟩
