import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100083__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000f000000000000000fffffffff000f000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeccf0c0feccf0c0aa000000aa000000feccf0c0feccf0c0aa000000aa000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffa00f000fa000000aa000000fffffffffa00f000fa000000aa000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccf0c0f000000000000000fffffffffcccf0c0f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeccf0c0fa000000aa000000fffffffffeccf0c0fa000000aa000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (28, 60), (28, 92), (32, 96), (36, 100), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 28, 28, 32, 36, 40, 44, 44, 48, 52, 52, 56, 56, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 60, 92, 96, 100, 104, 60, 108, 112, 60, 116, 60, 120, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [92582788746336, 92480112189516]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb50c7429
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004444000044440000444400004444000200020002000200020002000200020011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 25), (11, 27), (12, 76), (13, 29), (13, 77), (14, 78), (15, 31), (15, 79), (17, 25), (18, 82), (19, 27), (19, 83), (21, 29), (22, 86), (23, 31), (23, 87), (24, 25), (26, 27), (26, 90), (28, 29), (28, 92), (30, 31), (30, 94), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (68, 76), (69, 71), (69, 77), (72, 76), (73, 77), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (80, 82), (81, 83), (81, 89), (84, 86), (84, 92), (85, 87), (85, 93), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 13, 14, 15, 15, 17, 18, 19, 19, 21, 22, 23, 23, 24, 26, 26, 28, 28, 30, 30, 66, 66, 67, 67, 68, 68, 69, 69, 72, 73, 73, 74, 74, 75, 75, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [70, 71, 25, 27, 76, 29, 77, 78, 31, 79, 25, 82, 27, 83, 29, 86, 31, 87, 25, 27, 90, 29, 92, 31, 94, 70, 82, 71, 83, 70, 76, 71, 77, 76, 77, 89, 78, 90, 79, 91, 82, 83, 89, 86, 92, 87, 93, 89, 90, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [93782092696646]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc0007fff00380fe01fc03fc1e007878f0fcc00f01f9bbb8b19b36600dddbbfffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea057fff4b3d4ff41fd57fc9e15faf8f0fcd2bf0bf9bbb8b39b3662bdddbbffffff52aad3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
def pairsG : List (Nat × Nat) := [(9, 25), (12, 76), (13, 29), (13, 77), (17, 25), (21, 29), (24, 25), (28, 29), (28, 60), (28, 92), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [9, 12, 13, 13, 17, 21, 24, 28, 28, 28, 32, 33, 36, 37, 40, 41, 41, 44, 44, 45, 45, 48, 49, 49, 52, 52, 53, 53, 56, 56, 56, 64, 65, 68, 68, 69, 69, 72, 72, 73, 73, 73, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88]
def r2sG : List Nat := [25, 76, 29, 77, 25, 29, 25, 29, 60, 92, 96, 97, 100, 101, 104, 57, 105, 60, 108, 61, 109, 112, 57, 113, 60, 116, 61, 117, 57, 60, 120, 96, 97, 76, 100, 77, 101, 76, 104, 77, 89, 105, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92548429007968, 61767154407740, 93652652744780, 31015386570812]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce86975f
  | 6, 0 => 0xd61221bdcfc91526ce189fc0ab927ca78b63455073bf584e040579be
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000cc000000cc000000cc000000cc00000300030003000300030003000300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cf3330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4651c0648621068651b06a486516485190648617064635106
  | 7, 0, 0 => 0x4865106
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
  | 0, 0 => 0xe1fe1f0e1cc51e03e0701fc3cf1e01e0f1e33ae000007ffffc00e0000700003c000000001e038e19b990cd9a83dfffff80000000
  | 0, 1 => 0x3ff801ffc0ffffff800003ff000007fffffff1fc1f8fe03c30ffc007fe003f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa1f41d0e1cc51eabea755fc3ff5e0be2f1e33ae95655fffffd00ea900754a83f54a0aa251e03ae39b991cd9a8fdfffffcab57e0a
  | 0, 1 => 0x2ff80157c0a6a9aa000002ff00000354a81f5154158aa03c00ffd007fea83f5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7d9d939f
  | 6, 0 => 0xf476c5d5c3e03a50b31c75fe328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
def pairsG : List (Nat × Nat) := [(6, 70), (12, 76), (14, 78), (18, 82), (22, 86), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 76), (68, 100), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [6, 12, 14, 18, 22, 26, 28, 28, 30, 30, 32, 34, 36, 38, 40, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 64, 66, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [70, 76, 78, 82, 86, 90, 60, 92, 62, 94, 96, 98, 100, 102, 104, 106, 60, 108, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 96, 70, 82, 98, 70, 76, 100, 76, 104, 78, 90, 106, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [81561938312288, 72930026998854, 92557421600844, 50707630809148, 92591412235360, 81562405986374, 59503891210300, 92488735671884, 74956276516448, 92548462691936, 72731483458656]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 5
  | 6 => 96
  | 7 => 40
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xed821937bcc80757b2288337725268623457dd19
  | 6, 0 => 0xaaa68ab3a419e3219fe2d8ea9e3982379cefd9f09406effe93a27af190c14e078eaef7368d5c9d228a22cedb8894dcf88870eb7688224fa4833ce4308329b9df7cb03c9e7829dace77c76deb721a0e6b718be26f712ef3976be170976806fd8b62e1810160b214fe5de93095589137cd576f6dfb5204903b51f8bd794b190a204900c2cb47d0e34d46c0ecab449e8a5c412bec663e29456d37c11af0365b9890321fc6b130d29d682f2285752d59dd0c2d4f03602cc3c1982c81549629ca8cad28952cea24ddc689233de51b20b6c2f51f376cbd195438b6154a00fa10cc2e1b10878fbf0bd32a630a90a29f0794ed700726689d055a1b150474f4880114de3f
  | 6, 1 => 0xfdfd1678fb022fcefa80ba8ff77c9c79f5aa3706f14685faf0d1944fef1d8f74eb478e99eab0f01be93d2e8ae399ed5fe20582fbde441b76d6936ff5d53f521ed2f2f7e6cfe75956cf097fc5c9dcc0d1c0e5ddb8bd6a906fb9965a73b8444e32b6213bcdb43e61abaffe837bae5a0ed7ade52d54adb1ba19ac59e2bfabe7c392
  | 7, 0 => 0xffa47019fb022fcef5aa3706ef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d54a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888951115111511151114001400140014002aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000a888a888a888a888a888a888a888a88941414141414141414141414141414142800280000000000280028000000000055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa88888888000000000000000155555555555555555555555400000002a802a802a802a802a802a802a802a80555555550000000000000000000000008888808088888080888880808888808155555555400140015555555540014002aaaa8282aaaa8282aaa80002aaa800050005000500050005000500050005000
  | 0, 2 => 0xaaaa0000aaaa0000a0a00000a0a0000155540001555400015554000000000002aaaaaaaa22222222aaaaaaaa2222222555500004444000055550000444400000000000000000000aaaaaaaaaaaaaaaa4444444444444444444444444444444400000002aaaaaaa800000002aaaaaaac4444444444444440000000000000000
  | 0, 3 => 0xa0a0a0a0a0a0a0a00000000000000001555555540000000155540000000000000002aaa80002aaa80002aaa80002aaad5555555555555555555000055550000aaaa0000aaaa0000000000000000000155415541554155415541554155415540028002800280028002800280028002800000000444444440000000044444444
  | 0, 4 => 0xaaaa888888888888aaaa88888888888911111111111111115555555555555556a802a802a802a802a802a80000000005555555544444444555555550000000000aa00aa00aa00aa00aa00aa00aa00aa000000004444444400000000444444442828282828282828282828282828282d5440000554400005544000055440000
  | 0, 5 => 0xa0a0a0a0a0a0a0a0a0a0a0a00000000154014001540140015401400154014000888888888888888800000000000000055555555555555555500550055005500aa00aa00aa00aa00000000000000000155115511111111115511551111111112a802a80280028002a802a802800280055555555505050505555555550505050
  | 0, 6 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a141414141414141414140000141400002a802a80000000002a802a800000000050505050000000005050505000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002aaaaa802aaaaa802aaaaa802aaaaa8055000000550000005500000055000000
  | 0, 7 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002aaaaaaaaa802a802aaaaaaaaa802a8055005500550055005000500050005000aaaaaaaa00000000a0a0a0a00000000154155415541554155415541554155416a2a2a2a222222222a2a2a2a2222222255555555555500005555000055550000
  | 0, 8 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa0141414141414141414001400140014002a002a002a002a002a002a002a002a0055550000555500005500000055000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555554000000015401540000000002a2a00002a2a00002a2a00002a2a000050405040504050405040504050405040
  | 0, 9 => 0x155555555555555551111111111111112aaaa2222aaaa2222aaaa2222aaaa22254545454545454545454545454545454aa88aa88aa88aa88aa88aa88aa88aa8815541554155415541554155415541556aaaaaaaa2222222222222222222222255005500550055005500000055000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x50820580514101010e0180051220380500142020c01428406080806
  | 6, 0, 0 => 0x142080e00fb0008786820e0180130a341073ac0029c1a0839b6001421a101c03000a10107320180041a0889800c00a841a08880600146822e1c03000a586820e0180150a5068200c0098508341126001448d041c030008341110041800508341001ec007041a0838c6
  | 6, 0, 1 => 0x4c2841a083b000a116020ead800508a868200c002845208380600a0284101c03000a9c20d040180260a1068200c0020d044888060014225041c0300481420d040180130a1010746c002841a0910061414202101c038008343a122018005403410700c0098508084076
  | 6, 0, 2 => 0x146823a0083000acc6b20e0180041a0839100c002b1600838060014a0d041c03000a1068304018026261420d04c002841abc380600542841a8403000a117020e018004041d19100c00202101c8806001420d420083001a0839d22018005080c10800c002841a0802d6
  | 6, 0, 3 => 0x142080e8403000a343a13a0180041a09d8700c00284741d0806001420d720803002a1420246018005703410700c002841adc38060054284042003000a106b60e0182846a0840700e00284048c0106001420d248403002a146823a018005080840020c014041ad03806
  | 6, 0, 4 => 0x146c4041c03000a084073a01800508361873ec002841a1d080600106c2041c03000a360820e018005080892300c002841b00380600fdf0d041c03000a1010824018005081d0a300c01e846a08380600542841a0803000a341123a0180050809e0700c009841a083916
  | 6, 0, 5 => 0x4c2841a1d0b000a101074601800508083ca00c002841a0a48060014202101c03000a124020e018005661040700c0028d041ce8060014247041c030508084010e01c00508e810700c002841b183806004ca85083413000a122820e0180130a1068220c002820e8ce806
  | 7, 0, 0 => 0x106820e44030508686820e01c2841a0838056e14e041a0838070ac420d041c0380261420d041d82b3083410700e1420d980838070a106820e7403950a106820e01c705083410700e1420d041d18070a10682101c0385092c6820e01c2841b0c10700e002841a083806
  | 7, 0, 1 => 0xa106820e4403800a1068742018985083410700e1420d041c00c700542841a0803050835a820e01c2841ac010700e002841a0801060a1160d041c03850834107006dde85083410700ea02841a0838070a11f0d041c03859a106820e01c2841a09a0700e1420d041c01f7
  | 7, 0, 2 => 0xa106820e8403800a1010746018005080840700c0028d041ce8067e1420d041c03800a10682240182841a0990700e1420d05383807
  | 8, 0, 0 => 0x2841a083806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0eccb2acf40383800f03c600000fffff003fc003ff003f800e0eccbeaffc701c03cf33d700000003c0003ffffc0000000
  | 0, 1 => 0xe0e00000003fffffffffc00e0f80f03f0f9800000000000000000ccb08cf400003fffffc6ff070ffc00fe00000000f03c6
  | 0, 2 => 0xff0000f000f43fc003ff0000000e0efffffcf400003ff0033800000fffffffffc7c4cd354c2fffff00000ffc038380000000
  | 0, 3 => 0x1c0700000000000003ff0000000fff003ff01ffffffff003f8ff00000000003f3fc3fcff3f71c0700f00c04403838000033d
  | 0, 4 => 0xe0efff2acf40383bfffffffe0f80f03f00000383bffffc001f07f0fc0f067fc7c400000c2e3f8ff0c330a380003f2003f8
  | 0, 5 => 0x1c0700f3cc00380003c0f03e6ff1f100000003fffffc0fc3e6e0f80000000000383bf2feb3d00000f03f0f18701c3fffffd7
  | 0, 6 => 0x1c0700f3ccf5c701c03c003d000000f03f0000000003cf3000ff070fffccffc700003c003d0fff80ffff0ffb80003c0003e0
  | 0, 7 => 0xff000ffffffe000003ff00000e0f80ffffff9b83e0000f03c6000000f3cc0038fe3fc3fcfee00e0ecfbeecf7fc003ff003f8
  | 0, 8 => 0xe0f80f03f0f98701c000f03c600e00c03e0f9bfc003c0003e0fffff0f3ccf5c00003c0fc0001c000cf800fe00000030f23d7
  | 0, 9 => 0x3fffff32cab3dffe0efff2aff4739fb3efbbffe0f8efcbfaffffffffff0fc3900e0eccb2acf783e03c0003e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25e1eccb2acf5b7afb76fabff92949fffff503fd013ff503f86debeddbeaffd70bc97cf33d700000553c0503ffffeabafebf
  | 0, 1 => 0xb7f5faaebf8f7ffffffffffffe8fa0f53f0f9a4a526abafc0025616ccb08cf76afa7fffffc6ff6f6fffccffd20a8154f03c6
  | 0, 2 => 0xff404ffd40fe3fd013ff503f8b7f5ffffffdf6dd013ff50378000005514050368784cd354c26d6b600000afc9787a228aa3d
  | 0, 3 => 0x5c2f20a28ca5e4a527ffffd4000bfb002bf01fffffffffffffff404aac00ae3f3fcbfcff3f7140520a00c04495858000023d
  | 0, 4 => 0xb7e1efff6adf49787b76dab7de8fa0f53f0f9adfd7ffffff7d1705f0ac0f065202800000082a3d0da0c330a3b5013f6503f8
  | 0, 5 => 0x5c2f25f3ccf5fa1a83d4f03e6da1e12249520bffffffffffffe8fa0a02b0a9a97c7bf6feb7dc8ba0f53f0f1b7afeffffffd7
  | 0, 6 => 0xdebfbffffff5d70bc97cf33d780900f53f0500401017cf3140ff6f6fffccffd700017c503d0fffa4ffff0ffba1003d4503e0
  | 0, 7 => 0xffd4dffffffe248003ff50140fafe9ffffff9ba3e83d4fc3e692949fffff503afeb7d7fcfee35e5edfbeedf7ff537ffffff8
  | 0, 8 => 0xfafe9ffffff9970bc97cf33d768ea0d53e0f9bfd013ff503f8ffffffffffffe4a527ffffd407d404df940fe130ac974f23d7
  | 0, 9 => 0x3fffffbbeffbfffe1efff6aff5f7bfb7efbbffedfbefdbfaffedf57eab0fc39b7f5feefbfcf7a3e83d4fc3e6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 79 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 79 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 79 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 18
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe0379701d37497c9cbfa0de6b2630033a2731a4e97485f958eac80a878a8109f74da41bc70fa736359c88df7556cd20e4b8d86624541cdfd427ffe9d1c041e2e14e06d240a46a031
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x40100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 40 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 40 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (9, 25), (11, 27), (12, 76), (13, 29), (13, 77), (14, 78), (15, 31), (15, 79), (17, 25), (18, 82), (19, 27), (19, 83), (21, 29), (22, 86), (23, 31), (23, 87), (24, 25), (26, 27), (26, 90), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 96), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 13, 14, 15, 15, 17, 18, 19, 19, 21, 22, 23, 23, 24, 26, 26, 28, 28, 28, 30, 30, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 88]
def r2sG : List Nat := [70, 71, 25, 27, 76, 29, 77, 78, 31, 79, 25, 82, 27, 83, 29, 86, 31, 87, 25, 27, 90, 29, 60, 92, 31, 62, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 96, 97, 70, 82, 98, 71, 83, 99, 70, 76, 100, 71, 77, 101, 76, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 82, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 89, 90, 92, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [92678286101574, 73835292015712, 93661276233804, 33188472250428, 82700388407635, 33222999760956, 93695218830432, 82683138498642, 93588264720716, 81561936220776, 63974800759100, 76060083245664, 74033833593926, 63901786333244, 82666212577862, 82712987453024, 82666212581452, 92488754862412, 73835290053728, 33223003103292, 93652686423628]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 39
  | 7 => 648
  | 8 => 552
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc06b103
  | 6, 0 => 0xfeb0d464f7898844f5d78a13f2a6a8a8e704dad0e538acd8e508611ddf4548b4dacce8dcd12d4ba0d0a22532cec4ab29c9439cb4b96108cfb36cc8c797ec637e928e005d915396898cf978fa8cdb9e198befd71f6cc81a976656fdac5ee26bb45bf6487b5bbe0abb591270ca4a722e714a219f004416949941e778343701c3712eded25f1faf439417f6bf5a168247c714820ea5133958aa06a43c4c
  | 7, 0 => 0x1a82b8fc19f6e38119f698881979665919574436194dd8bf1948a5cc1931313f19011df918fa936918c949bb185335d217f36915179f56e0175e0d3115f90cac15e7beba15e1007b15c9631715bcb09215a62dff158ea45c146ac20b13cca60e11afeca81155d6f410d0e74110c2f5051090d4930f951dac0f4dab8f0e3a65150e150fb00d69f8b30d22bdcc0c5044100ba10a2d0b37ca880a35e04f0a03363809928d3a0983d0930891d3ec07dca6b807b3f6a506eb86ba06e6a5af0679547206702c4b064eee3f05cd0c7905b0d54a04c274a2044817e303d1490503ac647f0313303703037fac02d6b59702bd11b1029be8b601d9bbc601c0a2e700e34541
  | 7, 1 => 0x30b02ba72fa77c282f996bda2f4f3ae72f3605002f1cdf502ea2529b2e44bd4a2e2af0ab2dfeff862dd1e7c02d8fa4172cd197e92cc663a72c6000622b895bc02b57f9062b2ee6b12b00135a2ae907422a79db8b2a5c92ff2a23f4e029e3487529aa2f7d296ceded28e7344628b48a2f27de9f9a279c0d672773b8db277030e4274327e327085b022699e792265d76572637f02726041914259602d1255ab8c6249ed59223e7ab3f23daaaca23aa1506231151c2224f0a2c21b89a86214d3cad20ae55402095c4822086e9f0204a2fe5202710942014f6c61e53b1761e21ba521e0eed781d04ddf91c355ec21bf5e1041baa94c31ae869901a8af6b41a88e08b
  | 7, 2 => 0x4ad8304c4a77870c49dd75b74991c11b48a0f85a48471d164776b23b472c79c246250cd24598f8e7454df6fc44c5664a4405252043ed5e424359180c434e2aa44345d1d142e5da0542b7951a428bfec1427d6d004234e40241ee1c4e406732c9400fab323f0028873e9e3d9f3e64f3fa3e43a00d3e0eeced3df1af803d6d90453d3953f53cabcc2d3c763adf3c3132a73af7f12a3a12801f39f0b0df395d73d23901eade386169bc377e35a037235dc3371bbcba3704460636269e4a35aeeea334b1ebf2348dc0ab347ab70e345d264733f4f10c33d4889233a2557d337549813352c39633153461328181fc327dfa05325fc724318250eb30ea050630c18748
  | 7, 3 => 0x67626fc16747949566ad9f406613f98e65f834e665a071736546d6d46526cf0a64e4a61b646f49c663f6989a6368653462b8b0a9627501436236c44d612176f460e70ced602730d05f57bf115e7a70745e240f755e21f32a5d81b6995c6f7e7f5c6f06355c4483305beaa7ec5a9addfb5a6aa0d55a0910cb59cac03a59c0a23559b0721d587d3034584af1d85843081a57b3b768577b60b056b3e7e055e5f96d5584b287556ef3b354ff352254c5c3a15490727553b93c0053b74a9a530a146a51b227f45127d9684f9b58fd4ef179db4e13becf4deb8f024dce60824d974eeb4d5c95d24d4045134d00fea84c83a5fa4b5bdbda4b4d97c54b4903c74afb74aa
  | 7, 4 => 0x80b06233809a22397fefb15a7f570ff07ebd748f7e44617c7e36f1407e0913087d58310d7d475ee27d0d2faf7c4de4f57bc7bc8f7b205a2c7b0c71ee79f31e1879ceda5379bc33b478c7fc7178a437e7788830f178804a33776d562d76f2570575e5f45875be4e0675ad6749752fe18f73ec8ea57378819a737288607318b35072fb49e772e91992713c407e708c04e07060791570509656703d20ac70303bef6f0d31046e9fc14b6e93a4626e3170506cf2899a6c6df3a36c6033e76c3955c36c1996f76bc734426b7f01cc6b34f9f16b1610486b12ba756acca3e36a5d6d8d6a2a681b69fa57be6931d89668f20d4768810486685cccf8679e9220679d2e7c
  | 7, 5 => 0x9d6834e89d4cdf899d12b76f9cc42ee09cc20a7c9cbdc6f39ca0039b9c8b4a339b7673659b69b2ca9b0d9c679aff38ec9a552cae9a383f6a999572f6998905879969f8b998df513a9886f9ef981c1dba9791c1349757991a97558bde97457b0a96ec295d96c8486896b6da3895ec23b495738f3a93da54a192cbdb9a929e47d1928f374991bbdcff91945fd990faa9728f4736618e8f31768e112fb38deb1aab8d32f1478d2739828c46619089f3052f898c180c88dc4f82884a06e7880cee8687ef607b875bae1686e9adc28698f625868b433b848f9194847892e484219e828395fa12837e504a83134f6282649a208225cf018168d1ec80dbab6280ca7f8f
  | 7, 6 => 0xb4b86120b465892bb422b485b4098ec8b3dd09e5b32dd002b2115aa0b0b64245b026f193afbaf1aeafa095e0af9c5338af750a15af6debc9af44ccefaf44bdc4af2f93d3aee092f6ae322b3fadf88a58adc1bc9cadbe34a5ad49e388ac9d4b7eac5bd2c7ac2a84c5ab915a7fab392a54ab192b4baaf7b587aa9420a4aa5056b2aa1d5a1ca9f31830a9e134e3a92d2baba92d13a9a881cff4a8069e47a7c9973aa699e0a7a69833a6a5fb676fa5f12649a5b5c75aa4d55030a454e127a40dcb03a3f43a8ba3cef1eca2836283a20951b7a1c4a359a14e09a6a0ba5741a08d7b9ca03607f49fe9ec669f73db939f2dd7079e9a6f8f9e57715f9e176ecb9d833d0d
  | 7, 7 => 0xcc731093cc5c9d4fcc478247cb214f4fca78034cc952a32ec945605bc863d337c85e1addc825cba5c813aa97c800b15fc7d6f5bac7a59af4c5f73a04c5d9fc4ec5ab5ab7c59b4121c56630fac537b917c53386e3c4a27a40c3eaac78c38757b6c33fde0ec1ef4465c1dcdf04c1609695c13f4979c13a6001c047c27ebff03c62bfdc2143bf16cc31bea16afebe8be309be1895fcbe0edd4dbdcc3961bd816734bd4bc386bc53f60abc21c0afbbc40b66bb3418a8bace1b3bba2102eeb951b987b94cd0e8b9375b9fb9113bbdb8d0c4b4b8adcae5b84bc6d0b846c6edb7f8275db78e6097b754e947b730d39fb6a0808bb5a4d64fb55bb435b5582c3eb530286a
  | 7, 8 => 0xe2e25028e2a5312be2a40986e238abade13de105e102f5a9dfdd4bbcdec127e9de8d753ade6f68a2de297fe9dd455094dd18b4c9dc9f5b07dc198727dbbbd8b2dbb49797db57c61adae8fa02da99092cda7d8061da706628da222d67d9ec8cf9d9c529f5d969bdaed9653f2fd8c02ba6d8596949d7b888aed79fc674d739dc77d72631afd654ba97d600ba5dd58069dad55aab20d4e71ac7d4d97a80d4c61c2dd46a395dd40d082cd3b13f3bd39c51fed28a48fcd275bea4d202a09cd1d9204fd144a0a0d130158dd126340dd11d97c3d0f9b3c2d0942b99d0563805d008803ecf407144cf1008b0cf007eb0cefcf6b9ce860bb7cd88a925cd886acdcd2dcdf1
  | 7, 9 => 0xfa6d2ca9fa0eb0fff992519bf9573119f9494da8f93ef24ef905cab7f880d5c3f874c9fbf7fd7f57f7db01daf6819ca5f5c805f0f5708b31f55b6da7f4959a9af48dc47df4628877f3ff4328f3c7e213f380d692f2f19ae5f2c866d9f264f621f2426102f1ee5b8bf11a2739f0b3f493f0b3b958f06e3af4f008d9a9efeb3a30ef5f6388eefdf988ee587d50ee4424d3ee0f2c2aee0badebedbdd211edb1d2a7ed853575ed4a3ecaec1a5c24ec1a55b1ec0c0acfeaf3ab7dea4dbb54ea2c7e8ae9d2a346e8d49d57e8b96856e83190e8e7d97a98e7bf7392e6753491e5fd3d0de5d3c32de5a6d24de53a925ee4d7559fe485ba91e4721336e45caeaee43165f4
  | 7, 10 => 0xffe836c7ff3a73d5fed634b2fe8e9fb3fd9c6aa0fc792c06fc6db308fc5978d2
  | 8, 0 => 0x22643afd211ed87820d53b2f20d44a152073dbac1f8b13d91f62a8161f233dd11e7b260f1dedaf2f1d6cc1251d6b14241d29cf891cf51ab41c4397801b5837d81b23c1681a69146e19cec22119532120194af0fa191da05119056fde18c949bb17beeb92179e9253177f261c168f19c115ecdf7b15c9f8f4155b231b14e4c63813e03d4013d5d67113b0aa6912afea601203cd3d12034bf411afeca81147512f1134d98b10fb98ac10cf47f7105fae6e100ddd37100673930f5b4b4d0e0815b50c5d09e50c3965cf0b0609310a7c280e0a1fa6d609de22d1092d7b5907db97c8072f7f9a0703f3cf06d3b6a905dedabf039fa6b502c61e3b01701e9d00274461
  | 8, 1 => 0x40bb73743fa2db913f6bf1183f3c68383ea9d6383e95daab3e8e344a3e70b6583db6d5af3d5b38783d0801793c82caf53c1a0eb13b7a38d33b6409d33ab903833a5d6d8d39d18c61394fb8b4392c4c5d38b59803379bce513758d8c136703f89360b26313415ef493380ffa7326090e231b11721316461b03157935130f8a7682ecb0af82ecb07db2e8161812e5ad0f42de250752d9c2f0a2d8fa4172d5db3a82c54b4db2c07c3d52c05ae5b2b6edaf12b6276682b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb2946da2728e43b1e28d33cda28c93b4a26e769e8263c19f42603f20d25eb3ab625050bbd24582c84242898c823c8f7f122a83ace
  | 8, 2 => 0x5ccd19515c09abb45bd7019d5b104e755abc8ed05ab1743c5aa50f235aa362225a659f515a3189ca5a2ad2705a10bfd658d9d41758afec9557897d1856f6dacc56dcfc7456cab36256bc14ea555817c954faa4b6546fb41b536d36bc52f4ce4052d9dbb352c7434052979231528778155214412e51e8ca4851b693ab5169f3c24fd860234ef8d9b44c976bcf4bc1e32f4b7de2204a80849f49d14abc48c49ed048812873485d335648262bfc47aeab82479eb2bf4747e7a84729fcca462e36a145d30e8d4553225e455186bb454ab35b451c491b451b37f944a1f912431145a443007ac44210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b40fbaa51
  | 8, 3 => 0x757c98e97432ac4a73d6544573c806ee739aba4d733d97b772b08f16723112c2712eded371246430709007b36fe334a96e9f6f316e6019a66ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c7230226c6fb5386c53776b6c0355d96be59fe46ba28d866b6945db6aad1ab56a971b2969a020e96990f250698745fb68cac957686b79bd679d2e7c66a00faf6633c4bb661c891c65a9e55465a3f96a65a071736589e6d0657e3cb1648b31c76341849a6256236e623d59bb61c4ca0961aab76f61437d3a612176f460de9ed75fe8db155f9c88fb5f42f66a5ed814615e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd1
  | 8, 4 => 0x936e5d7d924c0e4492251e76913ca0a890f3b9b090bb5efa9016997d8f0d1f5a8cf9d90f8cf5db518bf9ac1f8bd5dd3d8b46ae338b313f378a80765f8a59084f8a31c0758a2e6d01890870db887fc31787eccaff873abcfc873a7812869920c38679d8ee863e8dca85618e77855fe17685096e7584c7ef0684554d618379858d8335bccb82912c538245fc6c81825f1680761e007edfe1557e66cd0b7e439ce07e29b6107e29734e7dbe67387c64df8a7be224367b71e4607b6994847b4f81ea7a915ed17a73dcc57a4a86af79e8677d796de2c77947844078dc2667781bbe88781b5a2d7761408c775fe21d7718055976ccd5727656ba3b7610422375ae762f
  | 8, 5 => 0xb3294770b2eae545b1b9b89cb1b07a29b12b8a76b0ba412eadeac070adb40031acd12ef0ac857047aba938e9aba72f48ab8343f3aaab0016aa913bfaa9167427a8fc6209a787170ba69ea38aa6132c8fa4dddfcfa3bc95ada2dc573ea2856c09a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9f665d639ee876949e7fde839e6b37349e57715f9ddc40279d7dd3be9d5b548d9d4346a79d1ccf2c9c702a6a9c5450049b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199563c299953801d988a940b9856c76d980b9786973ed5bb971d1063971b78fa971576b396bfd52d95f6170295a94f0e9422854893ef512a
  | 8, 6 => 0xd0a58c92d0a04b2cd08ef8b3cfe6e6c3cf7e006ace21b05ace077de0ccaea0ebcc498e70cb9ed109cb56f0a8caea6e3dcaa8a944ca78034cca6f605dca247a61c95ae30ec93813c2c8056c20c78ef939c749d4ecc712a95cc5d12534c5c05a0ac4c3a943c404d970c3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377be91cc00be9151c1bd29a123bceb6dddbc61b383bbfe3380bbec2fc5bb73ec4ebb3c7291baf6b536bac7e909ba7e2584ba6412eab9b6b765b94a71c2b91526ddb8a6039ab7f3667ab77b7096b7304f88b6e81122b6b9fdb8b6b87180b6ad522db38388a0b36f1e86b359fd8cb3491b5d
  | 8, 7 => 0xee9ef714ee573222ee43f5cfec628b55eb9a0147eb6e52dfea5ac554e9b0e5b2e98d012ee7a23e5ee61bc707e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae28d7487e1b418c1e02ff8c6dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536de1a2cf5dd836026dd2676c2dcdb46dbdba8f6f6db9cc1d4da3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d7202886d64c5e49d5785759d513ef94d4e71ac7d4950c5cd4555e61d4289873d3dcceafd3c2bc15d303e22ad2ef3c3dd2e7ae7fd170931fd134612b
  | 8, 8 => 0xff958801ff42f187ff1600c5ff11ddb5fea82cddfe1aa226fcfd74c7fc53be82fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5f9305a69f891dd94f7c4f1aef7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4e5aef1f4ae1d67f4985f28f43ab31cf39a63bcf2d80fa1f2a17b2cf28e22a6f1551f9cf0cb414af07ed1b1f06e3af4efced22eef56e089ef463ff4eee682d4
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eac905a35abfe9dd5aa83b7fa904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfcccccccccf0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000
  | 0, 1 => 0xffffccccccccccccffff000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000ffffffff000000000000000000000000cccccccccccccccccccccccccccccccc0ff00ff00ff00ff00ff00ff00ff00ff0ffffffff00000000ffffffff00000000ffffffffffccffccff00ff00ff00ff00
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000cccccccccccccccc0000000000000000ffffffffcccccccc0000000000000000ffff0000ffff00000000ffff0000fffffffffffffcccfccc0000000000000000fa00fa00fa00fa00fa00fa00aa00aa00ff00ff0000ff00ffff00ff0000ff00ffffffffffffff0000ffffffffffff0000
  | 0, 3 => 0xf000f000f000f000f000f000f000f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffff00000000f0f0f0f000000000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f00ff00ff00ff00ff00ff00ff00ff00f00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 4 => 0xffffffffccccccccffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffccccccccf0f0f0f0c0c0c0c0ff00f000ff00f000ff000000ff000000ccccc0c0ccccc0c0cccc0000cccc0000ff000000ff000000ff000000ff000000
  | 0, 5 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffffcfcfcfc000000000000000000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 0, 6 => 0xfffffffff0f0f0f0fffffffff0f0f0f00000ffff0000ffffffff0000ffff0000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff0000000000000000ffffffffffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffff0f0f0f0ffffffff00000000
  | 0, 7 => 0xffffffffccccccccffffffffcccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333
  | 0, 8 => 0x333333333333333300000000000000000000000000000000ffffffffffffffffffffffff00000000ff00ff0000000000ff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffccccccccffffffffffffffff
  | 0, 9 => 0x33ffff0033ffff0033ffff0033ffffccccffccccccffccccccffccccccffccffff0000ffff0000ff000000ff000000ffffffff00000000ffffffff0000fffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0fff0fff0fff0fff0fffff0f0ccccc0c0fffff0f0ccccc0c0aaaaffffaaaaffffaaaaffffaaaaffff
  | 0, 10 => 0xffffffffffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f000000000ffffffff00000000ffffffff00000000cccccccc00000000cccccccc0f0f0f0f0f0f0f0ffffffffffffffffffafafafaaaaaaaaafafafafaaaaaaaaaccccccccccccccccccccccccffffffffccccccccccccccccffffffffffffffff
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f000f000f000f000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaffffffffffccffcc0000000000000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0f0f00000f0f0000000000000333333330000000033333333
  | 0, 12 => 0xffffff00ffffff00ffffff00ffffff00ffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0f00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 13 => 0xfffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccffff0000ffcc0000ffff0000ffcc000000ffffff00ffffff00ffffff00ffffffaa00ff00aa00ff00aa00ff00aa00ff00ffccffccccccccccffccffccccccccccfcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 0, 14 => 0xf0f00000f0f00000f0f00000f0f0ffff00f0ffff00f0ffff00f0ffff00f0fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00fffffffffcccfcccfffffffffcccfcccfcfcfcfccccccccc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fff
  | 0, 15 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaffaaffaaffaaffaaffaaffaaffaaffcccccccccccccccccccc0000cccc000003330333033303330333033303330333ffccffccffccffccffccffccffccffccfc00fc00fc00fc00fc00fc00fc00fc00f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 0 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000fff00000fff0000000000000333333330000000000000000ffffffffffffffffff000000ff0000003333303033333030333330303333303000000f0f00000f0f0000ffff0000ffffffff0000ffff00000000000000000000f000f0f0f000f0f0f000f0f0f000f0f0
  | 1, 1 => 0xff00ff00ff00ff33333333333333333030303030303030f0f0f0f0f0f0f0f0f000f000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fff00ff00ff00ff00ff000000ff000000fcccccccfcccccccfcccccccfccccccc050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 2 => 0xcccccccccccccccccc00cc00cc00cc00fffff000fffff000ffff0000ffff0000fafa0000fafa0000aaaa0000aaaa0000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc
  | 1, 3 => 0xffccffccffccffcc000000000000000000ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffffffffffff00000000ffff000000000000ccccccccccccccccfcfcfcfcfcfcfcfcfafafafafafafafafafafafaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaafffffffffffff0f0ffff0000ffff0000
  | 1, 4 => 0xffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3cccccfcfcccccfcfcccccfcfcccccfcfccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffff0000ffcc0000ffcc0000ffcc0000ffcc0000
  | 1, 5 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00f0000000000000ff00ff00ff00ff00ff00fffa00fa00aa00aa00fa00fa00aa00aa00ffff0000aaaa0000aaaa0000aaaa000000000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff
  | 1, 6 => 0xf0f0fffff0f0ffff0000ffff0000ffffffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ffffffffff00ff000000000000000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc0000aaffffffaaffffffaaffffffaaffffff0f0f00000f0f0000ffff0000ffff0000
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffcccccccccccc0000000000000000ffffccccccccccccffffccccccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffff0fff0fff0fff0fff0fff0fff0fff0fffffffffffccccccccccccccccccccccccfaaafaaafaaafaaaaaaaaaaaaaaaaaaa
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffff000fffff000fffff000fffff000fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 1, 9 => 0x33333333333333333333000033330000ffccffccccccccccff00ff0000000000ccccccccccccccccffffffffcccccccc00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000
  | 1, 10 => 0xff0f0000ff0f0000ff0f0000ff0f0000ffff000000000000ffff000000000000ffffffff00ff00ff00ff00ff00ff00fffffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f000f000333333333333333333003300330033000033003333333333003300333333333300003333333333330000333333333333
  | 1, 11 => 0xffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff00ff00ff00ff00fffffffffffffffffff0fff0f0f0fff0f0f0fff0f0f0fff0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 1, 12 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 1, 13 => 0xaaff0000aaff0000aaff0000aaff00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0000000033333333ffffffffffffffff00000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0ffffffcfcfcfcccccccccfcfcfcfccccccccc
  | 1, 14 => 0xffffff00ffffff00ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033aaaafafaaaaafafaaaaafafaaaaafafa0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffffffffffffcccccccc00000000ffffffff00000000f0f0f0f0
  | 1, 15 => 0x3333333300000000ffffffff000000ff000000ff000000ff000000ffffffffffffff0000ffffffff00000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffccccccccfa00fa00fa00fa00aa00aa00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafa
  | 2, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 2, 1 => 0xffcc0000ffcc0000ffcc0000ffccaaaaaaaaaaaaffffaaaaaaaaaaaaffff000f000f000f000f000f000f000f000fffccffccfcccfcccffccffccfcccfcccffffffffccccccccffff0000cccc0000cccccccccccccccc00cc00cc00cc00ccffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff
  | 2, 2 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff00ffffff0000ffff00ffffff0000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fcccfcccfcccfccc0000000000000000fffffffff000f000ffffffff00000000
  | 2, 3 => 0xffff0000ffffffffffffffffffffffffffffffffffffcccccccccccccccc00ff00ff00ff00ff00ff000000ff0000f0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000
  | 2, 4 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc00ffffff00ffffff00ffff0000ffff0000fffffffffcfcfcfcfffffffffcfcfcfcffffccccffffccccffffccccffffcccc
  | 2, 5 => 0xffff0000ffff0000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff000000ffff0000ffff00ffffff00fffffff0000000f0000000f0000000f0000000f0f0f0f0f0f0f0f0f0f0000000000000f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff00
  | 2, 6 => 0xffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000fefefefefefefefeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0000000f00000000303030333333333030303033333333300000000333333333333333333333333fffff0f0fffff0f00000000000000000
  | 2, 7 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000fcccfcccfcccfcccf000f000f000f000fafa0000aaaa0000fafa0000aaaa0000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fcfcfcfcfcccfcccfcfcfcfcfcccfcccfcccfcccfcccfccccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0c
  | 2, 8 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffccccccccff00ff00cc00cc00
  | 2, 9 => 0xfcfc0000fcfc0000fcfc0000fcfc0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ccccffffccccccccccccffffcccccccc
  | 2, 10 => 0xffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff00ff00ff00ff00ff0000000000ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffccccffffcccccccccccccccccccc
  | 2, 11 => 0xf0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffffffff000000000000f000f000f000f0000000000000000000ffff0000ffff0000f0f00000f0f00000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000ffffff00ffff0000ffffff00ffff0000
  | 2, 12 => 0xfffff0f0ffff0000fffff0f0ffff00000303030303030303030303030303030300000000000000003333333333333333ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 13 => 0xffff0000ffff0000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 2, 14 => 0xf0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccfffffffff000f000fffffffff000f000fff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 2, 15 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfccccccccccccccccc
  | 3, 0 => 0xff00ff00ff000000ff00ff00ff000000fcfcfcfcfcfcfcfc0000000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 3, 1 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x244407108040ac00048803e1e00815800040187438010db00012040d02c020560002408190382c02c000200c300b00815800040185c02000b3000120401838021560002406070580428c000481006070084d80009020481c0b02b00008110382c02056000401e03038040ac000200c1c0d00831800090202c020a02b00012040401c0c056
  | 6, 0, 1 => 0x1006070580466c00138c8060700815800090200c160118b00060040181c02156000240803178045cc000481c160116815800090201c16011630001204018ac160160002454290f0040ac0004810062800855800270200c4c0102b00012031282c02056000900607058040ac000200c1c0106059812040181c02000ab80012040188c021b6
  | 6, 0, 2 => 0x200c3a010d859800370200c040102b00012360181c160160009c08030380400c00048d40e0b0081580009020480e0b02b00012030580468056
  | 7, 0, 0 => 0x24084a0f804700570009c0803038040a0c70002492040181c020570011812040181c1648700024083905804781b7000240803008f80a4770011808030387416017000100645038040a1670002408030382c88057000240803218047c057000240842058047c4170010012040181c02057000fc1203008f87a057000240807068047805700024760705804740570002408031c804701b7
  | 7, 0, 1 => 0x2416011f0f07a0570014c1204018e416017000240803038042a1b7000240607240f40a1670002408032901c0a16700024080303944020570002406011c0f87a057000240607008f40a477001408c090200c023e7000240607058049e057000248407058047a417000240607270047a057001181204018381601700024064d058047c0570013008030382c020570011812040192c16017
  | 7, 0, 2 => 0x24080705804c205700024080305804c005700024065f058047a0570002408030382cbc057000fc12040181c025d7000240607059707a05700024085b05804b4057000240659058047a05700024080303804b00571f8240803038040a0080002408031c82c020070015c08030702c020c700024ac031487802057000100e011e154a8057001408c090181c023d70011812040189816017
  | 7, 0, 3 => 0x2408073700478057000fc126d0181c0205700024ce0705804d80570002408030382cd605700024086a0380478057000fc12040181c022e70002408203481c020570002408033402c0205700024ce20058047c05700024080305804cc05700024ca030382c0205700024c8030382c026370002408620382c020570011812040181c1a0170000c0e0b240f4aa0570002408030f87802057
  | 7, 0, 4 => 0x15c080303834020c70002408033a82c021b70002408740382c0205700024064d038040a167001cc12040181c020570011812042507c160170481006070083036168000240803038040a727000240807008f00a157000fc12041501c020570002408420380482167000dc0617058047a057000240807059c47805700024080705804e00570002408030382c026f700024ca032c82c02057
  | 7, 0, 5 => 0x10840705804aa417000fc0607008f4aa0570002408034002c02057001fc1204019f816017000fc12040181cfa0570015c080303804700c70002408032c9f00205700118080303804aa54700024082a038047005700024080303804f6057001181203058047c3d700024087a3c81c0205700024067805804ee05700024ec030382c020570002408011f0f00a167000fc0803008f8aa057
  | 7, 0, 6 => 0xc9a0705804aa0570002408030e0047c057000fc120401a1c02057000250c030382c02057000240803038040a8570002406840382c0281700024080303805060570015c080705804780c70002408033492c020570002408032f8040a1670001006011c0f8aa057000100607009540a4770002406070580504057000fc12640181c02817000240e011e0f40a1670002408032c8040a167
  | 7, 0, 7 => 0x24ca220382c02057000240803038051c057000dc08030b8040a16700024088b2c82c0205700024c80303804708170011812043500c0e0170000c0e011c0f4aa0570002408034682c020570002408030580518057001408c040181c02557000240803039f47005700024088b0382c020570002408034501c020570001016011f0f0aa0570002408030382d120570002408030580510057
  | 7, 0, 8 => 0x2408074b80478057000252c030382c0205700010065f05804aa05700024ac8b0382c020570002408030382d2a0570011812040181c02157002500893058047c0570002408030382d240570002408030382d2205700024c80705804788170001c16011e0f4aa05700010065905804aa05700024ce20038040a1670011812900200c0e0170002406070e0047a057000240807058051e417
  | 7, 0, 9 => 0x1181203038047a167000240807058053c0570000c8a4d0382c020570002408031c82d321b700024080303a7402057000113803038047005700118120401a6c0e017002512607058047a0570002408034d01c160570001084450382c02417001181204018047c16700024ca031482c02057000fc1204018a002057000fc12040181d320570002408030382c0c0570002530030382c02057
  | 7, 0, 10 => 0x24084a3487c0205700010061d058047c057000240807008f0a8057001180803058047c55700024080705a64780570002408030580544057000246407058047805700010060705805420570002540032582c020570002408070f0047805700024080303a64700570002408420382c029f70011812041501c16017000246403038047005700011380705804780570019c400705804aa057
  | 7, 0, 11 => 0x24ac03148040a1670011812040181d2e017002a00607058054e0570002408035302c020570000c0e1d058047a057001180607058047a5570011812040181c167d700024080303a9402057000100e011e1540a1670001006452f82c02057000100617058040a007000240803059207c05700024086903804780570002408a40181c0205700024ca030f82c020570002408030382d46057
  | 7, 0, 12 => 0x2560030382c020570002408af03804700570001006070e004aa057000fc12a00181c020570015c12040181c021570002408ae0382c020570002408080382c02057000240807058055a0570002408035601c160570002408030382d56057002500893038040a16700024060e058047a05700140120403804780570002408030382d5405700024064b058047a0570002406070580552057
  | 7, 0, 13 => 0x24080303938020570011812040181c025471b8240803038040a1580011812040181c169970011812320181c16017002d812b50181c02057000240803068047c05700158062905804aa05700024080303805681670002408030382d6605700024844d0382c024170011812040181c3c0170002564030382c020570002408030382d6205700118089c0181c16017000240626058047a057
  | 7, 0, 14 => 0xfc12650181c02057000240803070040a167000240639058047a1b700024064d0382c02057000240803039200a1670002408422f82c0241700024084a058057405700024082a0387802057000240607068047a0570001006070e8040a16700118080303804aa1670002408075c8047805700025400705804780570002408030382d70057001181204019a40e017000240607058056e057
  | 7, 0, 15 => 0x2408030382cb805700024080705af078057000240803130040a16700024ca031c82c021b70019138030382c028170002408032c82c02057000240807008f0b0057000240803038040abe700024941f058047a0570001006011f154a8057000257a04038047805700024080303af07005700040128b0382c02057000240607058057605700024064d2f82c02057001408c090200c0e017
  | 7, 1, 0 => 0x1008c090200c0e0170002408036202c021b70002586030382c0205700010060e05804aa0570009c1204038047805700024080303b08020570011812045781c1601700025820705805800570000c0e011e954a805700010064b05804aa05700010060705920aa057001187e090201c023c700024ca030380470057000404e040181c020570002408035f82c020570002408032f82c02057
  | 7, 1, 1 => 0x2408031c80436167000240803008f80a1570002408030382d9605700118120403804703c70011812040181d72017000c008030b82c0205700024080305805940570011812a00181c1601700024060705805920570032012040181c020570002408030382d8e05700024086a018047c057000100607058058c0c700024ac032c82c0205700024ca070580478057000258a200382c02057
  | 7, 1, 2 => 0xfc1204039f4780570011812bd0200c0e01700024080303805a2057000240607008f40a15700024084a0f8040a16700024080303805a00570002408073e00478057000240803038059e05700024ec0705804780570002408036701c02057000fc12044581c02057000fc60040181c0205700024d403038047a0570002408034d03816057001199a090200c0e0170002406290580598057
  | 7, 1, 3 => 0x41ac03038047005700024080705805aa0570002408036a02c021b70002408420382c02b470015c0803058047c0c7000fc12040181c0c0570002408036982c0205700010063905804aa1b700024082a058047c05700024088b03804700570011812040181c16bc70002406011f0f40a1670002408220382c0205700010060706804aa0570011812040181c0258700024080303805a4057
  | 7, 1, 4 => 0x24c803058047c8170000c16011f0f4aa05700024080705a44780570037012042101c16017000240803059f47c05700041ac0705804780570015c0607058047a0c70002408036d82c0205700010941f05804aa0570002408036d0bc02057000245407058047a0570036412d80181c160170011812650181c160170002408073e8e078057001184e090200c0e01700025ae03058047c057
  | 7, 1, 5 => 0x24080305805cc0570002408030382dca057000100645038047005700010061705805c80570002406074b8047a05700025c607058047a0570002408e20382c020570002408037082c020570011812040181cf801700010060e058040a0c7000240607059f47a05700024080705b80780570002408034b8047c05700025be030382c020570002408030382dbc0570002408036e82c02057
  | 7, 1, 6 => 0x2408e80380478057000240803348047c057002700607058047a0570015c08030380418167000240803008f8a805700024080305a647c057000100607009540a15700024080305805ce0570011812044581c16017000246403058047c05700024082a038040a167000fc12040401c02057000108a0705804780570002408030f0047c057000113803058047c057000fc1203039207a057
  | 7, 1, 7 => 0x2408520382c78057000240607008f4a805700024060705a647a05700024080305805dc057003b412040181c02057000240803038180a15700010060705805d8057000240803038040aeb700024060705ba87a05700024080305805d20570011812040382cfa3c70001006011f1540a1670011820d60181c16017000240607240e07a0570002406070f0047a0570002408032901c70057
  | 7, 1, 8 => 0x24060705bcc7a05700024ca030382d32057000fc12042101c0241700024ac0305805e405700010540705804aa05700024c80303805021670000c0e011e9540a167003c412040181c02157001401204018047c057000240803039f40a16700024c803039f00281700010060705805e0057000240669038047a0570002408030702c02057000240e0b240f07a0570002408030382dde057
  | 7, 1, 9 => 0x24084203804704170002406fb058047a0570002408af058047c0570002408077d0047805700024c88b0382c0281700024080f0181c02057000fc1204008f8780570002408030382df2057000249a07058040a417000fc12032681c020570002408030382df0057001401203038047a0570002408036d12c0205700025ee200382c0205700025ec0305805ea05700025e8030382c02057
  | 7, 1, 10 => 0x118120401ba00e01700024080303805fe05700024064d03804700570001006074b804aa057000fc1207008f07a057000fc120401964020570011812045200c0e01700024400705805fc05700190060705804aa817000113803038040a16700250124d0382c020570011808032281c16017000fdfa040181c02057000100607059f4aa05700024060705bf07a057000113803039f002057
  | 7, 1, 11 => 0x1408c090201c023c7000240808038040a157049580803038040a15800011388b0382c020570011812030382c903d7001181204019480e0b7000249a07058047805700024080303a640a167000246403038040a167000fc12040197c020570002408011c0f878057000255e07058047a0570002408035c8047c057000240807008f00a477000254003058047c0570002408032902c0a1b7
  | 7, 1, 12 => 0x2409060382c020570002408590580478057000240607008f60a057000257a04018047c057000fc12671001c020570041008030382c020570001006070f004aa05700024f44d0382c020570002409030382c020570002408032f80470057000240620038780205700024080303c08020570002408070580603007000240e011c0f07a0570002408032c804700570002406075c8047a057
  | 7, 1, 13 => 0x240607008f4b005700010064503a5c0205700024090b0181c02057000257a03038047a05700024ac200f82c02057000240807008f214057001187e090200c023e7000dc08030b8047005700010066903804aa057000244007058040b09700024080305af07c05700010060705a64aa05700024085f05804780570042012048381c16017000240803008f8b00570001006070e87002057
  | 7, 1, 14 => 0x9c1203038047a057000251607058040a81700118120401804703e70002408030382e1c0570011812040181c0247700140080303804aa0570002408030388c02057001187e090181c023d70002408af038040a16700024081f058061a05700024060705af07a057000dc0817058047805700024090c0181c0205700024ca03058047c05700024ce2003804700570009c1204018047c057
  | 7, 1, 15 => 0xfc0807008f0aa05700026280705804780570002408033e0047c05700118120303804703d7000240803038040a1570044c08030580624057001181204058047c3c7000240803038040b1170044008030382c020570002520040181c020570002408030382ce205700024080303804001670011812032681c16017000240607059ac7a0570002408202582c02057000240607058061e057
  | 7, 2, 0 => 0x24091c05804780570002408030382c022e7000fc1256018a40205700024080303808020570011812040197c160170002408034d81c020570002408030382e360570002408031c870021b70046808030382c020570002408038c82c0205700118120705804783d700118120401964160170002630030382c02057000240917058062c0570002408030382c025d70002408038a82c02057
  | 7, 2, 1 => 0x1186e040185c160170002408070e0047805700024088b058047c05700024080303af00a167000240803038042a41700024082a0382c02057004841204018bc02057000240680058047a0570002640b50181c02057000100e011c0f0aa05700280060705804aa0570047c12640181c1601700024080303c7802157000240807058063a0570002406073e0047a05700024da030382c02057
  | 7, 2, 2 => 0x24064d03a5c020570002409260382c02057002500893038047005700024ca03038040a16700024087a9181c020570002408840382c0241700024080b3e8f8780570011812671001c16017000240803058064a1b700041ac03058047c0570049012049181c0205700024ac03148047005700025ae030382c020570002408db058047805700024084203a5c024170002644200382c02057
  | 7, 2, 3 => 0x2408034382c0205700024060705806580570011812040380478167001187e040181c0255700024c8032c82c0281700024ac039582c02057000240e0b3e8f07a05700024ca03038840205700010060700954b00570002408039502c02057000dc4e040181c020570002408039482c02057004a012200382c0205700024ac290580478057000240803038064e057000251607058047a057
  | 7, 2, 4 => 0x118080303804705570002408039982c020570002408030703402057000240803038066405700024080303806620570001006390e82c021b7000fc1204018380205700024c8030382c03307000240607058065e81700194060705804aa057000fc12040192c020570002408032fa5c02057000112607058065c057000fc12040181c900570009c080303804aa05700024092d0f82c02057
  | 7, 2, 5 => 0x24088b038040a1670002408031402c02057004dc0807058066c057000240803740047c0570002408030700470057000100e1d05804780570002408030382e6a057001180807058047855700024088b039f0020570002408030382dd40570001138032c82c020570011812040181c3801700024080303920700570002409340f82c02057000100645058047c0570001006070e80470057
  | 7, 2, 6 => 0x11928044981c16017000240803008fa700570002406e8038047a05704810061f058040a0080002408073e8f00a16700024060b240f87a05700041ac03038040a167001181256018a4160170002408032902c7c05700024080e058047805700024080705bbc780570001006073e004aa05700024084b05804780570002408033481c020570000c8a07058047a0570002408070592078057
  | 7, 2, 7 => 0x11160705804aa05700024ac2a1482c0205700024080705be0780570002408030382e82057000fc1204018e4021b7000240803a001c02057000240803058067f3e700024080303cf40205700024082605804780570002406520382c7a0570002408039e01c160570002408039d82c020570002408030382de60570002408039d01c0205700024080303ce4020570002408031300470057
  | 7, 2, 8 => 0x10061d058040a1b7000240607a40047a057000fc12042507c02057000100e0b3e8f0aa057000240607058068f4670051688040181c160170002408030382e860570035806070580684057
  | 8, 0, 0 => 0x24094b0181c160102c00012640200cb20b00816000090181c16011ea9c0b00004810060705d280205800010060705804785502c0001204019a40e0b00816000090200c0e17008142d0000481006072f82c0205800000120403804703c02b80000090200c0eb900815c000004a800607058040ae000481006072c82c020580025008030382c025502c00012040181c1601a481600000048115e07058040ae00048100e0b008f878058
  | 8, 0, 1 => 0x118ae090200c0e0b00c00020046b00c0e0b008160000004810060705af00ae0004811ac030380470058000240803058047c050dc000134c0200c0e0b0081600000048100607009600ae0004958c8030382c020580014012040181c160102c001280401a4c0e0b00816000090200c0e0b00cbc0b000000257a040181c02057000dc1204018a4160102c000087a0181c16012a816000092b0100607008142d0001b81006070b82c02058
  | 8, 0, 2 => 0x240803038bc160102c000ac040181c16012a81600009019e00e0b008f40b0000495806200382c020580002408032d81c160102c00012040181c1601a38160003f048100e0b008f00b00000024ca030382c02057000240607058047a050dc00012040181c16010298e00000138240803038040ae0004811ac0705804780580011812040181c16011f400012040181c160102a7e00000230fc12040181c02e0004810060705805c8058
  | 8, 0, 3 => 0x25012042101c160102c0029a090200c0e0b008160007f048100607058040b0000011812040382c023c700024080303ae4160102c02408030382c02050606e401211f8240803038040b0000481007070382c0205800024ca030382c02050dc00226090200c16011f01600009021080e0b00814830001f82408420181c020580002408030382c030d02c0000046048100607008e1c003704810061f058040b000048122e030382c02058
  | 8, 0, 4 => 0x4012030382c023d02c00012bd0200c0e0b00816000096080c0e0b008f40b0000495806071482c020580002408420382c023c02c00012040181ea00b00816000090200e9e07058040b0001f8240803038040a818000258a040181c160102c0008c09a20100607058060003f04c800803038040b00004810840303804700580004012040182c023e02c000a04604810060700816000090200c0e0b00c040b000048100607a702c02058
  | 8, 0, 5 => 0x1187e090200c0e0b00c00012043d1080e0b00816000090200c0e011c015030000481006da058047c0580051412040181c160102c0001204018e40e1c0081600000048111607058040ae00048100607059207a0580011812046b00c0e0b00c0001204a900c0e0b008160003f048100607008142b000048100607058040b518000240803038040a1b0b4001b24604810060705806000090200c0e0b009600b0007e82408030382c02058
  | 8, 0, 6 => 0x2408030382eac0102c0006e3f04810060700816000040181c16012ad540b00004812a8030382c020580011812040182c023e02c00012040181c160166016000090200c0e0b00c940b0000200c0e0b009540a1b80011812040181cfc0b00c00012036d01c16011e8160004604811b0030382c03000048100e0b008f00a8180000012040382cfa3c02b80013200201c16011e016000090200ea607058040b00000041ac030382c02057
  | 8, 0, 7 => 0x56812040181c160102c00020093200c0e0b0081600009024b40607058040b00004812b2030382c020580011812042100c0e0b00c00012040181c1c0b00816000090200c0e0b0081601000230240607058047a0580004012040181c02050b400012040181c960b008160003f048100607008f40b0000481094030f82c020580002408030382c031602c00012040181c16017901600009ac0100607058040b000048100607058040b578
  | 8, 0, 8 => 0x120401ba00e0102b80008031c81c3a0b00816000090200c0f5f058040b0001b824080705804780580002408031301c160102c001e23f04810060700816000090200c0e011c0f40b00004812bc030382c020580002408030382c0205aec00248090200c0e0b00816000000200c8a07058040ae00048100607ae02c02058000dc12040181c023802c0001204019340e0b00816000090200c0e0b00b180b00004810075b058047c058
  | 8, 0, 9 => 0x58412040181c160102c002c0090200c0e0b00816000090181c16011e9dc0b00004810f4036d01c0205800024080705804785502c00000090181c16481e815c00000481006520382c0ae0008010060705804aa05800024080705804783d02c00210090200c0e0b008160004604810060705805030000802406200382c0205800024080303804705502c00012040181c1601a10160004604c8008030382c030000481268030382c02058
  | 8, 0, 10 => 0xfc1204018e40e0102c00012045a80c0e0b00816000090200c0e0b00815690000481006840382c020580002408034981c023802c000003f0481006011f015c0009338104007058040b0002b8240803058047c058000240807b202c023c02c00008036d01c16012a8160003f049900803038040b00004810840303a5c020580011812040181c02050b4000120303d8c16011e816000090200ec407058040b0000481006390382c021b8
  | 8, 0, 11 => 0x24080705804793602c00000090200c02381f015c0000048100607008148ee00230dc12040181c16018000240607058047c3d02c0001204018a80e0b0081600009020800e0b00814830001f82408031001c020580000012042101c160120b80012640200c0e011c016000001f8240607008f40ae001f824084a0181c020580002408930382c023c02c000ae090181c16011e81600009020800e1f058040b0000481094070f82c02058
  | 8, 0, 12 => 0x24084a0181c023802c0008c090200c0e0b00956000002811812040181c02e005b02408030382c02058000001204058047c3c02b8012809020800e0b00816000090200dd007058040b00004811ee030382c020580000012032681c160102b8001204018e40e011c01600046048100607058047b00004990080705804780580037012040181c160102c00012040181c1601b3016000460200c0e0b009540b00004810060705806ca058
  | 8, 0, 13 => 0x2408030382c023a02c00012f60200c16011f0160000004810065f058040ae0004810060705805fc05800010060705804aa05b4c00012041001c16011e016000090200c0e0bb40040b000000240e0b008f07a05700000120401964160102b80012042501c16011e016000091d8100607058040b00004d9c08030382c02058000fc12040181c5e0102c00012041c81c16011e016000090200c4007008e00b000000240607008e07a057
  | 8, 0, 14 => 0x6e040185c160102b80012040382c023c02832000090216c0e0b008f00b00004810060705806d80580002408030382c035502c000120401dac0e0b0081600057048100607008142d00004810f4200382c0205800024ac04018a4160102c0001204019e00e0b008160000902358060b008f80b00004da808030382c02058000fc12040181c520102c00012030382c023d60016000090200c0e011c0141900004810060b008f80b3e8
  | 8, 0, 15 => 0x44c12040181c160102c0001204018e416010286e000460499008030382c0300004810060b008f9ea058000fc12030382c023d02c0007e090200c0e012c0160003f0499c0803038040b000048100607148047005800024096f0181c160102c00012d60181c16011e816000000499c4007058040ae00048100607b702c0205800118120401a4c0e0b00c00012040181c023e0285a0003f04810060b008f80b000b682408030382c02058
  | 8, 1, 0 => 0x1408c090200c0e0b00c00012040181e560b0081600009338100607008e00b0001f8240803038040a418000100607058047c5502c00000090201c023c02859c00001f8100607009540ae002302408031c81c1601800024ac040187c160102c000ae040181c16012a816000090201c1601808f00b0001f824080303c7802058000fc12040181c3e0102c00012040181c160102c26000090201c520b008f00b0000011812040182c023e7
  | 8, 1, 1 => 0x11812040181c1601064000120403c7816011e016000090201c3e0b008f00b000048100607008e00a41800000080303804705502b801283f04810060700816000090200c0e1f008e00b0000481007700382c0205800024ce040382c023c02c00012040181cea0b008160000902108060b008f80b00004810f4032582c02058001181204018800e0b00c00012046080c0e0b0081600000230240607058047ae0023024084a0181c16018
  | 8, 1, 2 => 0x1fc8c090200c0e0b00c002483f0481006070081600000049580629058040ae002302408038381c160180002408031482c02050dc00012040182c023e02a0600009022bc0607058040b00004dc408030382c020580025012040181c023802c00013200200c16011f016000090201c16011e014830001f824080303804780580002408030382c025a02c00012046b00c0e010285a000000201c16011e1540ae00049080607058047a058
  | 8, 1, 3 => 0x24080303dd0160102c0007e040181c16012a816000090201c16011e0160100004c8808030382c0205800190089c0181c160102c002e6090200c0e0b00816000090200c0e0b00cb80b0000011812040181c0216700024080303804703c02c00012030382c023d02a06000099000c0e0b008f40b000230240803038a416018000fc12043d00c0e0102c00000940224c0e0b00815c0009025c80607058040b0004a02408070580478058
  | 8, 1, 4 => 0x8c040181c16012ab8001204ba80c0e0b00816000090200c0e0b00816d30002b8100607058040a0c800024080303d6c160102c0008c090200c0f1e05806000460481006070f82c03000a291812040181c160180002408420181c02050b400250090200c0e0b00816000090200c0e17008e00b00004810f4070580478058004dc12040181c160102c0007e092b010060700816000090200c3e0b008143700023024ce040181c16018
  | 8, 1, 5 => 0x2408030382c0205bcc00012040181c16013b8160000004810060e058040ae00048100607bc02c0205800010060705804ab7702c00012040182c023e1e816000092b0100607008e00b0000002408032582c02057000240607058047a05a3400000090200c0e0b24015c00460481006070580483000048100e170580478058005d812040181c160102c00000040181c3a0b00815c00090200e4607058040b0001b8240803058047c058
  | 8, 1, 6 => 0x2d87e090200c0e0102c00012040182c033f1f0160004604810060705804790000480c0e0b008f4aa05800000120401898160102b80012040181ec60b0081600009bd8100607058040b000049900607058040a8180001084030382c025502c00012560201c16011e016000090200c0e0102a042d00004810060b008f8aa0580011928090200c0e0b00c0006e090181c16011e816000090200c0f7a058040b0001f82408b50181c02058
  | 8, 1, 7 => 0x26fc040181c160102c00012640200c16011f016001082302408030382c030001f8240803038040a1b8000001204018e416010db8008c090200c0e1705806000090200efa07058040b000048100693058047c0580002408030b82c02050dc0008c09021e8060705806000090200c0e0b00a3c0b0000200c0e0b009540a818000240803be01c160102c00240040181c16012a81600009018800e0b0081503000540240607058047a058
  | 8, 1, 8 => 0x24084a0182c023e02c00012040181c02550285a000090200c0e011c01437000048ec0807058047805800024c8030382c023d02c00013800200c0e0b00816000090200c0e0b3e8f00b000048100639058047c0580011812560200c0e0b00c00012040181c023d0285a0000004810941f058040ae0004812fe030382c02058000dc12040181c02050b400012034981c16011e816000090200d1607058040b0000210806450382c02058
  | 8, 1, 9 => 0x2408030382c02059f400012031001c16011e816000092500c0e0b008f40b00004bd808030382c0205800024ac041501c160102c0006e040181c16012a816000090201c16011e014370000480c7207058047a05800024080705804783a02c00000040181c02552a015c00090200c0e0b009b00b00004810060705805800580002408033481c3e0102c00012040188016011f016000090200c0f81058040b00000024060b008f87a057
  | 8, 1, 10 => 0x24080303b10160102c00012040181c160102802000090181c16011e8141900004810060b008fa24058000240607058068e3d02c000120401a4c0e010285a00053048100607058040b00000024086a0181c020570060c12040181c160102c000203f04810060700816000090245c060b008f80b0000200c0e0b009570405800024c8040181c160140c00012040182c023e02832000d9048100607058040b0000200c0e0b008f4aa058
  | 8, 1, 11 => 0x2406071482c023d02c00012040181c1601bb816000090200c7207008142d00004908064d0382c020580004012040382c023c02c00000090200c023e02859c003f0481006da038040b0000481006073f02c0205800024c8040181c02050b400020090200c0e011c016000090200c0e0b00bd40b000048100629058047c0580002409840181c160102c00000090200c0e0102855c00093201006073e0040b00004811b0030382c02058
  | 8, 1, 12 => 0x48412040181c160102c00012040187c16011f016000002b81006070580418e00048100607058057405800024ac040181c3c0102c0000009020a80e0b00815c00090200c0e0b008170d000048100620038040a16800024c8044581c160102c00000090181c023d02859c0009021280607008142d0000499c0803058047c0580011812040181c16010dc0023e090200c0e0b0081600009026140607058040b000048c808030382c02058
  | 8, 1, 13 => 0x1094030382c025502c00000090200c0e0b3e815c00090200c0ed4058040b0000480c0f1e058047a0580002406070f82c023d02c00012040181c02050605a00004018e40e0b009540b00004810060b008f80a4180002408da0382c023c02c00000040182c023e2a815c000902108065f058040b0000499c0607058047a05800024080705804785a02c0008c3f04810060700816000090200e3c0b008f80b00032010060705804aa058
  | 8, 1, 14 => 0x25012030382c023d02c00012040182c023e8b016000090200c0e29008142d000048100607058040a1580011812040382c023c02c0001204019e40e0b008160003f048100723038040b0000481007870382c020580002408420181c160120c0008c090200c0e011c016000090181c16011e8148300000024c8030382c028170001006200382c025502c00128090200c16011f01600009021a80607058040b0000000c0e0b008f4aa057
  | 8, 1, 15 => 0x24098a0181c160102c00000091900c0e0b00815c00090200c0e0b008168d0000499c0803038040a16800024087a0182c023e02c00012030382c023c1e81600000022700607058040ae000481140030382c02058004dc12040382c023c02c000120401e240e0b00816000093d2800607058040b00004e2008030382c02058000240803058047c3c02c00012040181c160102cc2000460802408030382c030002b82408030702c02058
  | 8, 2, 0 => 0x15c12040181c1a0102c0007e090200c0e011f016000090200c0e0b4c814370001802408030382c02058000240803038040a410b400318090200c0e0b008160003f2b8240803038040b000000100607009540a16700024f4030382c023d02c00012040181c160102e2e000090200c0e1f008142d0000002408033481c020570002408030b82c023e02c0000803038a416012a816000460481006da0382c030000002408030382d32057
  | 8, 2, 1 => 0x24080303804703e02c000080303c7816012a816000092b00c0e0b008f40b0000499408030382c020580001006070f82c025502c00150090200c0e0b0081600057048100607008e00b00004810078e0382c020580025012040181c02050b4000005004810060700815c00670200c0e0b009540b000048100607058070405800024ce031001c160102c00012560200c16011f01600009c68100607058040b0000480c0e17058047a058
  | 8, 2, 2 => 0x7e090201c023c02b80012040181ec80b00816000090200c0e0b00cfc0b000048100607008f00a16800010060705804aa0520c000ae090201c16011e016000f1048100607058040b0001b82408031c82c02058
  | 9, 0, 0 => 0x4a02408030382c02058048100607058040a41800010060705804aa0570481006078f02c020580481006070f82c020580499c08030382c02058000240803038040a1670481006071482c02058048100607058040a0c80481006200382c02058000240607058047a0570481094030382c020580481006390382c02058000240803058047c0570499008030382c020580481006930382c02058
  | 9, 0, 1 => 0x11812040181c160171f82408030382c0205804811ac030382c0205800024080705804780570002408030380470057048100607058047c058000fc12040181c020572b82408030382c020582302408030382c020580481006da0382c020580802408030382c02058048100607058040a1b80495808030382c020580481006070b82c0205804810f4030382c020580481006070580478058
  | 9, 0, 2 => 0x4810060705804aa058048100607058047a0581b82408030382c02058048100607058040a81804c8008030382c020580481084030382c02058
  | 10, 0, 0 => 0x2408030382c02057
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
  | 0, 0 => 0xfc0003f0003fc0ff03c3f1e1f9871cff9c7f0199b666d5400dddbbfffffffffc00000000000000001fffc000001ffffe000007fffc00f001ffc000fc000fffc03fe01fe0000fc007e01fe07f81e0000000038e71ce3880ccdb336aa006eedc1f80007e0000000000000000000
  | 0, 1 => 0x1f800fcfffff00000000000007e0001f8001fe07f81e000000000007e003f38f0e3c38cc00000000000000000000000000000000000001f800fce3c38f0e3338dddc5ffe0ffff807ffe0007fe007f003c0000000003ffffffffff0000001e003ff81f9f8001fff807fc03fc
  | 0, 2 => 0x3fc0ff03c00000000000fc007e0000000000000000000007e003f000000000000000001fffc00000000001fffff80003ff0001f800fc000000000000000000000e38000000007fec000000db03ff800fffff0003fff00007f807fffc000001ffffffffffffffc00
  | 0, 3 => 0xff0003f001f8000000000071e1c780181c6eee0c00000000000ff03fc0f000000000003f001f807801e006070383830fc0003f0000000000000000000001f00007f8001fff801ff80ffc03ff800fffff0003fff00ff807f9e07fff81fe07f81fe07801c3c0c
  | 0, 4 => 0x1f800fcffffffffffc00000007e0001f8001fe07f81e1f8f0fcc3f07ff03fc0ff0003f0ffc780180003ffffffffffe0000000003ff0001f800fc03fc0ff03c381c1c1f8000000007e000000001ff0000000000000038f0e000000e377001e000000001f8000000007fc0000
  | 0, 5 => 0x3fc0ff03c381c1c187e0fc1ffe0000000000000000003fffff00000fffffff00007fff9e003ff800007ffe0007f803fc03f03fffc0ff03fc0ff03c3f1e1f9f8000000007e0007f8001ff00fc03f000000000ff0000000fc780001f80007e0007f81fe0787038383
  | 0, 6 => 0xfc0003f00ffffffffffff1e1f98000fffffffffff800001ffff003c00000fffff0000000ffff80007e07c007e01f807ffe07801c3ff3000000000000000000003ffffffffff0000007ffff800001ffff0003f0000fc03f00fc03f0f03878181f80007e01ffffffffff8000000
  | 0, 7 => 0x1f800fcfffffffffff8dddc5f81fffe07ffe01f807e1e070f0300007fffffc00003fffff00007fe1ffc007ffe07ffe0007f803fc03fffe003ffffffff0003fffffe0187ff00000001fff80000000ff003fffffffffc0ff03fc0f0fc787e7fffc0ffe063878e1e3998e44474
  | 0, 8 => 0xfffe07ff030000000000000000000000000007ffffffffffffffffc0000000003f0003fff00000000000038e00000000199b00000036c0001f800fcffc3ff0ff3f8dddc5fffffffffffe0007ffe01ff00ff3c007ff0000000000000000000000003f001f9fffffffffffffffff
  | 0, 9 => 0xfffffffff003c7fffffc0023ff8000ffe07e71e1c7fff99c6eeffffff8000003f000000000ff800000000000001ffffffffff80003ff000000000003c00ff0303f1c1f9ffe0ffff807ffe07fffe1fff0ffc0000000003ffffffc0f0e3777061c73fffffe0666dfffff80377ff
  | 0, 10 => 0xffffffffffffffffffffc0000007fff001f807ffffff81e1fffffcffffffffffc0000000000ffffffe0003f001f8000000000071bbb8bf03fffc0fffffffffffffffffff871ce39c7101ffb7fedf400dddb80007e003f38f0e3c38ccffffffe0003f001f9fffffffffffffffff
  | 0, 11 => 0xfc0003f0000000ff0003f001f807fce39c710199b666d5400dddbbc007ff03f0000000000000000001c73fff1c40666dfffd500377fe0ffe003fff03fffff03fff1fff987e0001f8001fe00001e000f000c3f0000fc000ff0000000fc78001fffc0ffe0600000000000e44474
  | 0, 12 => 0xffffffc000ffffffffc03fffffe781fffe07ffe01f807e1e070f033fff800fc03ffffc00000ffff801ffffffffffffffe000007fffc00fffe000000000000000000000007800ffe07ffe0007ffe1fff00ff03ff800fffc0fffffffff007ffffe07fff81fff807e01f878000000
  | 0, 13 => 0xfffe003f0000000000000000000000000007e71e1c000199c6ee00fc000000003ffffc00000fff70001ffffffffe07ffffffff803ffff0001ffc00000000fffc000001fe0000fc007e7fe1c7fff99c6eee2c0007e003f38f0e3ff8ccff777f61f80007e0007f81fe0787e3c000
  | 0, 14 => 0x3f0000000ff03c00001f9ffff001f807ffff8001e1ffff00ffffffffffc0ff0000000fc78001e003ff8001f8001e1c007fc03880001f800fcffffffffffffdddfd8000fc007e0000000000000000003fff1cfffc0ccdb336aa006eedc1ffffffffe07ffe01fff803fc0f
  | 0, 15 => 0xfc0003f00fffffffffffffffff800000000001fe07f81e1f8f0fcc3fff1cfffc0ffff336ff007fede0003f001f9c78700000071bb800fffe07ff031c3c7001ccc0222027800ffe07e7fe1c7fff99ffeeffc0007e0000380003ff800ff007f01f83fffffe07f81ffffffe3c3ff
  | 1, 0 => 0x3fc0ff03c3f1c1f9ffff0000007ffe0000001fff0003fff81ffc0c00000000000000001fffffffffff8000000007fc0000fffe003f001c3c70f00c07222380000ffe07f800007ffffe0000ffffff8000000000000000000000000000007e0000001fe0787e003f3
  | 1, 1 => 0x3fff0003fc01fe01ffff03ff81801e007806038101c03f0000fc0000003fc0000000001fffffffffff87fe01f9f81c7c0cf001ffc000fc000000003fe00000000fc007e71e1c787199feeee2fc718e31c77f002400905ff91123e07fff81fff807e0000001c3c00
  | 1, 2 => 0x1f800fce0000f0e0038c01c47fff0000007ffff800001ffff0003fe00000000ccd800000006e801e003ff8001ffffffffffffc03fc0000000000fc000fffc0000000007fce39ff10199b666d5400dddb83fff1ce3880ffff336aa007fedc0003f001f9fffffe1c667ffff8b
  | 1, 3 => 0xf001ffc0fc0000000000000000007ff001f8001fff8001e000ff00c0007e003f38f0e3fffffe3777fe0000000001ffffe0000000000000001f800fce3ff8ffe3f3fdfdfd87fce39ff101ffb7fedf400dddb83fe71cff880ccdb336aa006eeddfffc007e01ffffe000007fffc00
  | 1, 4 => 0xfffffc00000007ff001f8181fe3ff81e7f8f1fcc0007ff03ff8f0e3c3fcfe37771e0003f001f9ff871fffe67ffbbff0e39c738e203fffccdbfc01ffb7f81fffe07ffe01f807e1e070f033fffffffffc0000000000ffff801e000000001ff870000007ffb800
  | 1, 5 => 0xf001ffc000fc000fffc03fe01fe78000000007e0007ffe01ff00fc03ff800fffc0fffc000ff007f80600038e000000001ffb00000036c0e380000000333600000001ba0078e31c638efe6649992abff222440007fffffc00003fffff00007fe0003ffffffffffffffff80003ff
  | 1, 6 => 0xfc1ffffff00000fffffc0001fffffffc007e7ffffffffffffffe2c0000000003ffffc00000e377001e003ff8000000000000000000000e39fff8ff03336ccfebc01bbb77fe00000007fffc000001fffe0003ffffffffc0fffffffff007ffffe07c000001ffffe000007fffc00
  | 1, 7 => 0xfc0003f0003fc0ff0003f1e1f80000fc007e0000000000000000000007e003f3fffffc38cce3777161c738e71c40666d99b55003776e0001ffffff00000fffffc0001fffffffffffffffff807ffe07ff03c0007e003f38f0e3c38cce3777161c738e71c40666d99b55003776e
  | 1, 8 => 0xe39c738e203336fffffc01bbff800000000000000000001ffffffffff8000003ffffffc000fffffe1fffffffffe07f81fe0780000000fffe000000fffff000003fe00000000fc007e71ffff871ffc6ffe2fc007fffffff0003fffffff807fe0003ff800000001fff8000003fc
  | 1, 9 => 0xfffe07ff031c3c70000007222000000fc007e7e0007ffe0000000000007e003f3ffffffffffe3777160003ff81fe0000001f87800000c0e39c73fff03336ccdbfc01bbb7f81fffe07ffe000007e0007000300007fffffc00003fff0000007f9fffc0ffe07ffffffffff8000000
  | 1, 10 => 0xf03e000000fc03f000003fe1e0000000000007ffff80000000000003ff800fffc0fffc000ff007f807fffffffffe00001fe0007e003f00fc0003f0003fc0ff03c3f001f87fff03ff818e000078e0039001d3fff81ffc0c00f1c000331c888e9fffc0ffe06000001e3998e44474
  | 1, 11 => 0xfffe000000fffff0003fffffe01871fe39c7f8199fe66d5e00dfdb83f0000fc000fffffc0fffc7ffe61ffc007ffffffffffffffffffff0ffe003f0003fffff03c3f1fff987e0fc1ffe71ffc7ff1f9fefefeffff8000003ffffffffffffffffe0000000001ffffe000007fffc00
  | 1, 12 => 0xf03fffc0fffffff00fffc0ffe07f81fffe07ffe01f807e1ffffffffc018e30077f3324cc955ff91123e07fff81fe000000000001c3c0cf001ffc000fc000fffffffe01fe7800fc00007e0007ff001ff00fe03f000000000ff03fc0c0fc787e61c738e71c407fff99b7f803776e
  | 1, 13 => 0xffe00000003fff00000001fe007800ffe07e7e01c007e18070e033fff81ffc0fffffffffffffffffffffffffffe00000000007fc03fc0001f800fc00000000000000000071cffffff8199b666d5400dddbbc0ffff03fff00fffffff0387ffe0003f001f9c7ff1ffc7e71bbb8b
  | 1, 14 => 0xffffffc000fc000fffc03fe01fe7fffffe07ffffff807e1fffff033c0f8000003f00fc000000387801fffc007e07ffffe00019ffffc000e39c73fe203336ffdbe801bbfff81ffffffffe01ffffffe070ffffffffffffffffffffffffe377717fffffffffe00000000007e3c3f3
  | 1, 15 => 0xfffe07ff0300000000003ffffff8000001fff800000001fe000000ffff8000003ffffffffff00000001c738e71c40666dfffff803776e0fc0003f0003fc0fffffff1e1f98000fc007e71ffff871ffc6eee2c00071c0000000033360000006d81ff38e7fc407fed99b7d003f76f
  | 2, 0 => 0xfc000fffc03fe01fe7800ffe0007e0007fffffff00ffc0007e003f000003c38cc00007160000000001ffffffffff803fc03f001ffc000fc000ff0003fe01f80000fc007e7fe1ff87f9fc7efe3ffffffffffc0fffc000ff007f8061ffc007ffe00000000000000000
  | 2, 1 => 0x1ffc0fc00000ffff300001ff871cffffff8199b666d5400ddffc00f80003fc000fc0000f00078000003f001f9ff871fffe67fbbbfb0001f800fcfffff0000038ddc000000fc007e01e1c00019800ee00fffffff000000000000000000001e003ff8001fffffffffffffffff
  | 2, 2 => 0xf03fffc0fffc03ffffc3ffe1ffe7800ffe0007e000007e0007000303f0000fc000ff03fc0f0ffffffffffc000001ffffe0007fffffc00f03fffc0ffffffffffffc0e1e0600000000007e01f807e1e00000000007e003f0000000000000000000000000001ffffffffff8000000
  | 2, 3 => 0x1ffffffffffffffffffffffffffffffffff1e1c787199c6eee2c3ff800fffc0fffc00000007f8001f80007e0007ffffe07ffe3c3f30fffc73fe3033f7ccdaec01bbb700000000007fffffffffe070f0303f0000fc000ff03c00c0fc78707fffc000001ff870000007ffb800
  | 2, 4 => 0xfffe07ff031c3c70f1ccc0000007800ffe0007e0007ffe01ff000000000000003f00fc03f0f0387819e003ff81f9fffffffffffffbbff0001f80000fc000fffc038c01c47fffffe0007ffff800001ffff0003f07e0fff3ffffffffffff7f7f7fffff001f9fffffe1c667ffff8b
  | 2, 5 => 0xfffffc0001ff87ff001fff8000000000000ff00fff07fffc03f0003fff00ff807f80003fffffe07ffffffff803ffff000000000000000000003f0000007e0001f8001fe000000000000003f0000fc000ff03ffffffc787ffffffff8001ffffffffffffffffc
  | 2, 6 => 0xffe003fffffffffffffc01fe01800000000001fff8001fe00000003fe7fcfff80ccdb336aa006eeddff80007e01fff81fe0787ffc3f30fc0003f0000000000003f000007fff03ff818e003800e0639111d3fff81ffc0c70f1c3c7331c888e9fffc007e0000000000000000000
  | 2, 7 => 0xfffffffffffc03f00fc3c0e1e06781fffe07f8000000000000000000007e003f000003fc000fc007e01c7000000007fec0000000374000fc0003f0003c00ff0303f1c1f98000fc007e71ffc7ff1f9feeefec0007e003f38f0e3c38cce3777160003f001f9c007001c060183808
  | 2, 8 => 0xffffffffff00000fffffc0001ff8000ffffff8000000000000000000000000003ffffffffffffffffe0000000001ffffffffff80000000e39c7ffe303336cfdeec01bbbf0000ffffff800000000000000ffc3fff1cfffc0ccdb336aa007fede0003f001f9f8001fff807180388
  | 2, 9 => 0xfc0000000e3ff8000003fdfc0007e000000001fe0780181f8f0e0fc000000003ffffffffffff80001ffffff81f9ffffffffe67ffffffffc1fffffcffff8fffff3fffdffffff00000071e1c000001c6ee00000001ffc0c000003c73300000e80003f001f9c7871ffffff1bbb8b
  | 2, 10 => 0xfffff800fc0000000000000000007e0001f8001e00780181c0e0e0ffff80000000000000000ffff8001f80007e01fff81ffff87e3c3f3f001ffc000fc000fffc000000007800fc007e7fe1c787199ffeee2fc00000000000000000000000001fffff001f9c7871e1c6671bbb8b
  | 2, 11 => 0xfc000000003fc0ff0003f1e1f87ffffffffffffff8000000000000000000000000000000000000001fffc00000007f80000007e3c000f03fffc0ffffc3ff0ff3f8fdfc7ffe0ffff807fffffffffffff0fffc000000003ffffc00000ff80001fffc000001ffffffff807fffc00
  | 2, 12 => 0xfffe000000fffffff03c3fffe00781f03e0018e003800e060101010000000000070f1c3c7331c888e81ffff07fffc7fffe1c7ff1bff8b0001ffffffe3c38ffffff8dddfffffffffffffe0007ffe000000003fffffffffffffffffffffc787e7ffffffffffffffffffffffc03fc
  | 2, 13 => 0xfffe000000fffff00000000000007e000000001fe07f81e1f8f0003c007ff0003ffffffffff00000001ffc007e060078e0001980044000fc1f800fce3ff8f0e333fdfdc5fffffc1ffe7fffffff1f9fffffeffffffffffc00000000000000001e003ff8001c0001e1c007180388
  | 2, 14 => 0xfc0003f0000000000003f1e1f987e00000007fffffffffff8f0003ffffffffffff0e3fffccfff77ffe003ff81f9c7871e1c6671bbb8b0000000000ffffffffffff001f87fe00000007ffe0000001fff0003fffffffffffffffc38ccfffff17ffffffffffc7ff1ffc7e7fbfbfb
  | 2, 15 => 0xf001ffc000fffc0ffffc3fe01fe7800ffe0007fffffffe01ff00ff3ff07fffc000ff03fc0f0fc787e60000000001f8001fff807e003f0ffffffff00fffffffffc3ffffff800000000001fe07f81e1f800fc3ff07fffc00000000000000000001f83f07ff9c7871e1c6671bbb8b
  | 3, 0 => 0xf000000000fc000fffc03fe000007e0fc1ffe0000000000000000003f00000003ffffc00000fc78001fffffffffffff81ffff87ffc3ffffffffffffffffffffffffffe007800ffe00000000000001ff00ff3c007ff000000003fc000fc007e1ffffffffffffffffe0787fffff3
  | 3, 1 => 0x7800fc00007e000787001ff00e23ffffffffffffffffff00ffffff9fffc007e01ffffffffffffffff30fc0000000000000000000000007fe0ffe0007ffe07ffe01fff0ff3fff800fc000ff03fc0f0fc787e61f80007e01ffffffe0787e3c3f3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4fc0497f244bfc0ff03c3f1e1f9dfbfffdeffdbddff77fff4ffffbffffffffffe4aab6aadff92555a7fffd240091ffffeaa9007fffd2cf491ffd200fd552fffc03feabfe15a5fc16fe65ff47fd1f994aaa0c78e71ce3889ccdb336aa25eeedd9fcadbff6f2555b556ffc8282d3
  | 0, 1 => 0xab6ff809fcffffff5eb33295541a7e024bf9225fe07f81e1b0a0b4c892fe027f38f0e3c38ccc255507124a4949272555b556ff8000000224bf809fce3c38f0e3338dddc5dda8db56925b549007fe007a503e249492924fffffffffff4800001fffffffffffffffffffffffffff
  | 0, 2 => 0x9000024004bfc0ff03c12000001125fc04fe4141450519904aaa0eadbff2b7fe4aab6aadff8255507fffd2400912555a00000492a800efeffdffff92aadaab7fe495569aa48e7a90036aa97fec01fb55ff2092c9225b3f554bfff004855007ffff6d49b7ffffffffffffffd2c
  | 0, 3 => 0x448049520049540ff0003f0a1f811256c04b671e1c782181c6eee2e249492924f6ffb7fedff48000004497f013f987851e1466713ab834fc0497f2402a80aa03c2414169a25724a96da4ab6ff801ff85afc02db800b7fdbfffd552ff6dffa5e723524489097f81fe07825c3c0c
  | 0, 4 => 0xab6ffcadfffffffffffff295541e7f2b6ffdbedff6ffdbfff8f0fcd3f0492024d2ff0156d0ffc78241124892b649ffffeaa90024002d3ab6ffcadffdbfedffb7ffa9d5c1fa486da9007eaa97fa401ff55ff0892b6025b38f0e3c10c0e377717e921240001faaa4aa9007fd552c
  | 0, 5 => 0xb40482d244bfc0ff03c3a1c1c1f7f7feffffc9556d55bff24aab4c2dbdb749200aab6aad0000555a1e923ffa401200015568049002d0b03fb680dbd956d55b43db8b4907a486da9007eaa97fa401ff55ff13f000000012ff0154000fc782409f8092fe4897f81fe0787c383d3
  | 0, 6 => 0xcfe56dffb7ffffffffffff1e1f98000b6ffdbb6aa97ffffedb55fffd24248b6dff5549552ffffaaa5f607db6fed96807f5497801c3edf892524a49392aadaab7fc96aa967fffdb526dfffffffffffffff4b13f0125fc909aa4aa92f091d2dbf9fcadbff6fffffffffffec282d3
  | 0, 7 => 0xab6ffcadfffffffffffffadddc5d81fdb406dda01f807e1e070f0300005b7fedc00002aadff00005a616dc005bfe0555a0007f802a803fffe922dfffffff554bfffffe9785b70000240155680000000aa003ffffffffff6ffb7fedfffe7d7e7bb680fec063878e1e3998e44474
  | 0, 8 => 0xddb407f603102850a14cc400028000000000036aa92aa400db554b2249492924fffffffffff48000012823cf20016a225ddf8012d576ca26ffc89fff7c3ff0ff3f8dddc5ffffffffffffffffffffffffffffd247ff480240002aad0092005a156dff95bfffffffffffff7fffaf
  | 0, 9 => 0x9256dffb700285aab7fc0001699125feedfe71e1c7d7b99c6eef6ffffa480123ffffd55200ffffa59124a494927ffffffffffa40000046c0495b244bd40ff0303f1e1f9ffe8ffff927ffe97fffe1fff5ffeadbb60b5b3ffffffd2f0eb777163c73dfffee4e66dddfff92f77ff
  | 0, 10 => 0xfffffffffffffffffffff695569ffff6dbfb67ffffffa5e1ffffffddb6b6d6db00000000000b7ffffe4495b012d8000000000051bbb8bb03fb680dbfd57f55fc3dbebe960f9ce39e7137ffb7fedf4dbdddb8892fe027f38f0e3c38cce7fff5e4497f013f9dfaf5ebd6677fffaf
  | 0, 11 => 0x4fc0497f244bfc0ff03c3f1e1f9affce39c7113ddb666d556bfddbbfffffffffe4aab6aadff92555a63c73dff5c44e66dddfd512f77fe4fee497fff4bfedff03fff1f5f985a0001692015400001e000a000d3f0125fc912ff03fc0f0fc787e6a92006a40000000000000a44474
  | 0, 12 => 0xffffffd248ffffffffc03fffffe5c9fdb526ddb55fd57ffe070f033fffb6dfdb3ffffffd2f0ffffffffffffffffffffffffffffffffffffffb6a4db92aadaab7fe4954007a48ffe949feaa97ffe1fff55ff02db800b7fc0aab4000ff0055007607f6d01b76807e01f878102800
  | 0, 13 => 0xffffffffff92aadaab7fe49556991254804fe71e1c282199c6ee42ffffa480123ffffd55200ffffa5816dedbfffe0555b556ff802aad31411efd20025112eefc0096abfe5125fe44fe7febd7fff99d6eee2d9b2fe56ff3af5e3ff8ccff7f7f69f8092fe4897f81fe0787e3c3f3
  | 0, 14 => 0x497f2400000aa03c0000169ffff4916b67ffffaaa5e1ffff4bfffffffffff6ffb7fedfffe7d7e7e923ffa401faaa5fff807fd57fcefeffdffffffffffffffffdfdfd95a5fc16fe415545551f904aaa0c7dff1cf7fc9eeff336ff25ffede16de495bfe0555a016ff802a803
  | 0, 15 => 0x4fc0497f246ffd2ff4bc3f7ebff800000000024aa02a8000d8504807dff1cf7fc9eeff336ff25ffede4497f013f9c7871e1c6671bbb8b993406a40314287001ccc0202027b6dffedfe7febd7fff99ffffffd9207e54803a5543ff800ff2a7f09f82dbff6e97f81ff6fffe3c3f3
  | 1, 0 => 0x4fc0497f244bfc0ff03c3f1e1f9ffff4900247ffffaaa401ffff4b152400d4800000000000010000a1fffffffffffffffffffffffffffddb40376001c3c70f08c072223a000092404980000005a1e0000003fffa4801224aab4000009255000890092fe4892a81fe0787e143f3
  | 1, 1 => 0x6eda03fb018c1e2878a6638101c13f0125fc912ff03fc0f0d8505a7727f6d49b76857e01f9f81c3c0cf491ffd200fd552fffc03feabfe3365fc04fe75ebc7af199fefeeaf8318e30c7640024009059211123607f6d01b76807e01f8781c3c0c
  | 1, 2 => 0x224bf809fce3c38f0e3338dddc5ffff6da9247ffffffa401ffffff17fe20801009eed911200b5fea59fb6bffed27ffffffffffffd57fc8001248000fd552fffc012000006ffef7fffbdbddff77fff6bfdffc7dff1ce3a89eeff336aa25ffedc4497f013f9dfaf5ebd6677fffaf
  | 1, 3 => 0xf6dbffdbfc92828aab73249556985b70016b6015568001e000aa00c892fe027f38f0e3c38cce377717124a494927ffffffffffa400000224bf809fcebd78f5e333bdfdd5affce7bff337ffb7fedf5fbfdffd7fe73dff989eedbbb6fab5feffffffffffffffffffffffffffffff
  | 1, 4 => 0x124a49300000aab7fc00000027f224bf93a5fe2ff81e7f8f0fcc892ff227ff8f0e3c3dcfe3777164497f013f9dfaf5ebd6677fffaf1e39c738e227336ccdaa897bbb7180d49002412009002400070f031db6b6d6db00000000000b7fffffedb5240091ffaf4aa9007fffd2c
  | 1, 5 => 0xfdb5fff693ffffffffffffeabfe7a48ffe9007eaa97ffe01ff55ff009280025b00000000000005500628238e2000daaa5ffb0036d576c9f3c820040b7bbf44480097ba9630610c218624220088001b4222440001256c90000000000000005a7124adbff6fffffffffffa4002d3
  | 1, 6 => 0x4fc16dffb702a80aab7fe414169ffffff56fffffffffffffffffebeadba400123ffffd55200eb77211fb6bffed272555b556ffc9002d01e39e7b8f327336ccfebc97bbb77fed4900247fffd2aa401ffff4b07dffbffffc9eeffbbfff25fffff607d240091faafeaa90037d7d2c
  | 1, 7 => 0x4fc0497f244bfc0ff03c3f1e1f9d5b7fc04fe49556d0519904aaa0eadbfe027f3fffffd7acceb777173e7bcf79e76f77fddfff92f776e89256dffb792aadaab7fc000169ddbfdb56ffdb55f807ffe07af03eadbff2b7ffcfaf7ebdffe377716bd739ef5c44e66dddb555af77fe
  | 1, 8 => 0x1e39c738e227336ccdaa897bbb70000000000000000000004b554b3fffb6d4923ffffffd200ffffff9ffffffffffb7fdbff6ffed2aad3fffe920048fffff554803fffe961125fc04fe71e1c787199c6eee2fd247fffedff554bfffffffaaffe0002dba400000015568000002d0
  | 1, 9 => 0xddb407f6031c3c70f1ccc72223a5125fe44fe7febd7fff9994aaa0c892fe027f3bf5ebd7acceb777160002490126000000168780000001e39c73df727336ccdbfc97bbb7d81fdb406dda01f807e1e070f0300005b7fedc00002aadff00005a7bb6a4fed27ffffffffffac00050
  | 1, 10 => 0xf4be920048fd57f554803febe9644920000007ffffaaa40090000022dbc92b7fe4aab6aadff0055007ffffffffffb7fdbff6ffff3ebf34fc0497f244bfc0ff03c3f1e1f9eeda03fb018e1e3878e6639111d176d00dd80c00a140003314888e8a9200fec0600000142998a44474
  | 1, 11 => 0xfffe920048fffff554803fffe960f1fe39c7d9399fe66d5e4bdfdb93f0125fc912ff03fc0f0fc787e616dc005bfedfffeaa97fb6ffd2f4fee497f6c4bfedff03c3f1f5f9b7e5fcbffe75ffc7ff1f9fefefeffffa480123ffffd55200ffffa580000000000daaa4aa90036d552c
  | 1, 12 => 0xb03fb680dbb403f00fc3c0e1e06581fdb406dda01f807e1e4f5f4b28018c2006761124449054a010006035240090000000000001c3c0cf491fff693fd552fffffffeabfe7a48fda9007eaa97ff401ff55ff13f01256c912ff03fc0c0fc787e63e7b8e79e64f77f99b7f92f776e
  | 1, 13 => 0x1f7e82004827bbf44480097fe96580ddb406c5a01d007e18070f03152400d4801b5549552007daaaf8edb5b6b6d800000000005bfffffa24bfc89fc92828aab7320955418f1cf7fffb9399b777ffe4bddffec0feda036ed00fc03f0f03878185697f05bf9d7ff1ffc7e75bbb8b
  | 1, 14 => 0xffffffd248ffffffffc03fffffe7fffdb406dfffffaafe1fffff4b2c0fa480122d00fc012000387819fffd244897ffffeaa919ffffd2c1e39cf7fe627336eedbe897bbffd81fffffffda01fd57ffe070fb7ffffffffffffffffffffffb777b6edb5b6b6d800000000005b3ebf3
  | 1, 15 => 0x549003520000000000000d6aabe00000016db800000001fe000000ffffeda936fffffffffffda550003c73cf79e64e66dddfff92f776e4fc16dffb74bfc0ffb7fff1e1f995b7fc16fff1f5ef871ffc6eee2d52473d48009444bbb600b5aaff83ef38e7bcc4f76d99b7d12ff76f
  | 2, 0 => 0x6d552554801b6aa967a48ffe9007eaa97ffe01ff55ff0892fe027f20a0a2828cc8255507124a494927ffffffffffa400000f491ffd200fd552fffc03feabfe1125fc04fe73e1d787599c7efe3ffffffffffe4aab6aadff92555a616dc005bfe0555a0007f802a803
  | 2, 1 => 0x16ddbb400000aab7300001698f1ce7bdf31399b666d544bddffc00b800036c000b40000f0005001cd97fbb7f9ffaf5fffe67fbfbfbab6ffcadfffffffffffffadddc59125fc04fe4141450519904aaa0fffffff49224aab6aad0092555a1e923ffa401faaa5fff807fd57fc
  | 2, 2 => 0xf4bfffd2dbfd57ffffc3ffebffe5808db40005a009007e0007050313f0125fc912ff03fc0f0fdfaffffffd2449b7ffffeaa97fffffd2cb93fb6a4dbffffffffffd2e1e064012924049da01f807e1e00000019b2fe56ff20a0a2aa8cc92555a79b4adbed27ffffffffffec002d0
  | 2, 3 => 0x16dffb76d552fffffdb6abfffffffffffff9f5efd7bffe6eef6c2db800b7fc0aab4000ff00550069fc892ff6e97fdbfe07ffe3c3f31f3dc73ce3273b7ccdaec97bbb74492925249ffffffffffe93050313f0125fc912ff03fc0f0fc787e7fffd240091ffffeaa9007fffd2c
  | 2, 4 => 0xddb407f6031c3c70f1ccc6000287a48ffe9007eaa97ffe01ff55ff0000000000090048012000182819fffffffffffffffffffffffffffa001fc8000fd552fffc03ac89c47fffffe9247fffffffe01ffffff3bfbff7ffffffffffffffff7f7f7fffff413f9fffffebd667ffffaf
  | 2, 5 => 0x1250004b60000000000000aa00fff47fffc93fff4bffff0fffaffe0002dbff6e00001556ff80002d3448000000049540550003f0a09027e024bf9225fe07f81e1b0a0b4d3f0125fc912ff03fc0f0fc787e7ffffffedb7ffffffffffffffffc
  | 2, 6 => 0x8b6f24adffffffffffffd2154018492001249815568001fe0000001ffeffdfffa9eefbbbefeb7fffffffa1b6fe49fffa5fe9787ffd7ff4fc0497f244bfc0ff03c3f1e1f9ea5a03e9018a003800e0629111d152400d480030508142001c888e9fffdb6fed92555b54078492aad3
  | 2, 7 => 0xffffffffffb6abfaafffe4f5f6fd81fdb406dc8016805a1e040a0019b2fe56ff32f5a3fe8ccfe7d7e63e71040080dffecaa90036f752c4fc0497f244bfc0ff03c3f1e1f9b7e5fcbffe75ffc7ff1f9fefefed9b2fe56ff38f0e3eb8ccf3777b64497f013f94507141c6641aba8b
  | 2, 8 => 0xffffffffff92aadaab7fe4955698000b6ffdb80000555bfe0000b4e249492924fffffffffff6daaa580000000000daaa4aa90024000001e39c7fee327336cedeec97bbbf000024ad92000000000000000b4c79ef1ce7b89ccdb336aa25ffedf56dff95bfffffffffffff5bbb8b
  | 2, 9 => 0x6fca900048ebff8554003fdfc9427e024049225fe07a8181f8f0e8ff6d6da924fffffffffffffaaa59ffffffb7f9ffffffffe67ffffffffdbfffffcffffafffff3ffffffffff49002479f5ea82001e6ee420000017d80c000002853300000a04497f95bffc7871f5efff1bbb8b
  | 2, 10 => 0xfffffa09fc92aada0a332495541a7e024bf9221f407d01e1e0e0f4ddb6a4801200000000000b7ffa599f82dbfe49fffa5ffff87e3c3f3f491ffd200fd552fffc036801687b6dfd04fe7febd7af599ffffebfd24248000240000000009200001fffff413f9e7d7be1c6679bbb8b
  | 2, 11 => 0x4fc04952004bfc0ff0003f1e1f87ffffffffffffffffffffb4aab4d120125480000002a800090005a1fffd240091b7fdaaa0007f3e920b27ffe89fff7c3ff0ff3f8fdfc7fffaffffdbffffffffffffff5ffff6d2480003ffffd55200ffaaa59ffff6d0091ffffffff807fffd2c
  | 2, 12 => 0xfffe922448fffffff4bc3fffe96481a0340018a003800e060101010000000000030508142000c8884856dff05bffc7d7be1c7ff1bbb8b224bfdffffe3c38faf7ff8dddedfffffffffffffffffffffb4aab4ffffffffffffffffffffffe7d7e7fffffffffffffffffffffffffff
  | 2, 13 => 0xfffe920048fffff55480369540027e000120025fe07f81e1f8f0483f6d7ffda4fffffffffffda005a012480048060050a0001980000006fcbf809fcebff8f5e333fdfdd5fffffdbffe7fffffff5f9ffffffddb6b6d6db0000000000092555a7e923ffa401e2821f5e8079913d8
  | 2, 14 => 0x46c0495b2400000000002d1e1f9e7f2925249ffffffffffff8f0483fffffffffffffffffffffffffffedb7ffb7f9e7871f5ee679bbbdbcda56df693ffffffffffff0a1f87fe84900007ffe92aa401fff54b3ffffffffffffffffffffffffffffffffffffff7ffbffeffffbfbfb
  | 2, 15 => 0xfd91fff600fffd2ffffc3feabfe7edaffe9007fffffffe01ff55ff3ff47fffc936ff03fedf0fe787e78902dba401faaa5fff807e143f0ffffffff6cfffffffffc3ffffffa6c024bb0025fe07f81e1f850fc3ff47fffc924aa02aadf092505a6df97f2fff9c7d71f5c7e79bbbdb
  | 3, 0 => 0xf491b68000fd552fffc03feaa9637e5fcbffe415545551f924aab4f3f90000003ffffd55200fc78241ffffffffffffffffffffffffffffffffffffffffffffffffffffffba486da900000000000016f55ff3d247ff480365503fed00fe287e1fffffffffffffffffffffffffff
  | 3, 1 => 0x7a48fd00007eaa97af401ff55eb3ffffffffffffffffffffffffffffffffffffffffffffffffffffff4fc000000002a800000024140007fe8ffe9007ffe97ffe01fff5ff3fffb6dfdb36ffb7fc0f0fe7d7e79fc892fe49ffffffe9787e3c3f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 399 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 399 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 399 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 399 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 5
  | 7 => 581
  | 8 => 503
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb8282cac8ac8214c7131eff76d4fea630fe0dff4
  | 7, 0 => 0x178e88c9177f261c17496375173e0bcc16ebb48e16aed34e166030cc165ad6cc163044fe1557faf4153fddbe13db80c4137d159a1362b7d0130fd46b12b0971f12373fbc12344f221218da5a121894311217d218120d0f3e110d860010e7060f105fae6e0ffd77280ff491300e657e930cdaac260c51f0e90c495abd0c33e2950b5267ab0af91c830ae507220ac65b250a91bd830a5779500a448bfe0a27a3d708ff05a508f199e80854b33407a8ba9d0703f3cf06d3b6a906931115065e0f1504f27c6e04bc78390469870f039d8bc8034829b802f1115b0285c8da01c8edaf019d61e401701e9d016d24be01520e140126197400fe0bba00ddacaa00babb9b
  | 7, 1 => 0x34fe19b334f5a8ff33fed9d13278888632607e9c3245056c31fa49f931b1172130e893b330cc821c30be633530166e86300b87312fbed9f72f96fda92f3b37e52eecde952e2d98992df55b692d9ef2452d3c4e342cbc75032c89e7172c76e7bc2c46766c2b92157d2b87e9732a06d64b29d8b8d128fb3b4428a985ec2891e9e228727a442829122c278b7ca5268b58172636069325b09a1424fb6460241e76af22ee679722776461225358f321f97daf21bf377820e5525020b904b8205b4efb20525893200418631f83d1e61e7de7211e6a217b1e42d59d1db1811b1d18c2e81cbc460c1caf01861c71e4881c1b4f211b6db82a1aa030a619a3723618277459
  | 7, 2 => 0x51aa5b7b512a4ed850f659634fbbe0534f6d14b64f3155844f29e0d14f0922304ee0a3f94d9eef3e4d9065bf4d5727714cdeec904cafc42b4bf7bf074bf172314bef3d264af7ca634a80849f4a476bf9498de1cf48fb6fdc487a726245d8022045d30e8d45d1dfad45553f88453b51c8449cab7f446036eb4434ab2044046dfa43e9dcbf43dcc8b443c02be1425cbab841dca50e41d1236f41ba6c904128b858406c7ca23fea01423f0ca2f23ea0d5ee3e9706b43e5784fc3d53b7463cc63f523c7613233c1464d73b8dcaae3a98b8af3a1361173926d0fb390a1faa38a112df389862be37ed4d173765cffc36e9b4de367e9fd23674f55435d2ac59352a8716
  | 7, 3 => 0x70abd6ca705baf727047e4447014f6926ed9ebf36ed685a06e295eb96cd6c8606b2975c86ac05b686a77f3216a7398016963f18b691b674b6903158268631a7e675cdf6966c92d04664a0c81654de65163e0daa363d7187c62ccf2c462369c91610e0eaf6105ed1760c2b5c8603d677f6039df885eec8e9d5e7a48b85e2af37d5e0501665dfd2e695cc5affb5c5e381e5bd7019d5bce6d9b5bc1c96e5bbb63e35bbae5095ae63bb05a9eb6445a82492a5a3f1ea55a25d2055913de89586b5a9a57105f8757070c4f56a319c9568b717456706fb2562a450e5600458e55fa010c54ff0d6654c4408554afdd6d5476faa353ba1c82528bda6c5282debb52569880
  | 7, 4 => 0x8d4c72af8d31ab898ac96ee18aa2b39f8a6c67b389fa684089a8159289a68d6f8985c13e896d434e894eb3d1882df267880948ff87741d358645f255861c2e0f85caad4c85c8c0fd8597b3f0846045eb842f35f48418d0d18400712083bdb7d783b3d10983a1def0832734518303c5de81d34bb58159c9f07fa386e27f16c98d7f0d5c5f7eeebb767d7f39fa7d6c15fc7bad60697b4e4f277b4e07a07b3c6fc47b0f8c157a9af9cf7a6cb7da796f777579166a9a785591a8784cd028779c153b768628ac7635c7567603029975f169c5759330d274dd188574d11cd37415c86473e0f25573dba2437375947c72395a8871bb6861717cb6c070fde92470f952da
  | 7, 5 => 0xac124d99abfe9dd5abc4f88baafa63baaa66fef0a8b2df49a7d3d57ba6d67604a626a7f1a4dddfcfa4d3afe8a4cde5cda46ae2b5a3120dc9a2d4b0bba2d128c4a1d88848a1bba7cca0a7deef9f774de49f5dbb509ef5815a9ee8402f9e522e459dede79d9d693aad9d66ebda9d39b84f9d1ccf2c9d1992669c5450049c115c8e9bab27c59a74c3bf9a3a2cdd99ffa31e99eba472998e81dc993a63059907b8ee98f0df74983e43a297b63d4197acbdb1979656a2975b89c1950e31d494b45690929de29c91ef0dee91a06b6c9113a2ba9112ac209110daea90274c788f212ce38f0e14ce8f0d1f5a8ef38f198eec82708ee289038ed7b53c8eb24bdd8d87d997
  | 7, 6 => 0xcdb1a3c1cd679067cd3d5fe9cc3dd6abcbc0b069c9e3a425c9bb3a42c9b7449fc946e21fc91f10f5c8bb1e6fc8a3761ac861f688c81f2730c6ebced0c639282cc6380503c5c6048cc5c05a0ac55a2346c5321e52c5117161c506b13dc1e6d52bc18604b2c1816788c1322c55c11c134cc059c81fbfc3e58abf9eb5febda6d551bd0f724abbfe3380bbc864ccbb34bab4ba4cdd92ba389469ba307dcfb8d73c9cb89a4bd5b7a1f54db777c4cfb7599c14b732f888b697a195b6783b91b60cddb8b5ecfbc9b5e76f9bb5a40fa5b57b861fb56e394bb5179399b398956eb2df2d80b21132e4b1d6f7a8b151df95afc067caadc0bf04ad87244fad3c9579ac65e7a8
  | 7, 7 => 0xe4f43369e3e840e8e3d9d697e3b596d1e315edcae30f56ece29286f1e2443485e2269ec9e20e9720e20967a4e13c4d92e0f8803fe08e32fbe02ea024e01c9ac7dfcc4edcdfc005fcdf6be908df5e8ecfdedfcd84de635fcdde1a2cf5dda7b50cdd777b33dd3d3700dd1950dedd191330dc4e494fdbef145fdba99926db8b9fa6db8828b0db71c8ebdb38df51db126aabda4d867dda17b84ad9baf25ad98405e5d7afbafdd7a57b10d74b9fccd633f60ad57f5945d4f9c91cd4c3fe82d42cda16d3e17c61d3c8e790d3984e2ad34f0269d1b12bfdd154c6f5d0e5cc5ed02833bacfb91ec9cf8088dccf7262f4ce763cc4ce4da72fce143b7dcdd1fc9ccdcaa175
  | 7, 8 => 0xfd8d0b63fd3b8b21fcead502fc098cb2fbcc198dfb8547f4faa06856fa2ef616f9d88315f9b12052f9450ecff92eead1f91d2114f8b10098f86e9ce7f85763bff84907b6f7c4f1aef7aedcd5f6be1b59f6a6a6fdf5a8419df523895df4b52652f494a606f3e928d1f335e1abf25e5fc3f0eb88a8f0ca90eaef7bc3b0ef20aaeeee5c41c7ee573222ee23b6ebed828e9eed7f06a7ed755617ed2790bbed10be9eecfba301ecea6ecdecd489f7ec3446d8ebbf6fd7eba62559eb9bea12eb5b6847eb07a909eab87239ea5ac554e9a35f3de95de944e9000c28e8f0a037e835be74e7ff7344e7e1bd1ee7c77049e776c717e6c04563e668c321e65905a8e5eb0704
  | 7, 9 => 0xff49b02fff002d24feda9194fde618fefd9364ac
  | 8, 0 => 0x1ab0bdc01a3c9bce18d249fc182316f11795e897165c07191526407d1472a59a143b447a13e066d313741cbf13172ba7127e084311f56dd811aa665d113370610fd78a7a0f3fa5900f0eb80d0dc84fe20d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830b15f2c70ab35a530a944c7d0a7b81a90a6e173a0958a75709362f25090539cd089092cb084ce4640833f081082f42f2074f518406eb5efe069910f8068a022606313f63053879fc05133d1404f8aa7204d9263804c063540449746d03c5ab72030b9f2e029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x378e462f37839df3375cae673674907336650291362d840b35758c3a353ad8eb351f28e73517af4534f24128346eef69340a2dc333fa8a6f33dd330932624d2e321af59831cd2cc2315b8c382ee480802dc2dfc42d85324f2d4e2c012ca599e42c75d4d22c6412602b7606152b57d14a2adb030f2a709c152a4383fa29c146902993b03c298a64c9294fefd229488055292cd5a027b71d742770017726404a902629e4ba254a64ef252c39f924ebbc022406283b23d66c0123ba19b02337f35b224ab55921462e59209f6777204a082920413c611f6c42e51f598dcd1f1de2f31e1f0c7f1d12c60c1cb620801c4f9d401bfa5e071b7a5e6c1afe2ed51aea0a4d
  | 8, 2 => 0x5ad971495ad63cb15843cc1457f54dac5709eed657071c3855802c59551bf51d547a381d53f2a6e153af9a6d5288adbf5259d3f65146eedb50d3f8894fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d60ad1d4d4d1ae64d1f0d0a4c197ce34beff0934b8bd0864ad6c4c949e3d24e4982a83a487a726248729a874824f9f147b97a1f47aa86504732c7a14719203d4674aa7a460f732744cc331244bce07c43ce3f714273a13c41f729fd41a5e61041270551404f1c0b404bf1994004bb263ff68f7c3f565a033ef803273dc259163d79f0be3d64d1663d4653de3d421e443cecc7523bef7fd43b772aa23ac240543a93fdb639b5888337db8c59
  | 8, 3 => 0x79eac4a479925e6378bbf1df789c2ad678684b4e7703944876f5200b769239d87680845375df2cbd75a338447583527675799391744b2fc67433b9e773f2d574722f1a60709f29e06ffb47d66ff842d26fefbffa6fdeeb236f7703606efb5b9c6def1a866d097f346c3fb0cc6c2af9786c21c35c6bdfc991696c7d4d687be4eb67c3833567226952670c27f966a83bea668492776673a3f365ac0cb8658d4dec650d018564fe0ced64ea79b1642c250c640b0b2163e0daa3632cf89862e4a82462e1516561f6fab7619d587e611f4c9560e283725ffebdc45faa0f485f0070025ec4e5225df356535d9313835d2be6265cd9d4965c99a7b05b9300ff5b642e40
  | 8, 4 => 0x99e605dd99d191d898a02c33969dce7695a5e4029575775e9462b9ff9430861d93ed392e92e0a5cc92b76c1d92586433916cbbed90bdf752904481bd8fd5b8278f7b7f1a8dbb17a38d9263128d8d8c8c8d7050208d6196138d217f1f8ca08ee28c564a1f8af104c38addefd28abc432d891d8b7387d44ae6878f7c00878bfb77873e452385f394f3848e7339847d64f584515c628418d0d183eba4b28326c83f82bdd06b8162dfe380f8674380bf2f29808328c3805cdfa18059a252800163fe7fd0a08c7fc58d287f4e6f717f3218677eb1fcf27e1a41d17d7af2fe7cd1c3137cc8d37b7c5b23ec7bf5a68f7b34b1e67b0410d47a7d51517a72d59579eed83c
  | 8, 5 => 0xbe3cff8dbd919daabcfc50b1bca76cc7bc493651bbe65413ba5dd02cb9a9397fb917cd8fb8d96746b89cf869b873dd03b7687b7fb6d8d75bb68da774b5f3d32ab3a73663b2c3d893b2716118b270e6dfb21132e4b1c7f7b8b1835a13afe6373aaec60e88ae42d19aae320383ad8f2f48ac905a35ac6a2aeaac0707d9ac03c689aa8f5ebaaa57ed2ba9dcb0daa87d0737a854886da8249728a7b45779a7451c10a7325707a729c84aa6c36e48a6980beaa641cd3da5bb94fba51d260fa46d1040a44f8f04a4219285a37e26e0a1f93924a1b7ccb9a08a9f8f9f9d36f59f7083209f1e214a9ea809f79d99e6009d74f3089c2db8489a6434249a2e810c99eba472
  | 8, 6 => 0xdfdc66f4dd4e61d9dcae7700db22e5a3da67937eda40aaa2da3e4308d9ce1a0cd96314cbd8a178c2d866e599d85ec19bd7a55292d5a17579d56e1b5dd56a2110d544fd3ed4faffb6d4029aa7d3770f2dd3261dd9d2cc32a8d220727dd12c9509cfeaf2a6cfe6bf07cfa4eee7cf3c511ccf2bfc21cee4c0d7ce88a557cdfdc547cd75390ecd221a8ccd087d4bcb4cccc0cb0bf4d2cb078035caada87dc9a9074bc88e04d1c7d6cdfec7b2b977c74fc98cc6961c3bc665ab70c5abd254c520b378c4fea445c401c7bcc3b2d527c35c2706c31a71ffc28895cfc1c961a3c1c2c016c1a17268c11ea7c2c0aa5105c007f3c7bf932072beaa9bedbea0b357be46a967
  | 8, 7 => 0xffdc5800ffa59132ff4ee851fe02d276fdcbb131fdae81a5fb7f6cb6fb10db2cfa8ae9a3fa15893bf8213c27f7e6f7f4f6b1a46cf50052a3f4ea3e47f4d53b27f4a87c20f412b20ef3481209f2d2750bf2becd6af2806609f2355aabf1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ca0198f0c94cbfef83ac5cef20aaeeed4cb68ced407379ec4d3744ec49cb77ec02065ceb693e5beb387d72e9c11186e955a311e92f5526e90c618ae7b46f4be7919837e6c9add1e6b6c017e646e807e5b9d19ce4f1973be2b31bb3e2699555e1daa23be11b01c6e052c65f
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd921054300c01086298000084320807b2420286000032084201
  | 7, 0 => 0x2803100001814308000000000002000000000100218869000010d04880000000142000000000000001aa6a100000841508000009004400006510120000000000010000032040400848244000061081200000000000000000000000000000000000000000010001c0b1000018142080000000000020002802200000328a10000000000008006c102400000000000200028051000000000000000000000000040412200
  | 7, 1 => 0x2c0110000000000004000000000400000c81010002c0a10000000000008000900c400000000e101003188a900000000484040040a0240000460d52000022a8a100000d91508000084a1040000000000020000007080800000000000000024202004641420000310629000000e048800000702840000314c4200000000000100000058404008082c4000000000002001080b10000016018800000d202400000480a200
  | 7, 2 => 0x12a0310000188354800008c1aa4000032406200003088a9000000e05080000c21024000026406200000000308080000038404008c0aa4000004816200001b22a100000000000000040814400002140e20000310829000000000000800000000040000000001000000000100188314800000002420200305012000000003080800d5350800000000000400038122000002c0510000085018800000000c2020000000000
  | 7, 3 => 0x80181058800004282840000000000020000000000800000384040000014200000000a10000000090808000000000400070244000000000001003024210000012050800004c0aa400000000000100000000000000e25480000641924000060484200000000000080059450800000000c20200314c420000192071000010c434800006ca284000000016101000000000080189058800000001c202003040a200
  | 7, 4 => 0x318809000001804880000000000020003806200000000000100095050800000000000400000121010030282100000c9050800004282440000265142000010842900000c10588000000000000004040a200002304a90000000018404006a81c4000000000001000000000000000000000002a8a840000000000020013203100000d825480000000000040000000000001020b10000000000008006a80c4000000000002
  | 7, 5 => 0x10807100000d9028800000002420200000000020018a80900000d50508000000000002004040620000034809000018142080000c0a1840000600d5200000244a90000000038404006ca2840000000000010010803100000c9048800000001c200000688420000000000010018d4048000000000002003640620000000000010000000000800000000040000000001000000000000002028800000ca284000036081200
  | 7, 6 => 0x2c051000011825480000c418a4000003802200000000000080000000008000002c2020003814200003020b100000c5028800004ca28400000180a200001aa0910000016008800006c12a4000026041200003106a900000c5008800000300440000000c8101003280110000000000000000a00c4000036454200001284a90000101038800008c828400000000000200000000010010105880000000000040065101200
  | 7, 7 => 0x18a0b10000084048800000b00c4000036081200000000000100000038404008621a40000000000000019064900001883548000000000002000000000100190809000000001840400c4a024000041105200001aa6a1000001203880000421904000021014200000000000000000000008000000000000610952000002403100001094208000000000004000380a200003086a9000000021040400000000000045514200
  | 7, 8 => 0x2304a9000001202880000000000040030406200000000000000081038800000001420200000000000002401100000d82548000009028400000000000200000000010018831480000c09084000000000001001284a900000d9450800000702c40000000c81010010203100000c8028800000000000400620d5200000280510000000000008008082440000460d520000000000010000000000000640044000036454200
  | 7, 9 => 0x212051000010d0088000064192400003201620000000000000000000000800000000000005814200000000000080109008800004ca284000000000000000000000100101028800000000000400000000020021284100000000000080080a1a4000000000000000000908080000000004000000000400610952000000005080800c53108000007182400006050420000212809000000002840400c082c4000000000001
  | 7, 10 => 0x1b04a900000000000080000000000002041220000000070800001a40480000030044000065002200003088a9000018143080000c21024000000000000001284a90000101038800008c0aa4000004816200000000000100000000008008080c400000001610100108829000010d028800004c80c40000610d520000004051000000005840400000000040000000000000328a10000180314800006c1024000000012101
  | 7, 11 => 0x708000101038800002a8a8400004110520000000000000001602880000000000020043416200003108a90000000000008000b0044000061095200000000508080109058800000701440000610d5200000246090000000000008006c8a84000016514200002320a1000000e0088000000000000006041620000000050808000000000000000000000040416200000004208080006028800000001c200000000a101
  | 7, 12 => 0x48404000000000400000000020010a8090000000000004000002c202004310d2000001c0b10000000028404000b0144000000000000001084290000018048800000a01440000404122000000064080800000000080000000002003140e200003106a9000000e01880000010144000005806200000000508000000058404004210a400003140620000190649000000021040400000000000000000002
  | 7, 13 => 0x3028210000000058404000b00c4000005814200000000000000000210404008c12a40000320062000000000000800c5050800000a00c40000000c8101002128410000101254800000000000200314c420000192809000008502880000000000040000000002000000000100194404800004210a40000214022000002405100000000000000000000004000000000100302841000000000000800000000000004802200
  | 7, 14 => 0x3088a90000000000008000000000200000000000030840900000d535080000000000040003812200000000508080118154800000902c4000000006101001aa809000000000000000000000000031412200000000000100012018800004a8144000000000002001920510000000028404008aa2840000000061010012a0110000188314800006401c400000381420000000000010000002840400648044000036041200
  | 7, 15 => 0x2306a90000006008800000002c2020065002200001900a1000000000000400000000040025095200002120310000059450800008081c4000000000000001aa0510000000000008000002420200000161010000000000000000000080000000004000000000100000000010000000000000000142000000016101000000000100000000008006a804400002640e20000202031000000003840400000000040021416200
  | 7, 16 => 0xaa2a100000000000080064024400000380a200003086a90000000058404000902840000000000020000000001000843148000000108202000000000000000000000000e43480000422024000000000000003024210000000000004000000000400038022000002c4a90000181058800006ca28400000000000000000420808010903880000030144000032416200001b02a90000000000008006c12a4000043406200
  | 7, 17 => 0x2c0310000180254800000000000400265142000031880900001090508000000024202004040a200000b00510000000000008000000c2020006012200001b04090000000038400006419240000000000020031a0b10000181058800000700c4000035416200000000708080104414800000000000400000000020000009080800842148000042004400006041620000000030808000000000800c212a4000006012200
  | 7, 18 => 0x510d20000000070808000000000400000000000000000000
  | 8, 0 => 0xb080000001544000000000004000000000200000000008000000000400000000020000014100000000000000000018400000001c200000000a10000000808800000000000000001aa20000000000010000000000800000184000000000002000010d1000000064080000004044000000000002000000000200000070800000041040000000000040000012101000000000000000000000000000c200000010c100
  | 8, 1 => 0x8088000000050400000001c200000001610000000000008000000000800000000020000114100000000000100000404400000002c2020000006100000004a8800000000000400000142000000000001000008088000000000004000001c2000000041100000000308000000320400000001c2000000109100000004288000000058400000000000200000121010000000001000000484000000000002000000e100
  | 8, 2 => 0xa8800000000000000000000040000084100000000908000000000004000002c200000008410100000050800000004840000001922000000000000000000308000000000004000000000200000000010000001080000000000000000014202000001410000000428800000004840000000142000000000002000000a0800000031040000001082000000016100000006a0800000000840000001822000000000000
  | 8, 3 => 0x8000004840000000000000000000000000000b0808000000000800000000000000000000000000b0800000004840000000000040000006100000000b08000000354400000020220000001151000000007080000000000000000212200000010510000000000008000000000400000000040000114100000000a0800000025040000001922000000012100000006a88000000048400000002a200000000e100
  | 8, 4 => 0x628800000000000400001aa200000000000100000030808000000000400000aa20000000c910000000000000000000000400002102000000104100000000000080000000004000001c20000000000010000000001000000000080000014200000000000000000408800000000000000000282000000000001000000508000000000004000002c20000000021000000040880000000184000000000000000000a100
  | 8, 5 => 0x4208000000000008000001c2020000101100000008a08000000008400000021a2000000016100000000508000000050400000001c2000000006101000000000100000038400000000000200000c8100000000508080000038400000010a20000000c11000000000001000000000080000202200000000a101000002088000000154400000000c200000010c10000000828800000001840000000000020000012100
  | 8, 6 => 0x6488000000000008000001420000000d410000000030800000000000000001822000000002100000000b080800000000000000028200000005410000000000008000000000000000042000000016101000000a080000000000080000000004000000e100000000000000000000008000018820000000121000000086880000004044000000000000000009510000000000010000043040000002022000000006100
  | 8, 7 => 0x84880000004144000000000004000001610100000000010000041440000000242020000000001000008688000000320404000012a2000000000000000000308080000000004000000c20000001091000000000000000000000040000000004000001210000000000008000000000000000000040000094100000000908000000404400000001c200000001510000000840800000021040000000142000000000000
  | 8, 8 => 0x800004044000000208200000000000000000000000000000000400001022000000000002000000000080000000004000001c202000000e1000000020880000000000080000102200000000000000000090800000004840000000000040000016100000000000080000000000000000000200000161000000007080000000000040000000004000000e1010000003080000000000040000014200000000e100
  | 8, 9 => 0x9080800002144000000024200000005510000000000008000002840000000282000000006100000000000080000000004000001420200000d5100000000508000000008400000002c20000000000020000000001000000000040000028200000000210000000000010000000000000002102000000000002000000000000000048400000002c20000000c5100000006288000000028404000022a2000000000001
  | 8, 10 => 0x100000310400000001c2020000016101000000b08000000008400000001c2020000000002000000b0800000001840000000a82000000101100000002a08000000314400000022a200000010110000000000010000001840400001082000000006101000008a0800000040440000000000020000012100000000000080000000004000002c20200000000020000000000800003204000000000002000000e100
  | 8, 11 => 0x50800000043040000000000040000000002000000000100000018400000000420000000941000000086880000000000040000024200000000000200000000010000005440000001082000000006100000000000100000404400000019220000000000020000005080000000000080000000004000000a100000000000000000000004000000420000000141000000003080000002044000000004200000000a100
  | 8, 12 => 0xb0800000000000000000042000000002100000008a08000000204400000002c200000000000200000090808000005840000000000020000000002000000000000000048404000002c200000000a100000000000080000038400000020220000000c1100000002088000000000004000002c20000000541000000007080000000000040000000002000010110000000000008000000000000002122000000006100
  | 8, 13 => 0x100000000004000000c202000000a101000000000100000404400000000c2000000000000000006a0800000000000000001822000000000001000000a08000000000004000002420200000c5100000000a08000000000000000002c2000000000001000004a08000000000004000000000400000000010000064080000002544000000028200000010410000000050800000000000800000000040000000002
  | 8, 14 => 0x2a08000000254400000000000000000c41000000062880000000000040000004200000000e10000000000008000003840400000000020000105100000000908000000038400000000000200001011000000003080000002144000000202200000000a100000008a8800000001840400000000040000000002000000308000000028400000002c200000001210000000070808000000840000000000020000012100
  | 8, 15 => 0x42040000000282000000000001000006a0800000000000400000142020000016100000008088000000000004000000000200000000020000009080000000284000000000002000000e1000000000000000000284000000000004000000000100000010800000000000400000242000000000001
  | 9, 0 => 0x4000000000200000000000000000000000000000040000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000400000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 39 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 39 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_640 : ∀ i, 640 ≤ i → i < 648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 648 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 552 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 552 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920567251238678451025378017280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100083__k11_aux

theorem PEqualNP.Outside.V_meta_100083__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567251238678451025378017280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920567251238678451025378017280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100083__k11_aux.upper, PEqualNP.Outside.V_meta_100083__k11_aux.lower⟩
